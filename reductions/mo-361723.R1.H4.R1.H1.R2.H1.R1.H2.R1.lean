import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction R1 for mo-361723.R1.H4.R1.H1.R2.H1.R1.H2 (trading one base k-sphere of a tower for a (k + 2)-cell).

This reduction proves the complete combinatorial (simple homotopy) part of the cell trade in Lean:
fill the first sphere with one simplex E, attach a (k + 2)-cell along a sphere that contains E as a free face, cancel the pair
(red_free, red_disc), and push all attaching maps along the retraction that sends E to the base point. One comparison complex
per stage contains both towers and collapses to each of them (red_Dbl, red_Att, Good.att).

The three hypotheses are the topological input:
- H1: a disc in a complex with (j + 1)-cells can be pushed off the cells when its dimension is at most j (one layer).
- H2: a continuous disc has a simplicial model relative to its unsubdivided boundary (relative simplicial approximation).
  Plan for H2: iterate the barycentric subdivision of the simplex, add a collar between the coarse boundary and the subdivided
  boundary, and send the inner points of a boundary face to vertices of the same face.
- H3: in a contractible complex the boundary of a simplex extends over the simplex (cone construction).
-/

open Finset Sum Function

namespace OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1

open Classical

/-! ### Part 0a: Simplicial realizations and barycentric subdivision homeomorphism -/

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private def simpReal {Z : Type} [Fintype Z] (C : Finset (Finset Z)) : Set (Z → ℝ) :=
  {x | x ∈ stdSimplex ℝ Z ∧ ∃ σ ∈ C, ∀ u, 0 < x u → u ∈ σ}

private noncomputable def verts {Z : Type} (C : Finset (Finset Z)) : Finset Z :=
  C.biUnion id

private def activeReal {Z : Type} (C : Finset (Finset Z)) : Set (↥(verts C) → ℝ) :=
  {x | x ∈ stdSimplex ℝ ↥(verts C) ∧ ∃ σ ∈ C, ∀ u : ↥(verts C), 0 < x u → u.1 ∈ σ}

private def orderReal {Z : Type} (C : Finset (Finset Z)) : Set (↥C → ℝ) :=
  {x | x ∈ stdSimplex ℝ ↥C ∧ ∀ a b : ↥C, 0 < x a → 0 < x b → a.1 ⊆ b.1 ∨ b.1 ⊆ a.1}

private lemma mem_verts_of_mem {Z : Type} {C : Finset (Finset Z)} {σ : Finset Z} {v : Z}
    (hσ : σ ∈ C) (hv : v ∈ σ) : v ∈ verts C :=
  Finset.mem_biUnion.mpr ⟨σ, hσ, hv⟩

private noncomputable def simpReal_homeo_activeReal {Z : Type} [Fintype Z]
    (C : Finset (Finset Z)) : ↥(simpReal C) ≃ₜ ↥(activeReal C) where
  toFun x := ⟨fun u => x.1 u.1, by
    refine ⟨⟨fun u => x.2.1.1 u.1, ?_⟩, ?_⟩
    · have hzero : ∀ u : Z, u ∉ verts C → x.1 u = 0 := by
        intro u hu
        obtain ⟨σ, hσ, hsupp⟩ := x.2.2
        by_contra hne
        have hpos : 0 < x.1 u := lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne)
        exact hu (mem_verts_of_mem hσ (hsupp u hpos))
      calc ∑ u : ↥(verts C), x.1 u.1
          = ∑ u ∈ verts C, x.1 u := by
            rw [← Finset.sum_coe_sort (verts C) x.1]
        _ = ∑ u : Z, x.1 u :=
            Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hzero u hu
        _ = 1 := x.2.1.2
    · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
      exact ⟨σ, hσ, fun u hu => hsupp u.1 hu⟩⟩
  invFun y := ⟨fun u => if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0, by
    refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
    · dsimp only
      split_ifs with h
      · exact y.2.1.1 ⟨u, h⟩
      · exact le_rfl
    · calc ∑ u : Z, (if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0)
          = ∑ u ∈ verts C, (if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0) :=
            (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [hu]).symm
        _ = ∑ u : ↥(verts C), y.1 u := by
            rw [← Finset.sum_coe_sort (verts C) (fun u => if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0)]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [u.2]
        _ = 1 := y.2.1.2
    · obtain ⟨σ, hσ, hsupp⟩ := y.2.2
      refine ⟨σ, hσ, fun u hu => ?_⟩
      by_cases h : u ∈ verts C
      · simp only [dif_pos h] at hu
        exact hsupp ⟨u, h⟩ hu
      · simp only [dif_neg h] at hu
        exact absurd hu (lt_irrefl 0)⟩
  left_inv x := by
    apply Subtype.ext
    funext u
    dsimp only
    split_ifs with h
    · rfl
    · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
      symm
      by_contra hne
      have hpos : 0 < x.1 u := lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne)
      exact h (mem_verts_of_mem hσ (hsupp u hpos))
  right_inv y := by
    apply Subtype.ext
    funext u
    simp [u.2]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    exact (continuous_apply u.1).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    by_cases h : u ∈ verts C
    · simp only [dif_pos h]
      exact (continuous_apply (⟨u, h⟩ : ↥(verts C))).comp continuous_subtype_val
    · simp only [dif_neg h]
      exact continuous_const

private noncomputable def orderReal_homeo_of_facePosetIso {Z Y : Type}
    {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D)
    (he : ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) :
    ↥(orderReal C) ≃ₜ ↥(orderReal D) where
  toFun x := ⟨fun b => x.1 (e.symm b), by
    refine ⟨⟨fun b => x.2.1.1 (e.symm b), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp e.symm x.1]; exact x.2.1.2
    · intro a b ha hb
      rcases x.2.2 (e.symm a) (e.symm b) ha hb with h | h
      · left; simpa using (he (e.symm a) (e.symm b)).mp h
      · right; simpa using (he (e.symm b) (e.symm a)).mp h⟩
  invFun y := ⟨fun a => y.1 (e a), by
    refine ⟨⟨fun a => y.2.1.1 (e a), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp e y.1]; exact y.2.1.2
    · intro a b ha hb
      rcases y.2.2 (e a) (e b) ha hb with h | h
      · left; exact (he a b).mpr h
      · right; exact (he b a).mpr h⟩
  left_inv x := by apply Subtype.ext; funext a; simp
  right_inv y := by apply Subtype.ext; funext b; simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
    exact (continuous_apply (e.symm b)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact (continuous_apply (e a)).comp continuous_subtype_val

private lemma compactSpace_orderReal {Z : Type} (C : Finset (Finset Z)) :
    CompactSpace ↥(orderReal C) := by
  have heq : orderReal C =
      stdSimplex ℝ ↥C ∩
        ⋂ (a : ↥C) (b : ↥C) (_ : ¬ (a.1 ⊆ b.1 ∨ b.1 ⊆ a.1)),
          ({x : ↥C → ℝ | x a = 0} ∪ {x : ↥C → ℝ | x b = 0}) := by
    ext x
    simp only [orderReal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · rintro ⟨hx, hch⟩
      refine ⟨hx, fun a b hnc => ?_⟩
      by_cases ha : x a = 0
      · exact Or.inl ha
      · right
        by_contra hb
        have hpa : 0 < x a := lt_of_le_of_ne (hx.1 a) (Ne.symm ha)
        have hpb : 0 < x b := lt_of_le_of_ne (hx.1 b) (Ne.symm hb)
        exact hnc (hch a b hpa hpb)
    · rintro ⟨hx, hcl⟩
      refine ⟨hx, fun a b ha hb => ?_⟩
      by_contra hnc
      rcases hcl a b hnc with h | h
      · exact (ne_of_gt ha) h
      · exact (ne_of_gt hb) h
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ ↥C) ?_
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  exact (isClosed_eq (continuous_apply a) continuous_const).union
    (isClosed_eq (continuous_apply b) continuous_const)

private lemma compactSpace_simpReal {Z : Type} [Fintype Z] (C : Finset (Finset Z)) :
    CompactSpace ↥(simpReal C) := by
  have heq : simpReal C =
      stdSimplex ℝ Z ∩ ⋃ σ ∈ C, ⋂ (u : Z) (_ : u ∉ σ), {x : Z → ℝ | x u = 0} := by
    ext x
    simp only [simpReal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hx, σ, hσ, hsupp⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hne
      exact hu (hsupp u (lt_of_le_of_ne (hx.1 u) (Ne.symm hne)))
    · rintro ⟨hx, σ, hσ, hzero⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hnot
      exact (ne_of_gt hu) (hzero u hnot)
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ Z) ?_
  refine C.finite_toSet.isClosed_biUnion fun σ _ => isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply u) continuous_const

private noncomputable def baryFun {Z : Type} (C : Finset (Finset Z)) (y : ↥C → ℝ)
    (v : ↥(verts C)) : ℝ :=
  ∑ a : ↥C with v.1 ∈ a.1, y a / (a.1.card : ℝ)

private lemma sum_baryFun {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥C → ℝ) : ∑ v : ↥(verts C), baryFun C y v = ∑ a : ↥C, y a := by
  simp only [baryFun]
  have h1 : ∀ v : ↥(verts C),
      (∑ a : ↥C with v.1 ∈ a.1, y a / (a.1.card : ℝ)) =
      ∑ a : ↥C, if v.1 ∈ a.1 then y a / (a.1.card : ℝ) else 0 := by
    intro v; rw [Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1).card = a.1.card := by
    refine Finset.card_bij (fun (v : ↥(verts C)) _ => v.1) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v1 _ v2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  rw [hcard]
  have hne : (a.1.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hC a.1 a.2).1)
  exact mul_div_cancel₀ (y a) hne

private lemma baryFun_mem_activeReal {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥(orderReal C)) : baryFun C y.1 ∈ activeReal C := by
  refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
  · refine Finset.sum_nonneg fun a _ => div_nonneg (y.2.1.1 a) (Nat.cast_nonneg _)
  · rw [sum_baryFun hC y.1, y.2.1.2]
  · let suppY : Finset ↥C := Finset.univ.filter fun a => 0 < y.1 a
    have hne : suppY.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hzero : ∀ a : ↥C, y.1 a = 0 := by
        intro a
        by_contra hne'
        have hpos : 0 < y.1 a := lt_of_le_of_ne (y.2.1.1 a) (Ne.symm hne')
        have hmem : a ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
        rw [h] at hmem; simp at hmem
      have hsum : ∑ a : ↥C, y.1 a = 0 := Finset.sum_eq_zero fun a _ => hzero a
      linarith [y.2.1.2]
    obtain ⟨σ, hσsupp, hσmax⟩ := Finset.exists_max_image suppY (fun a => a.1.card) hne
    have hsub_all : ∀ a ∈ suppY, a.1 ⊆ σ.1 := by
      intro a ha
      rcases y.2.2 a σ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hσsupp).2 with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hσmax a ha)).symm.subset
    refine ⟨σ.1, σ.2, fun v hv => ?_⟩
    by_contra hvnot
    have hzero : baryFun C y.1 v = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hva : v.1 ∈ a.1 := (Finset.mem_filter.mp ha).2
      have hya : y.1 a = 0 := by
        by_contra hne'
        have hpos : 0 < y.1 a := lt_of_le_of_ne (y.2.1.1 a) (Ne.symm hne')
        have ha_mem : a ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
        exact hvnot (hsub_all a ha_mem hva)
      simp [hya]
    linarith

private noncomputable def minIn {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1).inf'
    (by
      obtain ⟨w, hw⟩ := (hC a.1 a.2).1
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    x

private noncomputable def maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (insert (0 : ℝ) ((Finset.univ.filter fun v : ↥(verts C) => v.1 ∉ a.1).image x)).max'
    (Finset.insert_nonempty _ _)

private noncomputable def baryInvFun {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (a.1.card : ℝ) * max 0 (minIn hC x a - maxOut C x a)

private lemma minIn_le {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) {v : ↥(verts C)} (hv : v.1 ∈ a.1) :
    minIn hC x a ≤ x v :=
  Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

private lemma le_minIn {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) {r : ℝ} (h : ∀ v : ↥(verts C), v.1 ∈ a.1 → r ≤ x v) :
    r ≤ minIn hC x a :=
  Finset.le_inf' _ _ fun v hv => h v (Finset.mem_filter.mp hv).2

private lemma exists_minIn_eq {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) :
    ∃ v : ↥(verts C), v.1 ∈ a.1 ∧ x v = minIn hC x a := by
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1)
    (by
      obtain ⟨w, hw⟩ := (hC a.1 a.2).1
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    x
  exact ⟨v, (Finset.mem_filter.mp hv).2, heq.symm⟩

private lemma zero_le_maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) : 0 ≤ maxOut C x a :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

private lemma le_maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) {v : ↥(verts C)} (hv : v.1 ∉ a.1) :
    x v ≤ maxOut C x a :=
  Finset.le_max' _ (x v) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩))

private lemma maxOut_le {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) {r : ℝ} (hr0 : 0 ≤ r)
    (h : ∀ v : ↥(verts C), v.1 ∉ a.1 → x v ≤ r) : maxOut C x a ≤ r := by
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact hr0
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy'
    exact h v (Finset.mem_filter.mp hv).2

private lemma sum_pred_telescope :
    ∀ n : ℕ, ∀ S : Finset ℝ, S.card = n → (∀ t ∈ S, 0 < t) →
      ∑ t ∈ S, (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) =
      (insert (0 : ℝ) S).max' (Finset.insert_nonempty _ _) := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp
  | succ n ih =>
    intro S hcard hpos
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M : ℝ := S.max' hSne
    have hM_mem : M ∈ S := Finset.max'_mem S hSne
    let S' : Finset ℝ := S.erase M
    have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem hM_mem, hcard]; simp
    have hS'pos : ∀ t ∈ S', 0 < t := fun t ht => hpos t (Finset.mem_of_mem_erase ht)
    have hih := ih S' hS'card hS'pos
    have hfilt_M : S.filter (· < M) = S' := by
      ext t
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨htS, htlt⟩; exact ⟨ne_of_lt htlt, htS⟩
      · rintro ⟨htne, htS⟩
        exact ⟨htS, lt_of_le_of_ne (Finset.le_max' S t htS) htne⟩
    have hfilt_lt : ∀ t ∈ S', S.filter (· < t) = S'.filter (· < t) := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have htlt : t < M := lt_of_le_of_ne (Finset.le_max' S t ht'.2) ht'.1
      ext u
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨huS, hult⟩
        exact ⟨⟨ne_of_lt (hult.trans htlt), huS⟩, hult⟩
      · rintro ⟨⟨_, huS⟩, hult⟩
        exact ⟨huS, hult⟩
    have hmax_ins : (insert (0 : ℝ) S).max' (Finset.insert_nonempty _ _) = M := by
      refine le_antisymm ?_ (Finset.le_max' _ M (Finset.mem_insert_of_mem hM_mem))
      refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact le_of_lt (hpos M hM_mem)
      · exact Finset.le_max' S y hyS
    rw [← Finset.add_sum_erase S _ hM_mem, hfilt_M]
    have hsum_eq :
        ∑ t ∈ S', (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) =
        ∑ t ∈ S', (t - (insert (0 : ℝ) (S'.filter (· < t))).max' (Finset.insert_nonempty _ _)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hfilt_lt t ht]
    change (M - (insert (0 : ℝ) S').max' (Finset.insert_nonempty _ _)) +
      ∑ t ∈ S', (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) = _
    rw [hsum_eq, hih, hmax_ins]
    ring

private lemma baryInv_bary {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥(orderReal C)) : baryInvFun hC (baryFun C y.1) = y.1 := by
  funext a
  simp only [baryInvFun]
  have hcard_pos : (0 : ℝ) < (a.1.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hC a.1 a.2).1)
  have hcard_ne : (a.1.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  by_cases hya : 0 < y.1 a
  · let S_ge : Finset ↥C := Finset.univ.filter fun b => a.1 ⊆ b.1
    let S_gt : Finset ↥C := Finset.univ.filter fun b => a.1 ⊂ b.1
    have hval_in : ∀ v : ↥(verts C), v.1 ∈ a.1 →
        (∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ)) ≤ baryFun C y.1 v := by
      intro v hv
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2 hv⟩
    have hmin_ge : (∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ)) ≤ minIn hC (baryFun C y.1) a :=
      le_minIn hC _ a hval_in
    have hmin_le : minIn hC (baryFun C y.1) a ≤ ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) := by
      let subSupp : Finset ↥C := Finset.univ.filter fun b => b.1 ⊂ a.1 ∧ 0 < y.1 b
      have hex_v0 : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ ∀ b ∈ subSupp, v0.1 ∉ b.1 := by
        by_cases hsub : subSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image subSupp (fun b => b.1.card) hsub
          have hss : bmax.1 ⊂ a.1 := (Finset.mem_filter.mp hbmax).2.1
          obtain ⟨w, hwa, hwb⟩ := Finset.exists_of_ssubset hss
          refine ⟨⟨w, mem_verts_of_mem a.2 hwa⟩, hwa, fun b hb hwb' => hwb ?_⟩
          rcases y.2.2 b bmax (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hbmax).2.2 with h1 | h2
          · exact h1 hwb'
          · exact (Finset.eq_of_subset_of_card_le h2 (hbmax_card b hb)).symm.subset hwb'
        · rw [Finset.not_nonempty_iff_eq_empty] at hsub
          obtain ⟨w, hwa⟩ := (hC a.1 a.2).1
          exact ⟨⟨w, mem_verts_of_mem a.2 hwa⟩, hwa, fun b hb => by rw [hsub] at hb; simp at hb⟩
      obtain ⟨v0, hv0a, hv0not⟩ := hex_v0
      have hbv0 : baryFun C y.1 v0 = ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) := by
        simp only [baryFun]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2 hv0a⟩
        · intro b hb hnotge_mem
          have hv0b : v0.1 ∈ b.1 := (Finset.mem_filter.mp hb).2
          have hnotge : ¬ (a.1 ⊆ b.1) := fun h =>
            hnotge_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
          have hyb : y.1 b = 0 := by
            by_contra hne'
            have hpb : 0 < y.1 b := lt_of_le_of_ne (y.2.1.1 b) (Ne.symm hne')
            rcases y.2.2 a b hya hpb with h1 | h2
            · exact hnotge h1
            · have hss : b.1 ⊂ a.1 := Finset.ssubset_iff_subset_ne.mpr
                ⟨h2, fun heq => hnotge (heq ▸ subset_rfl)⟩
              exact hv0not b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hss, hpb⟩) hv0b
          simp [hyb]
      rw [← hbv0]
      exact minIn_le hC _ a hv0a
    have hmin_eq : minIn hC (baryFun C y.1) a = ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) :=
      le_antisymm hmin_le hmin_ge
    have hmax_le : maxOut C (baryFun C y.1) a ≤ ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) := by
      refine maxOut_le C _ a (Finset.sum_nonneg fun b _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _)) ?_
      intro v hvnot
      simp only [baryFun]
      have hsub : (Finset.univ.filter fun b : ↥C => v.1 ∈ b.1 ∧ 0 < y.1 b) ⊆ S_gt := by
        intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
        rcases y.2.2 a b hya hb'.2 with h1 | h2
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun heq => hvnot (heq ▸ hb'.1)⟩
        · exact absurd (h2 hb'.1) hvnot
      calc ∑ b : ↥C with v.1 ∈ b.1, y.1 b / (b.1.card : ℝ)
          = ∑ b : ↥C with v.1 ∈ b.1 ∧ 0 < y.1 b, y.1 b / (b.1.card : ℝ) := by
            symm
            refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
            intro b hb hnot
            have hnotpos : ¬ (0 < y.1 b) := fun hp =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
            have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
            simp [hy0]
        _ ≤ ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
    have hmax_ge : (∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ)) ≤ maxOut C (baryFun C y.1) a := by
      let supSupp : Finset ↥C := Finset.univ.filter fun b => a.1 ⊂ b.1 ∧ 0 < y.1 b
      by_cases hsup : supSupp.Nonempty
      · obtain ⟨bmin, hbmin, hbmin_card⟩ := Finset.exists_min_image supSupp (fun b => b.1.card) hsup
        have hss : a.1 ⊂ bmin.1 := (Finset.mem_filter.mp hbmin).2.1
        obtain ⟨w, hwb, hwa⟩ := Finset.exists_of_ssubset hss
        let v1 : ↥(verts C) := ⟨w, mem_verts_of_mem bmin.2 hwb⟩
        have hle_v1 : ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) ≤ baryFun C y.1 v1 := by
          have hsub : supSupp ⊆ Finset.univ.filter fun b : ↥C => v1.1 ∈ b.1 := by
            intro b hb
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
            rcases y.2.2 bmin b (Finset.mem_filter.mp hbmin).2.2 (Finset.mem_filter.mp hb).2.2 with h1 | h2
            · exact h1 hwb
            · exact (Finset.eq_of_subset_of_card_le h2 (hbmin_card b hb)).symm.subset hwb
          calc ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ)
              = ∑ b ∈ supSupp, y.1 b / (b.1.card : ℝ) := by
                symm
                refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
                intro b hb hnot
                have hnotpos : ¬ (0 < y.1 b) := fun hp =>
                  hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
                have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
                simp [hy0]
            _ ≤ baryFun C y.1 v1 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
        exact hle_v1.trans (le_maxOut C _ a hwa)
      · rw [Finset.not_nonempty_iff_eq_empty] at hsup
        have hsum0 : ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hnotpos : ¬ (0 < y.1 b) := fun hp => by
            have hm : b ∈ supSupp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩
            rw [hsup] at hm; simp at hm
          have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
          simp [hy0]
        rw [hsum0]
        exact zero_le_maxOut C _ a
    have hmax_eq : maxOut C (baryFun C y.1) a = ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) :=
      le_antisymm hmax_le hmax_ge
    have hS_eq : S_ge = insert a S_gt := by
      ext b
      simp only [S_ge, S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases eq_or_ssubset_of_subset h with heq | hss
        · exact Or.inl (Subtype.ext heq.symm)
        · exact Or.inr hss
      · rintro (rfl | hss)
        · exact subset_rfl
        · exact hss.subset
    have ha_not : a ∉ S_gt := by simp [S_gt]
    rw [hmin_eq, hmax_eq, hS_eq, Finset.sum_insert ha_not]
    have hdiff : y.1 a / (a.1.card : ℝ) + ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) -
        ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) = y.1 a / (a.1.card : ℝ) := by ring
    rw [hdiff, max_eq_right (div_nonneg (le_of_lt hya) (le_of_lt hcard_pos)),
      mul_div_cancel₀ _ hcard_ne]
  · have hya0 : y.1 a = 0 := le_antisymm (le_of_not_gt hya) (y.2.1.1 a)
    rw [hya0]
    suffices hle : minIn hC (baryFun C y.1) a ≤ maxOut C (baryFun C y.1) a by
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    let supSupp : Finset ↥C := Finset.univ.filter fun b => a.1 ⊆ b.1 ∧ 0 < y.1 b
    by_cases hsup : supSupp.Nonempty
    · obtain ⟨bmin, hbmin, hbmin_card⟩ := Finset.exists_min_image supSupp (fun b => b.1.card) hsup
      have hsub_ab : a.1 ⊆ bmin.1 := (Finset.mem_filter.mp hbmin).2.1
      have hne_ab : a.1 ≠ bmin.1 := by
        intro heq
        have : a = bmin := Subtype.ext heq
        subst this
        exact absurd (Finset.mem_filter.mp hbmin).2.2 (by linarith)
      have hss_ab : a.1 ⊂ bmin.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ab, hne_ab⟩
      obtain ⟨w1, hw1b, hw1a⟩ := Finset.exists_of_ssubset hss_ab
      let v1 : ↥(verts C) := ⟨w1, mem_verts_of_mem bmin.2 hw1b⟩
      let subSupp : Finset ↥C := Finset.univ.filter fun b => b.1 ⊂ bmin.1 ∧ 0 < y.1 b
      have hex_v0 : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ ∀ b ∈ subSupp, v0.1 ∉ b.1 := by
        by_cases hsub : subSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image subSupp (fun b => b.1.card) hsub
          have hnot_sub : ¬ (a.1 ⊆ bmax.1) := by
            intro h
            have hmem : bmax ∈ supSupp := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hbmax).2.2⟩
            have hle_c := hbmin_card bmax hmem
            have hlt_c := Finset.card_lt_card (Finset.mem_filter.mp hbmax).2.1
            omega
          obtain ⟨w0, hw0a, hw0b⟩ := Finset.not_subset.mp hnot_sub
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, fun b hb hw0b' => hw0b ?_⟩
          rcases y.2.2 b bmax (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hbmax).2.2 with h1 | h2
          · exact h1 hw0b'
          · exact (Finset.eq_of_subset_of_card_le h2 (hbmax_card b hb)).symm.subset hw0b'
        · rw [Finset.not_nonempty_iff_eq_empty] at hsub
          obtain ⟨w0, hw0a⟩ := (hC a.1 a.2).1
          exact ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, fun b hb => by rw [hsub] at hb; simp at hb⟩
      obtain ⟨v0, hv0a, hv0not⟩ := hex_v0
      have hbv0_le_bv1 : baryFun C y.1 v0 ≤ baryFun C y.1 v1 := by
        simp only [baryFun]
        have hsub : (Finset.univ.filter fun b : ↥C => v0.1 ∈ b.1 ∧ 0 < y.1 b) ⊆
            (Finset.univ.filter fun b : ↥C => v1.1 ∈ b.1) := by
          intro b hb
          have hb' := (Finset.mem_filter.mp hb).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
          rcases y.2.2 bmin b (Finset.mem_filter.mp hbmin).2.2 hb'.2 with h1 | h2
          · exact h1 hw1b
          · rcases eq_or_ssubset_of_subset h2 with heq | hss
            · rw [heq]; exact hw1b
            · exact absurd hb'.1 (hv0not b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hss, hb'.2⟩))
        calc ∑ b : ↥C with v0.1 ∈ b.1, y.1 b / (b.1.card : ℝ)
            = ∑ b : ↥C with v0.1 ∈ b.1 ∧ 0 < y.1 b, y.1 b / (b.1.card : ℝ) := by
              symm
              refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
              intro b hb hnot
              have hnotpos : ¬ (0 < y.1 b) := fun hp =>
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
              have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
              simp [hy0]
          _ ≤ ∑ b : ↥C with v1.1 ∈ b.1, y.1 b / (b.1.card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
      exact (minIn_le hC _ a hv0a).trans (hbv0_le_bv1.trans (le_maxOut C _ a hw1a))
    · rw [Finset.not_nonempty_iff_eq_empty] at hsup
      let allSupp : Finset ↥C := Finset.univ.filter fun b => 0 < y.1 b
      have hex_zero : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ baryFun C y.1 v0 = 0 := by
        by_cases hall : allSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image allSupp (fun b => b.1.card) hall
          have hnot_sub : ¬ (a.1 ⊆ bmax.1) := by
            intro h
            have hm : bmax ∈ supSupp := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hbmax).2⟩
            rw [hsup] at hm; simp at hm
          obtain ⟨w0, hw0a, hw0b⟩ := Finset.not_subset.mp hnot_sub
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, ?_⟩
          refine Finset.sum_eq_zero fun b hb => ?_
          have hyb : y.1 b = 0 := by
            by_contra hne'
            have hpb : 0 < y.1 b := lt_of_le_of_ne (y.2.1.1 b) (Ne.symm hne')
            rcases y.2.2 b bmax hpb (Finset.mem_filter.mp hbmax).2 with h1 | h2
            · exact hw0b (h1 (Finset.mem_filter.mp hb).2)
            · have heq := Finset.eq_of_subset_of_card_le h2 (hbmax_card b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb⟩))
              exact hw0b (heq.symm.subset (Finset.mem_filter.mp hb).2)
          simp [hyb]
        · rw [Finset.not_nonempty_iff_eq_empty] at hall
          obtain ⟨w0, hw0a⟩ := (hC a.1 a.2).1
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, ?_⟩
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnotpos : ¬ (0 < y.1 b) := fun hp => by
            have hm : b ∈ allSupp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hp⟩
            rw [hall] at hm; simp at hm
          have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
          simp [hy0]
      obtain ⟨v0, hv0a, hv0z⟩ := hex_zero
      calc minIn hC (baryFun C y.1) a ≤ baryFun C y.1 v0 := minIn_le hC _ a hv0a
        _ = 0 := hv0z
        _ ≤ maxOut C (baryFun C y.1) a := zero_le_maxOut C _ a

private lemma bary_baryInv {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(activeReal C)) : baryFun C (baryInvFun hC x.1) = x.1 := by
  funext v
  obtain ⟨σ, hσC, hσsupp⟩ := x.2.2
  let S : Finset ℝ := (Finset.univ.image x.1).filter fun t => 0 < t ∧ t ≤ x.1 v
  let U : ℝ → Finset Z := fun t => (Finset.univ.filter fun u : ↥(verts C) => t ≤ x.1 u).image Subtype.val
  have hU_mem : ∀ t ∈ S, U t ∈ C := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp ht'.1
    have hUne : (U t).Nonempty :=
      ⟨u0.1, Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, le_of_eq hu0.symm⟩, rfl⟩⟩
    have hUsub : U t ⊆ σ := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact hσsupp u (lt_of_lt_of_le ht'.2.1 (Finset.mem_filter.mp hu).2)
    exact (hC σ hσC).2 (U t) hUsub hUne
  have hterm_eq : ∀ a : ↥C, baryInvFun hC x.1 a / (a.1.card : ℝ) = max 0 (minIn hC x.1 a - maxOut C x.1 a) := by
    intro a
    simp only [baryInvFun]
    have hne : (a.1.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hC a.1 a.2).1)
    exact mul_div_cancel_left₀ _ hne
  simp only [baryFun, hterm_eq]
  let A_pos : Finset ↥C := Finset.univ.filter fun a => v.1 ∈ a.1 ∧ maxOut C x.1 a < minIn hC x.1 a
  have hsum_restrict :
      (∑ a : ↥C with v.1 ∈ a.1, max 0 (minIn hC x.1 a - maxOut C x.1 a)) =
      ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) := by
    calc (∑ a : ↥C with v.1 ∈ a.1, max 0 (minIn hC x.1 a - maxOut C x.1 a))
        = ∑ a ∈ A_pos, max 0 (minIn hC x.1 a - maxOut C x.1 a) := by
          symm
          refine Finset.sum_subset (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.1⟩) ?_
          intro a ha hnot
          have hle : minIn hC x.1 a ≤ maxOut C x.1 a := by
            by_contra hlt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2, lt_of_not_ge hlt⟩)
          exact max_eq_left (sub_nonpos.mpr hle)
      _ = ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          exact max_eq_right (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp ha).2.2))
  rw [hsum_restrict]
  have hU_min : ∀ (t : ℝ) (ht : t ∈ S), minIn hC x.1 ⟨U t, hU_mem t ht⟩ = t := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp ht'.1
    refine le_antisymm ?_ ?_
    · have hu0_mem : u0.1 ∈ U t :=
        Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, le_of_eq hu0.symm⟩, rfl⟩
      calc minIn hC x.1 ⟨U t, hU_mem t ht⟩ ≤ x.1 u0 := minIn_le hC x.1 ⟨U t, hU_mem t ht⟩ hu0_mem
        _ = t := hu0
    · refine le_minIn hC x.1 ⟨U t, hU_mem t ht⟩ fun u hu => ?_
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu
      have : u' = u := Subtype.ext heq
      subst this
      exact (Finset.mem_filter.mp hu').2
  have hU_max : ∀ (t : ℝ) (ht : t ∈ S), maxOut C x.1 ⟨U t, hU_mem t ht⟩ =
      (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    refine le_antisymm ?_ ?_
    · refine maxOut_le C x.1 ⟨U t, hU_mem t ht⟩ (Finset.le_max' _ 0 (Finset.mem_insert_self _ _)) ?_
      intro u hu_not
      have hult : x.1 u < t := by
        by_contra hge
        exact hu_not (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_of_not_gt hge⟩, rfl⟩)
      by_cases hupos : 0 < x.1 u
      · refine Finset.le_max' _ (x.1 u) (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u),
          hupos, (le_of_lt hult).trans ht'.2.2⟩, hult⟩
      · have hu0 : x.1 u = 0 := le_antisymm (le_of_not_gt hupos) (x.2.1.1 u)
        rw [hu0]
        exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact zero_le_maxOut C x.1 _
      · have hy'' := Finset.mem_filter.mp hy'
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy''.1).1
        refine le_maxOut C x.1 ⟨U t, hU_mem t ht⟩ ?_
        intro hu_mem
        obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu_mem
        have : u' = u := Subtype.ext heq
        subst this
        exact absurd (Finset.mem_filter.mp hu').2 (not_le.mpr hy''.2)
  have hbij_sum :
      ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) =
      ∑ t ∈ S, (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) := by
    refine Finset.sum_bij (fun a _ => minIn hC x.1 a) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      obtain ⟨u0, _, hu0⟩ := exists_minIn_eq hC x.1 a
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, hu0⟩, ?_, ?_⟩
      · exact lt_of_le_of_lt (zero_le_maxOut C x.1 a) ha'.2.2
      · exact minIn_le hC x.1 a ha'.2.1
    · intro a1 ha1 a2 ha2 heq
      have ha1' := (Finset.mem_filter.mp ha1).2
      have ha2' := (Finset.mem_filter.mp ha2).2
      apply Subtype.ext
      ext w
      constructor
      · intro hw
        let u : ↥(verts C) := ⟨w, mem_verts_of_mem a1.2 hw⟩
        have hge : minIn hC x.1 a2 ≤ x.1 u := heq ▸ minIn_le hC x.1 a1 hw
        by_contra hnot
        exact absurd (hge.trans (le_maxOut C x.1 a2 hnot)) (not_le.mpr ha2'.2)
      · intro hw
        let u : ↥(verts C) := ⟨w, mem_verts_of_mem a2.2 hw⟩
        have hge : minIn hC x.1 a1 ≤ x.1 u := heq.symm ▸ minIn_le hC x.1 a2 hw
        by_contra hnot
        exact absurd (hge.trans (le_maxOut C x.1 a1 hnot)) (not_le.mpr ha1'.2)
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      let a : ↥C := ⟨U t, hU_mem t ht⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_, ?_⟩, hU_min t ht⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht'.2.2⟩, rfl⟩
      · rw [hU_min t ht, hU_max t ht, Finset.max'_lt_iff]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ht'.2.1
        · exact (Finset.mem_filter.mp hy').2
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      let t := minIn hC x.1 a
      have htS : t ∈ S := by
        obtain ⟨u0, _, hu0⟩ := exists_minIn_eq hC x.1 a
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, hu0⟩,
          lt_of_le_of_lt (zero_le_maxOut C x.1 a) ha'.2.2, minIn_le hC x.1 a ha'.2.1⟩
      have ha_eq : a = ⟨U t, hU_mem t htS⟩ := by
        apply Subtype.ext
        ext w
        constructor
        · intro hw
          exact Finset.mem_image.mpr ⟨⟨w, mem_verts_of_mem a.2 hw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, minIn_le hC x.1 a hw⟩, rfl⟩
        · intro hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          by_contra hnot
          exact absurd ((Finset.mem_filter.mp hu).2.trans (le_maxOut C x.1 a hnot)) (not_le.mpr ha'.2.2)
      rw [ha_eq, hU_min t htS, hU_max t htS]
  rw [hbij_sum, sum_pred_telescope S.card S rfl (fun t ht => (Finset.mem_filter.mp ht).2.1)]
  by_cases hvpos : 0 < x.1 v
  · have hxvS : x.1 v ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), hvpos, le_rfl⟩
    refine le_antisymm ?_ (Finset.le_max' _ (x.1 v) (Finset.mem_insert_of_mem hxvS))
    refine Finset.max'_le _ _ _ fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact le_of_lt hvpos
    · exact (Finset.mem_filter.mp hyS).2.2
  · have hv0 : x.1 v = 0 := le_antisymm (le_of_not_gt hvpos) (x.2.1.1 v)
    have hS_empty : S = ∅ := by
      ext t
      simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      linarith
    rw [hS_empty, hv0]
    simp

private lemma baryInv_mem_orderReal {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(activeReal C)) : baryInvFun hC x.1 ∈ orderReal C := by
  refine ⟨⟨fun a => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _), ?_⟩, ?_⟩
  · calc ∑ a : ↥C, baryInvFun hC x.1 a
        = ∑ v : ↥(verts C), baryFun C (baryInvFun hC x.1) v := (sum_baryFun hC _).symm
      _ = ∑ v : ↥(verts C), x.1 v := by rw [bary_baryInv hC x]
      _ = 1 := x.2.1.2
  · intro a b ha hb
    by_contra hnc
    push Not at hnc
    obtain ⟨w1, hw1a, hw1b⟩ := Finset.not_subset.mp hnc.1
    obtain ⟨w2, hw2b, hw2a⟩ := Finset.not_subset.mp hnc.2
    have ha_lt : maxOut C x.1 a < minIn hC x.1 a := by
      simp only [baryInvFun] at ha
      have hpos : 0 < max 0 (minIn hC x.1 a - maxOut C x.1 a) :=
        pos_of_mul_pos_right ha (Nat.cast_nonneg _)
      by_contra hle
      have : max 0 (minIn hC x.1 a - maxOut C x.1 a) = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
      linarith
    have hb_lt : maxOut C x.1 b < minIn hC x.1 b := by
      simp only [baryInvFun] at hb
      have hpos : 0 < max 0 (minIn hC x.1 b - maxOut C x.1 b) :=
        pos_of_mul_pos_right hb (Nat.cast_nonneg _)
      by_contra hle
      have : max 0 (minIn hC x.1 b - maxOut C x.1 b) = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
      linarith
    let v1 : ↥(verts C) := ⟨w1, mem_verts_of_mem a.2 hw1a⟩
    let v2 : ↥(verts C) := ⟨w2, mem_verts_of_mem b.2 hw2b⟩
    have h1 : x.1 v2 < x.1 v1 :=
      lt_of_le_of_lt (le_maxOut C x.1 a hw2a) (lt_of_lt_of_le ha_lt (minIn_le hC x.1 a hw1a))
    have h2 : x.1 v1 < x.1 v2 :=
      lt_of_le_of_lt (le_maxOut C x.1 b hw1b) (lt_of_lt_of_le hb_lt (minIn_le hC x.1 b hw2b))
    linarith

private noncomputable def orderReal_homeo_activeReal {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) : ↥(orderReal C) ≃ₜ ↥(activeReal C) := by
  haveI : CompactSpace ↥(orderReal C) := compactSpace_orderReal C
  let e : ↥(orderReal C) ≃ ↥(activeReal C) :=
    { toFun := fun y => ⟨baryFun C y.1, baryFun_mem_activeReal hC y⟩
      invFun := fun x => ⟨baryInvFun hC x.1, baryInv_mem_orderReal hC x⟩
      left_inv := fun y => Subtype.ext (baryInv_bary hC y)
      right_inv := fun x => Subtype.ext (bary_baryInv hC x) }
  have hcont : Continuous e := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_subtype_val).div_const _
  exact hcont.homeoOfEquivCompactToT2 (f := e)

/-! ### Part 0b: Elementary simplicial collapse induces a homotopy equivalence -/

private lemma isSimpComplex_collapse {Z : Type} {C : Finset (Finset Z)}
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

private lemma orderReal_hequiv_of_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hσ : σ ∈ C) (hτ : τ ∈ C) (hτσ : τ ⊂ σ) (hcard : σ.card = τ.card + 1)
    (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(orderReal C) ↥(orderReal ((C.erase σ).erase τ))) := by
  let C' := (C.erase σ).erase τ
  have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτσ hfree
  have hC'sub : C' ⊆ C := fun s hs => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
  have hverts_sub : verts C' ⊆ verts C := by
    intro w hw
    obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp hw
    exact mem_verts_of_mem (hC'sub hs) hws
  -- Realization of C' inside verts C
  let subReal : Set (↥(verts C) → ℝ) :=
    {x | x ∈ stdSimplex ℝ ↥(verts C) ∧ ∃ ρ ∈ C', ∀ u : ↥(verts C), 0 < x u → u.1 ∈ ρ}
  have hsub_homeo : ↥subReal ≃ₜ ↥(activeReal C') :=
    { toFun := fun x => ⟨fun u => x.1 ⟨u.1, hverts_sub u.2⟩, by
        refine ⟨⟨fun u => x.2.1.1 _, ?_⟩, ?_⟩
        · have hzero : ∀ u : ↥(verts C), u.1 ∉ verts C' → x.1 u = 0 := by
            intro u hu
            obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
            by_contra hne
            exact hu (mem_verts_of_mem hρ (hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))))
          have hbij : ∑ u : ↥(verts C'), x.1 ⟨u.1, hverts_sub u.2⟩ =
              ∑ u : ↥(verts C) with u.1 ∈ verts C', x.1 u := by
            refine Finset.sum_bij (fun u _ => ⟨u.1, hverts_sub u.2⟩) ?_ ?_ ?_ ?_
            · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
            · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (fun z : ↥(verts C) => z.1) h)
            · intro u hu; exact ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hbij]
          calc ∑ u : ↥(verts C) with u.1 ∈ verts C', x.1 u
              = ∑ u : ↥(verts C), x.1 u :=
                Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu =>
                  hzero u (fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
            _ = 1 := x.2.1.2
        · obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
          exact ⟨ρ, hρ, fun u hu => hsupp ⟨u.1, hverts_sub u.2⟩ hu⟩⟩
      invFun := fun y => ⟨fun u => if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0, by
        refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
        · dsimp only
          split_ifs with h
          · exact y.2.1.1 ⟨u.1, h⟩
          · exact le_rfl
        · calc ∑ u : ↥(verts C), (if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0)
              = ∑ u : ↥(verts C) with u.1 ∈ verts C', (if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0) :=
                (Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => by
                  have hnot : u.1 ∉ verts C' := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
                  simp [hnot]).symm
            _ = ∑ u : ↥(verts C'), y.1 u := by
                symm
                refine Finset.sum_bij (fun u _ => ⟨u.1, hverts_sub u.2⟩) ?_ ?_ ?_ ?_
                · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
                · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (fun z : ↥(verts C) => z.1) h)
                · intro u hu; exact ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
                · intro u _; simp [u.2]
            _ = 1 := y.2.1.2
        · obtain ⟨ρ, hρ, hsupp⟩ := y.2.2
          refine ⟨ρ, hρ, fun u hu => ?_⟩
          by_cases h : u.1 ∈ verts C'
          · simp only [dif_pos h] at hu
            exact hsupp ⟨u.1, h⟩ hu
          · simp only [dif_neg h] at hu
            exact absurd hu (lt_irrefl 0)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext u
        dsimp only
        split_ifs with h
        · rfl
        · obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
          symm
          by_contra hne
          exact h (mem_verts_of_mem hρ (hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))))
      right_inv := fun y => by apply Subtype.ext; funext u; simp [u.2]
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
        exact (continuous_apply (⟨u.1, hverts_sub u.2⟩ : ↥(verts C))).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
        by_cases h : u.1 ∈ verts C'
        · simp only [dif_pos h]
          exact (continuous_apply (⟨u.1, h⟩ : ↥(verts C'))).comp continuous_subtype_val
        · simp only [dif_neg h]
          exact continuous_const }
  -- Extract unique vertex v in sigma \ tau
  have hsdiff_card : (σ \ τ).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hτσ.subset]; omega
  obtain ⟨v, hv_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hv_mem : v ∈ σ \ τ := hv_sdiff ▸ Finset.mem_singleton_self v
  have hvσ : v ∈ σ := (Finset.mem_sdiff.mp hv_mem).1
  have hvτ : v ∉ τ := (Finset.mem_sdiff.mp hv_mem).2
  have hσ_eq : σ = insert v τ := by
    ext w
    simp only [Finset.mem_insert]
    constructor
    · intro hw
      by_cases hwτ : w ∈ τ
      · exact Or.inr hwτ
      · left
        have : w ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hw, hwτ⟩
        rw [hv_sdiff] at this
        exact Finset.mem_singleton.mp this
    · rintro (rfl | hwτ)
      · exact hvσ
      · exact hτσ.subset hwτ
  have hτne : τ.Nonempty := (hC τ hτ).1
  let τV : Finset ↥(verts C) := Finset.univ.filter fun u => u.1 ∈ τ
  have hτVne : τV.Nonempty := by
    obtain ⟨w, hw⟩ := hτne
    exact ⟨⟨w, mem_verts_of_mem hτ hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hτVcard : τV.card = τ.card := by
    refine Finset.card_bij (fun (u : ↥(verts C)) _ => u.1) ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, mem_verts_of_mem hτ hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  let vV : ↥(verts C) := ⟨v, mem_verts_of_mem hσ hvσ⟩
  -- Continuous minimum over tau
  let mFun : ↥(activeReal C) → ℝ := fun x => τV.inf' hτVne (fun u => x.1 u)
  have hmFun_cont : Continuous mFun := by
    have hall : ∀ s : Finset ↥(verts C), ∀ hs : s.Nonempty,
        Continuous fun x : ↥(activeReal C) => s.inf' hs fun u => x.1 u := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · have heq : (fun x : ↥(activeReal C) => (insert a s).inf' (Finset.insert_nonempty a s) fun u => x.1 u) =
              fun x => min (x.1 a) (s.inf' hs fun u => x.1 u) := by
            funext x; exact Finset.inf'_insert hs (fun u => x.1 u)
          rw [heq]
          exact ((continuous_apply a).comp continuous_subtype_val).min (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          have heq : (fun x : ↥(activeReal C) => (insert a (∅ : Finset ↥(verts C))).inf' (Finset.insert_nonempty a ∅) fun u => x.1 u) =
              fun x => x.1 a := by
            funext x
            exact Finset.inf'_singleton (f := fun u : ↥(verts C) => x.1 u)
          rw [heq]
          exact (continuous_apply a).comp continuous_subtype_val
    exact hall τV hτVne
  have hm_nonneg : ∀ x : ↥(activeReal C), 0 ≤ mFun x := fun x =>
    Finset.le_inf' _ _ fun u _ => x.2.1.1 u
  have hm_le : ∀ x : ↥(activeReal C), ∀ u : ↥(verts C), u.1 ∈ τ → mFun x ≤ x.1 u := fun x u hu =>
    Finset.inf'_le (fun u => x.1 u) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
  -- Deformation retraction formula H(t, x)
  let Hval : unitInterval × ↥(activeReal C) → ↥(verts C) → ℝ := fun p u =>
    if u.1 ∈ τ then p.2.1 u - (p.1 : ℝ) * mFun p.2
    else if u.1 = v then p.2.1 u + (p.1 : ℝ) * (τ.card : ℝ) * mFun p.2
    else p.2.1 u
  have hH_mem : ∀ p : unitInterval × ↥(activeReal C), Hval p ∈ activeReal C := by
    intro ⟨t, x⟩
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
    · dsimp only [Hval]
      split_ifs with h1 h2
      · have hle : (t : ℝ) * mFun x ≤ mFun x := mul_le_of_le_one_left (hm_nonneg x) ht1
        linarith [hm_le x u h1]
      · have hmul : 0 ≤ (t : ℝ) * (τ.card : ℝ) * mFun x :=
          mul_nonneg (mul_nonneg ht0 (Nat.cast_nonneg _)) (hm_nonneg x)
        linarith [x.2.1.1 u]
      · exact x.2.1.1 u
    · have hsum_split :
          (∑ u : ↥(verts C), Hval (t, x) u) =
          (∑ u : ↥(verts C), x.1 u) +
          (∑ u : ↥(verts C),
            if u.1 ∈ τ then -((t : ℝ) * mFun x)
            else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [Hval]
        split_ifs <;> ring
      rw [hsum_split, x.2.1.2]
      have hzero_delta :
          (∑ u : ↥(verts C),
            if u.1 ∈ τ then -((t : ℝ) * mFun x)
            else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
            else 0) = 0 := by
        have hdisj : Disjoint τV ({vV} : Finset ↥(verts C)) := by
          rw [Finset.disjoint_singleton_right]
          intro h
          exact hvτ (Finset.mem_filter.mp h).2
        have hsub_zero : ∀ u : ↥(verts C), u ∉ τV ∪ {vV} →
            (if u.1 ∈ τ then -((t : ℝ) * mFun x)
             else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
             else 0) = 0 := by
          intro u hu
          have h1 : u.1 ∉ τ := fun h => hu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
          have h2 : u.1 ≠ v := fun h => hu (Finset.mem_union_right _ (Finset.mem_singleton.mpr (Subtype.ext h)))
          simp [h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ (τV ∪ {vV})) (fun u _ hu => hsub_zero u hu)]
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
        have hs1 : ∑ u ∈ τV,
            (if u.1 ∈ τ then -((t : ℝ) * mFun x)
             else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
             else 0) = -((τ.card : ℝ) * ((t : ℝ) * mFun x)) := by
          calc ∑ u ∈ τV, (if u.1 ∈ τ then -((t : ℝ) * mFun x)
                else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x else 0)
              = ∑ _u ∈ τV, -((t : ℝ) * mFun x) := by
                refine Finset.sum_congr rfl fun u hu => ?_
                rw [if_pos (Finset.mem_filter.mp hu).2]
            _ = (τV.card : ℝ) * -((t : ℝ) * mFun x) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = -((τ.card : ℝ) * ((t : ℝ) * mFun x)) := by rw [hτVcard]; ring
        rw [hs1, if_neg hvτ, if_pos rfl]
        ring
      rw [hzero_delta, add_zero]
    · by_cases hm0 : mFun x = 0
      · have heq : Hval (t, x) = x.1 := by
          funext u; dsimp only [Hval]; rw [hm0]; split_ifs <;> ring
        rw [heq]; exact x.2.2
      · have hmpos : 0 < mFun x := lt_of_le_of_ne (hm_nonneg x) (Ne.symm hm0)
        obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
        have hτρ : τ ⊆ ρ := fun w hw =>
          hρsupp ⟨w, mem_verts_of_mem hτ hw⟩ (lt_of_lt_of_le hmpos (hm_le x ⟨w, mem_verts_of_mem hτ hw⟩ hw))
        have hρ_le_σ : ρ ⊆ σ := by
          rcases eq_or_ssubset_of_subset hτρ with rfl | hss
          · exact hτσ.subset
          · rw [hfree ρ hρC hss]
        refine ⟨σ, hσ, fun u hu => ?_⟩
        dsimp only [Hval] at hu
        split_ifs at hu with h1 h2
        · exact hτσ.subset h1
        · rw [h2]; exact hvσ
        · exact hρ_le_σ (hρsupp u hu)
  have hH_one_mem : ∀ x : ↥(activeReal C), Hval (1, x) ∈ subReal := by
    intro x
    have hact := hH_mem (1, x)
    refine ⟨hact.1, ?_⟩
    by_cases hm0 : mFun x = 0
    · have heq : Hval (1, x) = x.1 := by
        funext u; dsimp only [Hval]; rw [hm0]; split_ifs <;> ring
      rw [heq]
      obtain ⟨u0, hu0, hxu0⟩ := Finset.exists_mem_eq_inf' hτVne (fun u => x.1 u)
      have hxu0_zero : x.1 u0 = 0 := by
        have : mFun x = x.1 u0 := hxu0
        linarith
      obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
      let ρ' : Finset Z := ρ.erase u0.1
      have hρ'sub : ρ' ⊆ ρ := Finset.erase_subset _ _
      have hρ'supp : ∀ u : ↥(verts C), 0 < x.1 u → u.1 ∈ ρ' := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨?_, hρsupp u hu⟩
        intro heq'
        have : u = u0 := Subtype.ext heq'
        subst this
        linarith
      have hρ'ne : ρ'.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hz : ∀ u : ↥(verts C), x.1 u = 0 := by
          intro u; by_contra hne
          have hmem := hρ'supp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))
          rw [h] at hmem; simp at hmem
        have hsum : ∑ u : ↥(verts C), x.1 u = 0 := Finset.sum_eq_zero fun u _ => hz u
        linarith [x.2.1.2]
      have hρ'C : ρ' ∈ C := (hC ρ hρC).2 ρ' hρ'sub hρ'ne
      have hu0τ : u0.1 ∈ τ := (Finset.mem_filter.mp hu0).2
      have hρ'ne_τ : ρ' ≠ τ := fun h => (Finset.notMem_erase u0.1 ρ) (show u0.1 ∈ ρ' from h.symm ▸ hu0τ)
      have hρ'ne_σ : ρ' ≠ σ := fun h => (Finset.notMem_erase u0.1 ρ) (show u0.1 ∈ ρ' from h.symm ▸ hτσ.subset hu0τ)
      exact ⟨ρ', Finset.mem_erase.mpr ⟨hρ'ne_τ, Finset.mem_erase.mpr ⟨hρ'ne_σ, hρ'C⟩⟩, hρ'supp⟩
    · have hmpos : 0 < mFun x := lt_of_le_of_ne (hm_nonneg x) (Ne.symm hm0)
      obtain ⟨u0, hu0, hxu0⟩ := Finset.exists_mem_eq_inf' hτVne (fun u => x.1 u)
      have hu0τ : u0.1 ∈ τ := (Finset.mem_filter.mp hu0).2
      have hxu0_eq : x.1 u0 = mFun x := hxu0.symm
      let σ' : Finset Z := σ.erase u0.1
      have hσ'sub : σ' ⊆ σ := Finset.erase_subset _ _
      have hσ'ne : σ'.Nonempty := ⟨v, Finset.mem_erase.mpr ⟨fun h => hvτ (h ▸ hu0τ), hvσ⟩⟩
      have hσ'C : σ' ∈ C := (hC σ hσ).2 σ' hσ'sub hσ'ne
      have hσ'ne_τ : σ' ≠ τ := fun h => hvτ (h ▸ Finset.mem_erase.mpr ⟨fun h' => hvτ (h' ▸ hu0τ), hvσ⟩)
      have hσ'ne_σ : σ' ≠ σ := by
        intro h
        have hmem : u0.1 ∈ σ' := h.symm ▸ hτσ.subset hu0τ
        exact Finset.notMem_erase u0.1 σ hmem
      refine ⟨σ', Finset.mem_erase.mpr ⟨hσ'ne_τ, Finset.mem_erase.mpr ⟨hσ'ne_σ, hσ'C⟩⟩, ?_⟩
      intro u hu
      have hmem_σ : u.1 ∈ σ := by
        obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
        have hτρ : τ ⊆ ρ := fun w hw =>
          hρsupp ⟨w, mem_verts_of_mem hτ hw⟩ (lt_of_lt_of_le hmpos (hm_le x ⟨w, mem_verts_of_mem hτ hw⟩ hw))
        have hρ_le_σ : ρ ⊆ σ := by
          rcases eq_or_ssubset_of_subset hτρ with rfl | hss
          · exact hτσ.subset
          · rw [hfree ρ hρC hss]
        dsimp only [Hval] at hu
        split_ifs at hu with h1 h2
        · exact hτσ.subset h1
        · rw [h2]; exact hvσ
        · exact hρ_le_σ (hρsupp u hu)
      refine Finset.mem_erase.mpr ⟨?_, hmem_σ⟩
      intro hu_eq
      have : u = u0 := Subtype.ext hu_eq
      subst this
      dsimp only [Hval] at hu
      rw [if_pos hu0τ, hxu0_eq] at hu
      simp at hu
  have hH_cont : Continuous fun p : unitInterval × ↥(activeReal C) => (⟨Hval p, hH_mem p⟩ : ↥(activeReal C)) := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    dsimp only [Hval]
    split_ifs
    · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)).sub
        ((continuous_subtype_val.comp continuous_fst).mul (hmFun_cont.comp continuous_snd))
    · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)).add
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (hmFun_cont.comp continuous_snd))
    · exact (continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)
  let rMap : C(↥(activeReal C), ↥subReal) :=
    ⟨fun x => ⟨Hval (1, x), hH_one_mem x⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (hH_cont.comp (continuous_const.prodMk continuous_id))) _⟩
  let iMap : C(↥subReal, ↥(activeReal C)) :=
    ⟨fun y => ⟨y.1, y.2.1, by obtain ⟨ρ, hρ, hsupp⟩ := y.2.2; exact ⟨ρ, hC'sub hρ, hsupp⟩⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  have hm_zero_of_subReal : ∀ y : ↥subReal, mFun (iMap y) = 0 := by
    intro y
    obtain ⟨ρ, hρC', hρsupp⟩ := y.2.2
    have hnot_sub : ¬ (τ ⊆ ρ) := by
      intro hsub
      have hρC : ρ ∈ C := hC'sub hρC'
      rcases eq_or_ssubset_of_subset hsub with rfl | hss
      · exact (Finset.mem_erase.mp hρC').1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hρC').2).1 (hfree ρ hρC hss)
    obtain ⟨w, hwτ, hwρ⟩ := Finset.not_subset.mp hnot_sub
    let uw : ↥(verts C) := ⟨w, mem_verts_of_mem hτ hwτ⟩
    have hyw : y.1 uw = 0 := by
      by_contra hne
      exact hwρ (hρsupp uw (lt_of_le_of_ne (y.2.1.1 uw) (Ne.symm hne)))
    refine le_antisymm ?_ (hm_nonneg _)
    calc mFun (iMap y) ≤ (iMap y).1 uw := hm_le (iMap y) uw hwτ
      _ = 0 := hyw
  have hri : rMap.comp iMap = ContinuousMap.id ↥subReal := by
    ext y u
    change Hval (1, iMap y) u = y.1 u
    dsimp only [Hval]
    rw [hm_zero_of_subReal y]
    change (if u.1 ∈ τ then y.1 u - (1 : unitInterval) * 0
      else if u.1 = v then y.1 u + (1 : unitInterval) * (τ.card : ℝ) * 0 else y.1 u) = y.1 u
    split_ifs <;> ring
  have hir : ContinuousMap.Homotopy (ContinuousMap.id ↥(activeReal C)) (iMap.comp rMap) :=
    { toContinuousMap := ⟨fun p => ⟨Hval p, hH_mem p⟩, hH_cont⟩
      map_zero_left := fun x => by
        apply Subtype.ext; funext u
        dsimp only [Hval]; split_ifs <;> simp
      map_one_left := fun x => by
        apply Subtype.ext; funext u; rfl }
  have hact_hequiv : ContinuousMap.HomotopyEquiv ↥(activeReal C) ↥subReal :=
    { toFun := rMap
      invFun := iMap
      left_inv := ⟨hir.symm⟩
      right_inv := by rw [hri] }
  let e1 : ↥(orderReal C) ≃ₜ ↥(activeReal C) := orderReal_homeo_activeReal hC
  let e2 : ↥(activeReal C') ≃ₜ ↥(orderReal C') := (orderReal_homeo_activeReal hC').symm
  exact ⟨(e1.toHomotopyEquiv.trans hact_hequiv).trans (hsub_homeo.toHomotopyEquiv.trans e2.toHomotopyEquiv)⟩

private lemma contractible_of_simpleEquiv {Z Y : Type} [Fintype Z] [Fintype Y]
    {F : Finset (Finset Z)} {K : Finset (Finset Y)}
    (hF : IsSimpComplex F) (hK : IsSimpComplex K)
    (hcontrF : ContractibleSpace ↥(simpReal F))
    (hKF : ∀ P : ∀ {W : Type}, Finset (Finset W) → Prop,
      (∀ {W U : Type} {C : Finset (Finset W)} {D : Finset (Finset U)} (e : C ≃ D),
        (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
      (∀ {W : Type} {C : Finset (Finset W)} (σ τ),
        (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
        σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
        (P C ↔ P ((C.erase σ).erase τ))) →
      P K → P F) :
    ContractibleSpace ↥(simpReal K) := by
  by_contra hnotK
  have hnot_ordK : ¬ ContractibleSpace ↥(orderReal K) := by
    intro hc
    apply hnotK
    exact (((simpReal_homeo_activeReal K).trans (orderReal_homeo_activeReal hK).symm).contractibleSpace_iff).mpr hc
  have hnot_ordF : ¬ ContractibleSpace ↥(orderReal F) :=
    hKF (fun {W} C => ¬ ContractibleSpace ↥(orderReal C))
      (fun {W U} {C} {D} e he hnotC hD =>
        hnotC (((orderReal_homeo_of_facePosetIso e he).contractibleSpace_iff).mpr hD))
      (fun {W} {C} σ τ hC hσ hτ hτσ hcard hfree => by
        obtain ⟨heq⟩ := orderReal_hequiv_of_collapse hC hσ hτ hτσ hcard hfree
        exact not_congr heq.contractibleSpace_iff)
      hnot_ordK
  apply hnot_ordF
  exact (((orderReal_homeo_activeReal hF).trans (simpReal_homeo_activeReal F).symm).contractibleSpace_iff).mpr hcontrF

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

/-! ### Part 2: images of complexes under vertex maps -/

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

/-! ### Part 3: attaching cells -/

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

/-- The trace of a face on the new vertices. -/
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

/-- Homotopic attaching maps: the double cylinder collapses to either attaching complex. -/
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

/-- Collapses of the base that keep the attaching complex extend over the cells. -/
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

/-! ### Part 4: the comparison relation between two stages -/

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

/-- Restriction along a collapse of the first stage. -/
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

/-- Collapse classes. -/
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

/-! ### Part 5: cancelling a cell through a free face -/

private lemma red_free {X X' : Finset (Finset V)} {S S' : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} {E₀ : Finset L}
    {E : Finset V} (hX : Simp X) (hX' : ∀ s, s ∈ X' ↔ s = E ∨ s ∈ X)
    (hS' : ∀ i σ, σ ∈ S' i ↔ σ ∈ S i ∧ (i = i₀ → σ ≠ E₀))
    (hleg : ∀ i, ∀ σ ∈ S' i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w)
    (hS0 : Simp (S i₀)) (hE₀ : E₀ ∈ S i₀) (hcard : 2 ≤ E₀.card) (hmax : ∀ θ ∈ S i₀, E₀ ⊆ θ → θ = E₀)
    (hup : ∀ u ∈ E₀, ∀ v, u ≤ v → v ∈ E₀) (hinj : ∀ u ∈ E₀, ∀ v ∈ E₀, f i₀ u = f i₀ v → u = v)
    (hE : ∀ v, v ∈ E ↔ ∃ u ∈ E₀, f i₀ u = v) (hEn : E ∉ X) (hEX : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) :
    Red (Att X' S f) (Att X S' f) := by
  have hEne : E₀.Nonempty := Finset.card_pos.mp (by omega)
  have hEE : E.Nonempty := by obtain ⟨u, hu⟩ := hEne; exact ⟨_, (hE _).mpr ⟨u, hu, rfl⟩⟩
  have hdel : ∀ u ∈ E₀, E₀.erase u ∈ S' i₀ := by
    intro u hu
    refine (hS' _ _).mpr ⟨(hS0 _ hE₀).2 _ (Finset.erase_subset _ _) ?_, fun _ h => ?_⟩
    · apply Finset.card_pos.mp; rw [Finset.card_erase_of_mem hu]; omega
    · exact absurd (h ▸ hu) (Finset.notMem_erase _ _)
  -- the covering property and the shape of the removed faces
  have key : ∀ s ∈ Att X' S f, s ∉ Att X S' f →
      (∀ u ∈ E₀, (inr (i₀, some u) : V ⊕ ι × Option L) ∈ s ∨ inl (f i₀ u) ∈ s) ∧
      ((∀ y ∈ s, y = inr (i₀, none) ∨ ∃ u ∈ E₀, y = inr (i₀, some u)) ∨
       ∃ t, ∀ y ∈ s, (∃ u ∈ E₀, u ≤ t ∧ y = inr (i₀, some u)) ∨ ∃ u ∈ E₀, t ≤ u ∧ y = inl (f i₀ u)) := by
    intro s hs hsn
    obtain ⟨hne, ⟨w, hw, h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
    · rcases (hX' w).mp hw with rfl | hw
      · refine ⟨fun u hu => Or.inr ?_, Or.inr ⟨E₀.min' hEne, fun y hy => ?_⟩⟩
        · by_contra hnu
          refine hsn (mem_Att.mpr ⟨hne, Or.inl ⟨w.erase (f i₀ u), ?_, fun y hy => ?_⟩⟩)
          · obtain ⟨y, hy⟩ := hne
            obtain ⟨v, hv, rfl⟩ := h y hy
            refine hEX _ (Finset.erase_subset _ _) ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hy), hv⟩⟩ fun h => ?_
            have := (hE (f i₀ u)).mpr ⟨u, hu, rfl⟩
            rw [← h] at this
            exact absurd this (Finset.notMem_erase _ _)
          · obtain ⟨v, hv, rfl⟩ := h y hy
            exact ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hy), hv⟩, rfl⟩
        · obtain ⟨v, hv, rfl⟩ := h y hy
          obtain ⟨u, hu, rfl⟩ := (hE v).mp hv
          exact Or.inr ⟨u, hu, Finset.min'_le _ _ hu, rfl⟩
      · exact (hsn (mem_Att.mpr ⟨hne, Or.inl ⟨w, hw, h⟩⟩)).elim
    · by_cases hσ' : i = i₀ ∧ σ = E₀
      · obtain ⟨rfl, rfl⟩ := hσ'
        refine ⟨fun u hu => ?_, Or.inl h⟩
        by_contra hnu
        push Not at hnu
        refine hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inl ⟨i, σ.erase u, hdel u hu, fun y hy => ?_⟩)⟩)
        rcases h y hy with rfl | ⟨v, hv, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu.1 (h ▸ hy), hv⟩, rfl⟩
      · refine (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inl ⟨i, σ, (hS' _ _).mpr ⟨hσ, fun h1 h2 => hσ' ⟨h1, h2⟩⟩, h⟩)⟩)).elim
    · by_cases hσ' : i = i₀ ∧ σ = E₀
      · obtain ⟨rfl, rfl⟩ := hσ'
        refine ⟨fun u hu => ?_, Or.inr ⟨t, h⟩⟩
        by_contra hnu
        push Not at hnu
        refine hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inr ⟨i, σ.erase u, hdel u hu, t, fun y hy => ?_⟩)⟩)
        rcases h y hy with ⟨v, hv, hvt, rfl⟩ | ⟨v, hv, hvt, rfl⟩
        · exact Or.inl ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu.1 (h ▸ hy), hv⟩, hvt, rfl⟩
        · exact Or.inr ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu.2 (h ▸ hy), hv⟩, hvt, rfl⟩
      · refine (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inr ⟨i, σ, (hS' _ _).mpr ⟨hσ, fun h1 h2 => hσ' ⟨h1, h2⟩⟩, t, h⟩)⟩)).elim
  have hEw : ∀ w ∈ X, ¬ ∀ u ∈ E₀, f i₀ u ∈ w := by
    intro w hw h
    refine hEn ((hX w hw).2 E (fun v hv => ?_) hEE)
    obtain ⟨u, hu, rfl⟩ := (hE v).mp hv; exact h u hu
  have hcov : ∀ s ∈ Att X S' f, ¬ ∀ u ∈ E₀, (inr (i₀, some u) : V ⊕ ι × Option L) ∈ s ∨ inl (f i₀ u) ∈ s := by
    intro s hs hc
    obtain ⟨hne, ⟨w, hw, h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
    · refine hEw w hw fun u hu => ?_
      rcases hc u hu with h' | h' <;> obtain ⟨v, hv, h2⟩ := h _ h'
      · simp at h2
      · rw [inl.injEq] at h2; exact h2 ▸ hv
    · have : ∀ u ∈ E₀, i₀ = i ∧ u ∈ σ := by
        intro u hu
        rcases hc u hu with h' | h' <;> rcases h _ h' with h2 | ⟨v, hv, h2⟩
        · simp at h2
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h2; exact ⟨h2.1, h2.2 ▸ hv⟩
        · simp at h2
        · simp at h2
      obtain ⟨u, hu⟩ := hEne
      obtain ⟨rfl, _⟩ := this u hu
      obtain ⟨h1, h2⟩ := (hS' _ _).mp hσ
      exact h2 rfl (hmax σ h1 fun u hu => (this u hu).2)
    · by_cases hex : ∃ u ∈ E₀, (inr (i₀, some u) : V ⊕ ι × Option L) ∈ s
      · obtain ⟨u₁, hu₁, h1⟩ := hex
        have h2 : i₀ = i ∧ u₁ ≤ t := by
          rcases h _ h1 with ⟨v, hv, hvt, h2⟩ | ⟨v, hv, hvt, h2⟩
          · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h2; exact ⟨h2.1, h2.2 ▸ hvt⟩
          · simp at h2
        obtain ⟨rfl, h3⟩ := h2
        obtain ⟨h4, h5⟩ := (hS' _ _).mp hσ
        refine h5 rfl (hmax σ h4 fun u hu => ?_)
        rcases hc u hu with h' | h' <;> rcases h _ h' with ⟨v, hv, hvt, h2⟩ | ⟨v, hv, hvt, h2⟩
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h2; exact h2.2 ▸ hv
        · simp at h2
        · simp at h2
        · rw [inl.injEq] at h2
          exact hinj u hu v (hup u₁ hu₁ v (h3.trans hvt)) h2 ▸ hv
      · push Not at hex
        obtain ⟨w, hw, hw'⟩ := hleg i σ hσ
        refine hEw w hw fun u hu => ?_
        rcases h _ ((hc u hu).resolve_left (hex u hu)) with ⟨v, hv, hvt, h2⟩ | ⟨v, hv, hvt, h2⟩
        · simp at h2
        · rw [inl.injEq] at h2; exact h2 ▸ hw' v hv
  let κ : Finset (V ⊕ ι × Option L) → (Finset L)ᵒᵈ := fun s => OrderDual.toDual (E₀.filter fun u => inl (f i₀ u) ∈ s)
  let x : (Finset L)ᵒᵈ → V ⊕ ι × Option L := fun K =>
    if h : (OrderDual.ofDual K).Nonempty then inr (i₀, some ((OrderDual.ofDual K).min' h)) else inr (i₀, none)
  have hx : ∀ s, (∃ e ∈ E₀, inl (f i₀ e) ∈ s ∧ (∀ u ∈ E₀, inl (f i₀ u) ∈ s → e ≤ u) ∧ x (κ s) = inr (i₀, some e)) ∨
      ((∀ u ∈ E₀, inl (f i₀ u) ∉ s) ∧ x (κ s) = inr (i₀, none)) := by
    intro s
    by_cases h : (E₀.filter fun u => (inl (f i₀ u) : V ⊕ ι × Option L) ∈ s).Nonempty
    · left
      have h1 := Finset.mem_filter.mp (Finset.min'_mem _ h)
      refine ⟨_, h1.1, h1.2, fun u hu hus => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hu, hus⟩), ?_⟩
      exact dif_pos h
    · right
      refine ⟨fun u hu hus => h ⟨u, Finset.mem_filter.mpr ⟨hu, hus⟩⟩, dif_neg h⟩
  have hκi : ∀ s p, κ (insert (inr p) s) = κ s := by intro s p; simp [κ]
  have hκe : ∀ s p, κ (s.erase (inr p)) = κ s := by intro s p; simp [κ]
  refine matchRed simp_Att simp_Att ?_ κ x ?_ ?_ ?_
  · intro s hs
    obtain ⟨hne, h⟩ := mem_Att.mp hs
    refine mem_Att.mpr ⟨hne, h.imp (fun ⟨w, hw, h⟩ => ⟨w, (hX' w).mpr (Or.inr hw), h⟩) (Or.imp ?_ ?_)⟩
    · rintro ⟨i, σ, hσ, h⟩; exact ⟨i, σ, ((hS' _ _).mp hσ).1, h⟩
    · rintro ⟨i, σ, hσ, h⟩; exact ⟨i, σ, ((hS' _ _).mp hσ).1, h⟩
  · intro s s' h
    change OrderDual.toDual _ ≤ OrderDual.toDual _
    rw [OrderDual.toDual_le_toDual]
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨h1, h h2⟩
  · intro s hs hsn
    obtain ⟨hc, hsh⟩ := key s hs hsn
    rcases hx s with ⟨e, he, h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [h3]
      refine ⟨mem_Att.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr ⟨i₀, E₀, hE₀, e, fun y hy => ?_⟩)⟩, hκi _ _⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inl ⟨e, he, le_rfl, rfl⟩
      rcases hsh with hsh | ⟨t, hsh⟩
      · rcases hsh _ h1 with h | ⟨u, _, h⟩ <;> simp at h
      have hte : t ≤ e := by
        rcases hsh _ h1 with ⟨v, hv, hvt, h⟩ | ⟨v, hv, hvt, h⟩
        · simp at h
        · rw [inl.injEq] at h; exact hinj e he v hv h ▸ hvt
      rcases hsh y hy with ⟨v, hv, hvt, rfl⟩ | ⟨v, hv, hvt, rfl⟩
      · exact Or.inl ⟨v, hv, hvt.trans hte, rfl⟩
      · exact Or.inr ⟨v, hv, h2 v hv hy, rfl⟩
    · rw [h2]
      refine ⟨mem_Att.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inl ⟨i₀, E₀, hE₀, fun y hy => ?_⟩)⟩, hκi _ _⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inl rfl
      rcases hsh with hsh | ⟨t, hsh⟩
      · exact hsh y hy
      · rcases hsh y hy with ⟨v, hv, hvt, rfl⟩ | ⟨v, hv, hvt, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩
        · exact (h1 v hv hy).elim
  · intro s hs hsn
    obtain ⟨hc, hsh⟩ := key s hs hsn
    have hc' : ∀ u ∈ E₀, (inr (i₀, some u) : V ⊕ ι × Option L) ∈ s.erase (x (κ s)) ∨ inl (f i₀ u) ∈ s.erase (x (κ s)) := by
      intro u hu
      rcases hx s with ⟨e, he, h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [h3]
        by_cases hue : u = e
        · subst hue; exact Or.inr (Finset.mem_erase.mpr ⟨by simp, h1⟩)
        · exact (hc u hu).imp (fun h => Finset.mem_erase.mpr ⟨by simpa using hue, h⟩) fun h => Finset.mem_erase.mpr ⟨by simp, h⟩
      · rw [h2]
        exact (hc u hu).imp (fun h => Finset.mem_erase.mpr ⟨by simp, h⟩) fun h => Finset.mem_erase.mpr ⟨by simp, h⟩
    refine ⟨?_, fun h => hcov _ h hc', ?_⟩
    · obtain ⟨u, hu⟩ := hEne
      rcases hc' u hu with h | h <;> exact ⟨_, h⟩
    · rcases hx s with ⟨e, he, h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [h3]; exact hκe _ _
      · rw [h2]; exact hκe _ _

/-- The trace of a face on the vertices of one cell. -/
private noncomputable def tr (i₀ : ι) (s : Finset (V ⊕ ι × Option L)) : Finset L := univ.filter fun u => inr (i₀, some u) ∈ s
private lemma mem_tr {i₀ : ι} {s : Finset (V ⊕ ι × Option L)} {u : L} : u ∈ tr i₀ s ↔ inr (i₀, some u) ∈ s := by simp [tr]
private noncomputable def ch (i₀ : ι) (σ : Finset L) : Finset (V ⊕ ι × Option L) :=
  insert (inr (i₀, none)) (σ.image fun u => inr (i₀, some u))
private lemma mem_ch {i₀ : ι} {σ : Finset L} {y : V ⊕ ι × Option L} :
    y ∈ ch i₀ σ ↔ y = inr (i₀, none) ∨ ∃ u ∈ σ, y = inr (i₀, some u) := by
  simp only [ch, Finset.mem_insert, Finset.mem_image, eq_comm]
private lemma tr_ch (i₀ : ι) (σ : Finset L) : tr i₀ (ch i₀ σ : Finset (V ⊕ ι × Option L)) = σ := by
  ext u; rw [mem_tr, mem_ch]; simp

private lemma cone_face {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} (hS0 : Simp (S i₀))
    {s : Finset (V ⊕ ι × Option L)} (hs : s ∈ Att X S f) (hc : inr (i₀, none) ∈ s) :
    s = ch i₀ (tr i₀ s) ∧ (tr i₀ s = ∅ ∨ tr i₀ s ∈ S i₀) := by
  obtain ⟨hne, ⟨w, hw, h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
  · obtain ⟨v, _, h⟩ := h _ hc; simp at h
  · have : i₀ = i := by
      rcases h _ hc with h | ⟨u, _, h⟩
      · simpa using h
      · simp at h
    subst this
    refine ⟨?_, ?_⟩
    · ext y
      rw [mem_ch]
      constructor
      · intro hy
        rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, mem_tr.mpr hy, rfl⟩
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact hc
        · exact mem_tr.mp hu
    · rcases (tr i₀ s).eq_empty_or_nonempty with h' | h'
      · exact Or.inl h'
      · refine Or.inr ((hS0 σ hσ).2 _ (fun u hu => ?_) h')
        rcases h _ (mem_tr.mp hu) with h | ⟨v, hv, h⟩
        · simp at h
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at h; exact h ▸ hv
  · rcases h _ hc with ⟨v, _, _, h⟩ | ⟨v, _, _, h⟩ <;> simp at h

private noncomputable def Cn (A : Finset (Finset (V ⊕ ι × Option L))) (i₀ : ι) (C : Finset (Finset L)) :
    Finset (Finset (V ⊕ ι × Option L)) := A.filter fun s => inr (i₀, none) ∈ s → tr i₀ s = ∅ ∨ tr i₀ s ∈ C

private lemma mem_Cn {A : Finset (Finset (V ⊕ ι × Option L))} {i₀ : ι} {C : Finset (Finset L)} {s} :
    s ∈ Cn A i₀ C ↔ s ∈ A ∧ (inr (i₀, none) ∈ s → tr i₀ s = ∅ ∨ tr i₀ s ∈ C) := by simp [Cn]

private lemma ch_mem {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} {σ : Finset L} (h : σ ∈ S i₀) :
    ch i₀ σ ∈ Att X S f :=
  mem_Att.mpr ⟨⟨_, mem_ch.mpr (Or.inl rfl)⟩, Or.inr (Or.inl ⟨i₀, σ, h, fun y hy => mem_ch.mp hy⟩)⟩

private lemma ch_inj {i₀ : ι} {σ τ : Finset L} (h : (ch i₀ σ : Finset (V ⊕ ι × Option L)) = ch i₀ τ) : σ = τ := by
  rw [← tr_ch (V := V) i₀ σ, h, tr_ch]

private lemma simp_Cn {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} {C : Finset (Finset L)} (hC : Simp C) :
    Simp (Cn (Att X S f) i₀ C) := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_Cn.mp hs
  refine ⟨(simp_Att s h1).1, fun t hts ht => mem_Cn.mpr ⟨(simp_Att s h1).2 t hts ht, fun hc => ?_⟩⟩
  have hsub : tr i₀ t ⊆ tr i₀ s := fun u hu => mem_tr.mpr (hts (mem_tr.mp hu))
  rcases (tr i₀ t).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · rcases h2 (hts hc) with h' | h'
    · rw [h'] at hsub; exact Or.inl (Finset.subset_empty.mp hsub)
    · exact Or.inr ((hC _ h').2 _ hsub h)

private lemma EC_Cn {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} (hS0 : Simp (S i₀))
    {C C' : Finset (Finset L)} (hCS : C ⊆ S i₀) (h : EC C C') : EC (Cn (Att X S f) i₀ C) (Cn (Att X S f) i₀ C') := by
  obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := h
  have hmem : ∀ s, s ∈ C' ↔ s ≠ τ ∧ s ≠ σ ∧ s ∈ C := EC_mem hdef
  have hin : ∀ ρ ∈ C, (ch i₀ ρ : Finset (V ⊕ ι × Option L)) ∈ Cn (Att X S f) i₀ C := fun ρ hρ =>
    mem_Cn.mpr ⟨ch_mem (hCS hρ), fun _ => Or.inr (by rw [tr_ch]; exact hρ)⟩
  have hcard : ∀ ρ : Finset L, (ch i₀ ρ : Finset (V ⊕ ι × Option L)).card = ρ.card + 1 := by
    intro ρ
    unfold ch
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective]
    intro a b h; simpa using h
  have hss : (ch i₀ τ : Finset (V ⊕ ι × Option L)) ⊆ ch i₀ σ := by
    intro y hy
    rcases mem_ch.mp hy with h | ⟨u, hu, h⟩
    · exact mem_ch.mpr (Or.inl h)
    · exact mem_ch.mpr (Or.inr ⟨u, h3.subset hu, h⟩)
  refine EC_mk (simp_Cn hC) (ch i₀ σ) (ch i₀ τ) (hin σ h1) (hin τ h2) ⟨hss, fun h => ?_⟩ (by rw [hcard, hcard, h4]) ?_ ?_
  · have := Finset.card_le_card h
    rw [hcard, hcard] at this; omega
  · intro ρ hρ hτρ
    obtain ⟨h6, h7⟩ := mem_Cn.mp hρ
    have hc : inr (i₀, none) ∈ ρ := hτρ.subset (mem_ch.mpr (Or.inl rfl))
    have h8 := (cone_face hS0 h6 hc).1
    have hsub : τ ⊆ tr i₀ ρ := fun u hu => mem_tr.mpr (hτρ.subset (mem_ch.mpr (Or.inr ⟨u, hu, rfl⟩)))
    have hne : τ ≠ tr i₀ ρ := by
      intro h; rw [← h] at h8; exact hτρ.ne h8.symm
    rcases h7 hc with h9 | h9
    · rw [h9] at hsub hne; exact (hne (Finset.subset_empty.mp hsub)).elim
    · rw [h8, h5 _ h9 (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)]
  · intro s
    rw [mem_Cn, mem_Cn]
    constructor
    · rintro ⟨h6, h7⟩
      refine ⟨?_, ?_, h6, fun hc => (h7 hc).imp id fun h => ((hmem _).mp h).2.2⟩
      · rintro rfl
        rcases h7 (mem_ch.mpr (Or.inl rfl)) with h | h <;> rw [tr_ch] at h
        · exact (hC τ h2).1.ne_empty h
        · exact ((hmem _).mp h).1 rfl
      · rintro rfl
        rcases h7 (mem_ch.mpr (Or.inl rfl)) with h | h <;> rw [tr_ch] at h
        · exact (hC σ h1).1.ne_empty h
        · exact ((hmem _).mp h).2.1 rfl
    · rintro ⟨h6, h7, h8, h9⟩
      refine ⟨h8, fun hc => (h9 hc).imp id fun h => (hmem _).mpr ⟨?_, ?_, h⟩⟩
      · intro h'; exact h6 (h' ▸ (cone_face hS0 h8 hc).1)
      · intro h'; exact h7 (h' ▸ (cone_face hS0 h8 hc).1)

/-- A cell attached along a collapsible complex can be removed. -/
private lemma red_disc {X : Finset (Finset V)} {S S' : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} {v : L}
    (hS' : ∀ i σ, σ ∈ S' i ↔ σ ∈ S i ∧ i ≠ i₀)
    (hleg : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w)
    (hS0 : Simp (S i₀)) (hD : Red (S i₀) {{v}}) : Red (Att X S f) (Att X S' f) := by
  have h1 : ∀ C, Red C {{v}} → C ⊆ S i₀ → Red (Cn (Att X S f) i₀ C) (Cn (Att X S f) i₀ {{v}}) := by
    intro C h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | head hE hR ih => intro hC; exact Relation.ReflTransGen.head (EC_Cn hS0 hC hE) (ih (hE.sub.trans hC))
  have h2 : Cn (Att X S f) i₀ (S i₀) = Att X S f := by
    ext s
    rw [mem_Cn]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hc => (cone_face hS0 h hc).2⟩⟩
  have hv : ({v} : Finset L) ∈ S i₀ := Red.sub hD (Finset.mem_singleton_self _)
  have hsv : Simp ({{v}} : Finset (Finset L)) := by
    intro s hs
    rw [Finset.mem_singleton] at hs; subst hs
    refine ⟨Finset.singleton_nonempty _, fun t hts ht => ?_⟩
    rw [Finset.mem_singleton]
    exact (Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty
  let A₀ := (Att X S f).filter fun s => inr (i₀, none) ∉ s
  have hA₀ : ∀ s, s ∈ A₀ ↔ s ∈ Att X S f ∧ inr (i₀, none) ∉ s := fun s => Finset.mem_filter
  have hsA₀ : Simp A₀ := by
    intro s hs
    obtain ⟨h3, h4⟩ := (hA₀ s).mp hs
    exact ⟨(simp_Att s h3).1, fun t hts ht => (hA₀ t).mpr ⟨(simp_Att s h3).2 t hts ht, fun h => h4 (hts h)⟩⟩
  have h3 : Red (Cn (Att X S f) i₀ {{v}}) A₀ := by
    refine matchRed (ι := Unit) (simp_Cn hsv) hsA₀ ?_ (fun _ => ()) (fun _ => inr (i₀, some v)) (fun _ _ _ => le_rfl) ?_ ?_
    · intro s hs
      obtain ⟨h3, h4⟩ := (hA₀ s).mp hs
      exact mem_Cn.mpr ⟨h3, fun h => (h4 h).elim⟩
    · intro s hs hsn
      obtain ⟨h4, h5⟩ := mem_Cn.mp hs
      have hc : inr (i₀, none) ∈ s := by by_contra h; exact hsn ((hA₀ s).mpr ⟨h4, h⟩)
      refine ⟨?_, rfl⟩
      have h6 := (cone_face hS0 h4 hc).1
      have h7 : insert (inr (i₀, some v)) s = ch i₀ {v} := by
        ext y
        rw [Finset.mem_insert, mem_ch, h6, mem_ch]
        rcases h5 hc with h | h
        · rw [h]; simp; tauto
        · rw [Finset.mem_singleton.mp h]; simp; tauto
      rw [h7]
      exact mem_Cn.mpr ⟨ch_mem hv, fun _ => Or.inr (by rw [tr_ch]; exact Finset.mem_singleton_self _)⟩
    · intro s hs hsn
      obtain ⟨h4, h5⟩ := mem_Cn.mp hs
      have hc : inr (i₀, none) ∈ s := by by_contra h; exact hsn ((hA₀ s).mpr ⟨h4, h⟩)
      have hc' : inr (i₀, none) ∈ s.erase (inr (i₀, some v)) := Finset.mem_erase.mpr ⟨by simp, hc⟩
      exact ⟨⟨_, hc'⟩, fun h => ((hA₀ _).mp h).2 hc', rfl⟩
  have h4 : Red A₀ (Att X S' f) := by
    let κ : Finset (V ⊕ ι × Option L) → (Finset L)ᵒᵈ := fun s => OrderDual.toDual (tr i₀ s)
    let x : (Finset L)ᵒᵈ → V ⊕ ι × Option L := fun K =>
      if h : (OrderDual.ofDual K).Nonempty then inl (f i₀ ((OrderDual.ofDual K).max' h)) else inr (i₀, none)
    have key : ∀ s ∈ A₀, s ∉ Att X S' f → ∃ σ ∈ S i₀, ∃ u₀ ∈ σ, inr (i₀, some u₀) ∈ s ∧ x (κ s) = inl (f i₀ u₀) ∧
        ∀ y ∈ s, (∃ u ∈ σ, u ≤ u₀ ∧ y = inr (i₀, some u)) ∨ ∃ u ∈ σ, u₀ ≤ u ∧ y = inl (f i₀ u) := by
      intro s hs hsn
      obtain ⟨hs, hc⟩ := (hA₀ s).mp hs
      have fin : ∀ (hK : (tr i₀ s).Nonempty), inr (i₀, some ((tr i₀ s).max' hK)) ∈ s ∧ x (κ s) = inl (f i₀ ((tr i₀ s).max' hK)) ∧
          ∀ u, inr (i₀, some u) ∈ s → u ≤ (tr i₀ s).max' hK := fun hK =>
        ⟨mem_tr.mp (Finset.max'_mem _ hK), dif_pos hK, fun u hu => Finset.le_max' _ _ (mem_tr.mpr hu)⟩
      obtain ⟨hne, hb | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
      · exact (hsn (mem_Att.mpr ⟨hne, Or.inl hb⟩)).elim
      · by_cases hi : i = i₀
        · subst hi
          have h' : ∀ y ∈ s, ∃ u ∈ σ, y = inr (i, some u) := fun y hy =>
            (h y hy).resolve_left fun h => hc (h ▸ hy)
          have hK : (tr i s).Nonempty := by
            obtain ⟨y, hy⟩ := hne
            obtain ⟨u, hu, rfl⟩ := h' y hy; exact ⟨u, mem_tr.mpr hy⟩
          obtain ⟨f1, f2, f3⟩ := fin hK
          obtain ⟨u, hu, he⟩ := h' _ f1
          simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at he
          refine ⟨σ, hσ, _, he ▸ hu, f1, f2, fun y hy => ?_⟩
          obtain ⟨u, hu, rfl⟩ := h' y hy
          exact Or.inl ⟨u, hu, f3 u hy, rfl⟩
        · exact (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inl ⟨i, σ, (hS' _ _).mpr ⟨hσ, hi⟩, h⟩)⟩)).elim
      · by_cases hi : i = i₀
        · subst hi
          have hK : (tr i s).Nonempty := by
            by_contra hK
            rw [Finset.not_nonempty_iff_eq_empty] at hK
            obtain ⟨w, hw, hw'⟩ := hleg i σ hσ
            refine hsn (mem_Att.mpr ⟨hne, Or.inl ⟨w, hw, fun y hy => ?_⟩⟩)
            rcases h y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl⟩
            · have := mem_tr.mpr hy; rw [hK] at this; exact absurd this (Finset.notMem_empty _)
            · exact ⟨_, hw' u hu, rfl⟩
          obtain ⟨f1, f2, f3⟩ := fin hK
          have hu₀ : (tr i s).max' hK ∈ σ ∧ (tr i s).max' hK ≤ t := by
            rcases h _ f1 with ⟨u, hu, hut, he⟩ | ⟨u, hu, hut, he⟩
            · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at he
              rw [he]; exact ⟨hu, hut⟩
            · simp at he
          refine ⟨σ, hσ, _, hu₀.1, f1, f2, fun y hy => ?_⟩
          rcases h y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, hut, rfl⟩
          · exact Or.inl ⟨u, hu, f3 u hy, rfl⟩
          · exact Or.inr ⟨u, hu, hu₀.2.trans hut, rfl⟩
        · exact (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inr ⟨i, σ, (hS' _ _).mpr ⟨hσ, hi⟩, t, h⟩)⟩)).elim
    have hno : ∀ s ∈ Att X S' f, ∀ o, inr (i₀, o) ∉ s := by
      intro s hs o ho
      obtain ⟨hne, ⟨w, hw, h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
      · obtain ⟨v, _, h⟩ := h _ ho; simp at h
      · refine ((hS' _ _).mp hσ).2 ?_
        rcases h _ ho with h | ⟨u, _, h⟩ <;> simp only [inr.injEq, Prod.mk.injEq] at h <;> exact h.1.symm
      · refine ((hS' _ _).mp hσ).2 ?_
        rcases h _ ho with ⟨u, _, _, h⟩ | ⟨u, _, _, h⟩
        · simp only [inr.injEq, Prod.mk.injEq] at h; exact h.1.symm
        · simp at h
    have hκi : ∀ s v, κ (insert (inl v) s) = κ s := by intro s v; simp [κ, tr]
    have hκe : ∀ s v, κ (s.erase (inl v)) = κ s := by intro s v; simp [κ, tr]
    refine matchRed hsA₀ simp_Att ?_ κ x ?_ ?_ ?_
    · intro s hs
      refine (hA₀ s).mpr ⟨?_, hno s hs none⟩
      obtain ⟨hne, h⟩ := mem_Att.mp hs
      refine mem_Att.mpr ⟨hne, h.imp id (Or.imp ?_ ?_)⟩
      · rintro ⟨i, σ, hσ, h⟩; exact ⟨i, σ, ((hS' _ _).mp hσ).1, h⟩
      · rintro ⟨i, σ, hσ, h⟩; exact ⟨i, σ, ((hS' _ _).mp hσ).1, h⟩
    · intro s s' h
      change OrderDual.toDual _ ≤ OrderDual.toDual _
      rw [OrderDual.toDual_le_toDual]
      intro u hu; exact mem_tr.mpr (h (mem_tr.mp hu))
    · intro s hs hsn
      obtain ⟨σ, hσ, u₀, hu₀, f1, f2, f3⟩ := key s hs hsn
      rw [f2]
      refine ⟨(hA₀ _).mpr ⟨mem_Att.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr ⟨i₀, σ, hσ, u₀, fun y hy => ?_⟩)⟩, ?_⟩, hκi _ _⟩
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inr ⟨u₀, hu₀, le_rfl, rfl⟩
        · exact f3 y hy
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · simp at h
        · exact ((hA₀ s).mp hs).2 h
    · intro s hs hsn
      obtain ⟨σ, hσ, u₀, hu₀, f1, f2, f3⟩ := key s hs hsn
      rw [f2]
      have hm : inr (i₀, some u₀) ∈ s.erase (inl (f i₀ u₀)) := Finset.mem_erase.mpr ⟨by simp, f1⟩
      exact ⟨⟨_, hm⟩, fun h => hno _ h _ hm, hκe _ _⟩
  have h5 := h1 _ hD (Finset.Subset.refl _)
  rw [h2] at h5
  exact (h5.trans h3).trans h4

/-! ### Part 6: padding of cells and spheres -/

private lemma Img_pad {ι' L' : Type} [Fintype ι'] [Fintype L'] [LinearOrder L'] {X : Finset (Finset V)}
    {S : ι → Finset (Finset L)} {f : ι → L → V} {S₂ : ι' → Finset (Finset L')} {f₂ : ι' → L' → V} (ε : ι → ι') (hε : Injective ε)
    (η : L ↪o L') (hS : ∀ i₂ σ₂, σ₂ ∈ S₂ i₂ ↔ ∃ i, ε i = i₂ ∧ σ₂ ∈ Img η (S i)) (hf : ∀ i u, f₂ (ε i) (η u) = f i u) :
    Injective (Sum.map (id : V → V) (Prod.map ε (Option.map η))) ∧
    Img (Sum.map (id : V → V) (Prod.map ε (Option.map η))) (Att X S f) = Att X S₂ f₂ := by
  have hinj : Injective (Sum.map (id : V → V) (Prod.map ε (Option.map η))) :=
    Sum.map_injective.mpr ⟨injective_id, hε.prodMap (Option.map_injective η.injective)⟩
  refine ⟨hinj, ?_⟩
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
    obtain ⟨hne, h⟩ := mem_Att.mp hw
    refine mem_Att.mpr ⟨hne.image _, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · refine Or.inl ⟨w', hw', fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      exact ⟨v, hv, rfl⟩
    · refine Or.inr (Or.inl ⟨ε i, σ.image η, (hS _ _).mpr ⟨i, rfl, image_mem_Img hσ⟩, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨η u, Finset.mem_image_of_mem _ hu, rfl⟩
    · refine Or.inr (Or.inr ⟨ε i, σ.image η, (hS _ _).mpr ⟨i, rfl, image_mem_Img hσ⟩, η t, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · exact Or.inl ⟨η u, Finset.mem_image_of_mem _ hu, η.le_iff_le.mpr hut, rfl⟩
      · exact Or.inr ⟨η u, Finset.mem_image_of_mem _ hu, η.le_iff_le.mpr hut, by rw [hf]; rfl⟩
  · intro hs
    obtain ⟨hne, h⟩ := mem_Att.mp hs
    rcases h with ⟨w', hw', h⟩ | ⟨i₂, σ₂, hσ₂, h⟩ | ⟨i₂, σ₂, hσ₂, t, h⟩
    · refine mem_Img.mpr ⟨univ.filter fun x => Sum.map id (Prod.map ε (Option.map η)) x ∈ s, mem_Att.mpr ⟨?_, Or.inl ⟨w', hw', ?_⟩⟩, ?_⟩
      · obtain ⟨y, hy⟩ := hne
        obtain ⟨v, hv, rfl⟩ := h y hy
        exact ⟨inl v, by simpa using hy⟩
      · intro x hx
        obtain ⟨v, hv, hxv⟩ := h _ (Finset.mem_filter.mp hx).2
        exact ⟨v, hv, hinj hxv⟩
      · intro y
        constructor
        · intro hy
          obtain ⟨v, hv, rfl⟩ := h y hy
          exact ⟨inl v, by simpa using hy, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
    · obtain ⟨i, rfl, hσ₃⟩ := (hS _ _).mp hσ₂
      obtain ⟨σ, hσ, rfl⟩ := mem_Img_iff.mp hσ₃
      have h' : ∀ y ∈ s, y = Sum.map id (Prod.map ε (Option.map η)) (inr (i, none)) ∨
          ∃ u ∈ σ, y = Sum.map id (Prod.map ε (Option.map η)) (inr (i, some u)) := by
        intro y hy
        rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact Or.inl rfl
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
          exact Or.inr ⟨u', hu', rfl⟩
      refine mem_Img.mpr ⟨univ.filter fun x => Sum.map id (Prod.map ε (Option.map η)) x ∈ s,
        mem_Att.mpr ⟨?_, Or.inr (Or.inl ⟨i, σ, hσ, ?_⟩)⟩, ?_⟩
      · obtain ⟨y, hy⟩ := hne
        rcases h' y hy with rfl | ⟨u, hu, rfl⟩ <;> exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      · intro x hx
        rcases h' _ (Finset.mem_filter.mp hx).2 with h2 | ⟨u, hu, h2⟩
        · exact Or.inl (hinj h2)
        · exact Or.inr ⟨u, hu, hinj h2⟩
      · intro y
        constructor
        · intro hy
          rcases h' y hy with rfl | ⟨u, hu, rfl⟩ <;> exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
    · obtain ⟨i, rfl, hσ₃⟩ := (hS _ _).mp hσ₂
      obtain ⟨σ, hσ, rfl⟩ := mem_Img_iff.mp hσ₃
      have h' : ∀ y ∈ s, (∃ u ∈ σ, η u ≤ t ∧ y = Sum.map id (Prod.map ε (Option.map η)) (inr (i, some u))) ∨
          ∃ u ∈ σ, t ≤ η u ∧ y = Sum.map id (Prod.map ε (Option.map η)) (inl (f i u)) := by
        intro y hy
        rcases h y hy with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩ <;> obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        · exact Or.inl ⟨u', hu', hut, rfl⟩
        · exact Or.inr ⟨u', hu', hut, by rw [hf]; rfl⟩
      -- a threshold in the smaller order
      have ht : ∃ t' : L, (∀ u, inr (i, some u) ∈ (univ.filter fun x => Sum.map id (Prod.map ε (Option.map η)) x ∈ s) → u ≤ t') ∧
          ∀ u ∈ σ, t ≤ η u → (∃ x ∈ s, x = Sum.map id (Prod.map ε (Option.map η)) (inl (f i u))) → t' ≤ u := by
        by_cases hK : ((σ.filter fun u => t ≤ η u)).Nonempty
        · refine ⟨(σ.filter fun u => t ≤ η u).min' hK, fun u hu => ?_, fun u hu htu _ => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hu, htu⟩)⟩
          have h1 := (Finset.mem_filter.mp (Finset.min'_mem _ hK)).2
          rcases h' _ (Finset.mem_filter.mp hu).2 with ⟨v, _, hvt, h2⟩ | ⟨v, _, _, h2⟩
          · have h3 := hinj h2
            simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at h3
            rw [h3]
            exact η.le_iff_le.mp (hvt.trans h1)
          · have h3 := hinj h2; simp at h3
        · have hσne : σ.Nonempty := by
            obtain ⟨y, hy⟩ := hne
            rcases h' y hy with ⟨u, hu, _⟩ | ⟨u, hu, _⟩ <;> exact ⟨u, hu⟩
          refine ⟨σ.max' hσne, fun u hu => ?_, fun u hu htu _ => (hK ⟨u, Finset.mem_filter.mpr ⟨hu, htu⟩⟩).elim⟩
          rcases h' _ (Finset.mem_filter.mp hu).2 with ⟨v, hv, hvt, h2⟩ | ⟨v, _, _, h2⟩
          · have h3 := hinj h2
            simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at h3
            rw [h3]; exact Finset.le_max' _ _ hv
          · have h3 := hinj h2; simp at h3
      obtain ⟨t', ht1, ht2⟩ := ht
      refine mem_Img.mpr ⟨univ.filter fun x => Sum.map id (Prod.map ε (Option.map η)) x ∈ s,
        mem_Att.mpr ⟨?_, Or.inr (Or.inr ⟨i, σ, hσ, t', ?_⟩)⟩, ?_⟩
      · obtain ⟨y, hy⟩ := hne
        rcases h' y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl⟩ <;> exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        rcases h' _ hx' with ⟨u, hu, hut, h2⟩ | ⟨u, hu, hut, h2⟩
        · have h3 := hinj h2
          subst h3
          exact Or.inl ⟨u, hu, ht1 u hx, rfl⟩
        · exact Or.inr ⟨u, hu, ht2 u hu hut ⟨_, hx', h2⟩, hinj h2⟩
      · intro y
        constructor
        · intro hy
          rcases h' y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl⟩ <;> exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2

private def Sph (j m : ℕ) (T : Finset (Finset (Fin m))) : Prop :=
  ∃ (ψ : Fin m → Option (Fin (j + 1)) → ℝ)
    (h : C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ T, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
    (∀ σ ∈ T, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (h x).1 a = ∑ u, x.1 u * ψ u a) ∧ Bijective h

private lemma sph_pad {j m m' : ℕ} (η : Fin m ↪o Fin m') {T : Finset (Finset (Fin m))} (h : Sph j m T) : Sph j m' (Img η T) := by
  obtain ⟨ψ, h, h1, h2, h3⟩ := h
  have hoff : ∀ x : Fin m' → ℝ, x ∈ stdSimplex ℝ (Fin m') → (∃ σ ∈ Img η T, ∀ u, 0 < x u → u ∈ σ) → ∀ u, u ∉ Set.range η → x u = 0 := by
    rintro x hx ⟨σ, hσ, h4⟩ u hu
    by_contra h5
    have h6 := h4 u (lt_of_le_of_ne (hx.1 u) (Ne.symm h5))
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hσ
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h6
    exact hu ⟨v, rfl⟩
  have hsum : ∀ (x : Fin m' → ℝ), (∀ u, u ∉ Set.range η → x u = 0) → ∑ v, x (η v) = ∑ u, x u := by
    intro x hx
    refine Finset.sum_of_injOn η (η.injective.injOn) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun u _ hu => hx u ?_) (fun _ _ => rfl)
    simpa using hu
  let φ : C(↥{x : Fin m' → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ Img η T, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ T, ∀ u, 0 < x u → u ∈ σ}) :=
    ⟨fun x => ⟨fun v => x.1 (η v), ⟨fun v => x.2.1.1 _, by
        rw [hsum x.1 (hoff x.1 x.2.1 x.2.2)]; exact x.2.1.2⟩, by
        obtain ⟨σ, hσ, h4⟩ := x.2.2
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hσ
        refine ⟨w, hw, fun u hu => ?_⟩
        obtain ⟨v, hv, h5⟩ := Finset.mem_image.mp (h4 _ hu)
        exact η.injective h5 ▸ hv⟩,
      by
        refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
        exact (continuous_apply (η v)).comp continuous_subtype_val⟩
  have hφ : ∀ x v, (φ x).1 v = x.1 (η v) := fun _ _ => rfl
  refine ⟨Function.extend η ψ 0, h.comp φ, ?_, ?_, h3.comp ⟨?_, ?_⟩⟩
  · intro σ hσ
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hσ
    obtain ⟨a, ha⟩ := h1 w hw
    refine ⟨a, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [η.injective.extend_apply]; exact ha v hv
  · intro x a
    rw [ContinuousMap.comp_apply, h2]
    rw [← hsum (fun u => x.1 u * Function.extend η ψ 0 u a) fun u hu => by simp [hoff x.1 x.2.1 x.2.2 u hu]]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [η.injective.extend_apply, hφ]
  · intro x y hxy
    apply Subtype.ext
    funext u
    by_cases hu : u ∈ Set.range η
    · obtain ⟨v, rfl⟩ := hu
      rw [← hφ, ← hφ, hxy]
    · rw [hoff x.1 x.2.1 x.2.2 u hu, hoff y.1 y.2.1 y.2.2 u hu]
  · intro y
    have he : ∀ v, Function.extend η y.1 0 (η v) = y.1 v := fun v => η.injective.extend_apply _ _ _
    have he' : ∀ u, u ∉ Set.range η → Function.extend η y.1 0 u = 0 := fun u hu => by
      rw [Function.extend_apply' _ _ _ (by simpa using hu)]; rfl
    refine ⟨⟨Function.extend η y.1 0, ⟨fun u => ?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases hu : u ∈ Set.range η
      · obtain ⟨v, rfl⟩ := hu; rw [he]; exact y.2.1.1 v
      · rw [he' u hu]
    · rw [← hsum _ he']; simp only [he]; exact y.2.1.2
    · obtain ⟨σ, hσ, h4⟩ := y.2.2
      refine ⟨σ.image η, image_mem_Img hσ, fun u hu => ?_⟩
      by_cases hur : u ∈ Set.range η
      · obtain ⟨v, rfl⟩ := hur; rw [he] at hu; exact Finset.mem_image_of_mem _ (h4 v hu)
      · rw [he' u hur] at hu; exact absurd hu (lt_irrefl _)
    · apply Subtype.ext; funext v; exact he v

/-! ### Part 7: the trade of one cell -/

private lemma trade {a r m m₀ j : ℕ} {X T : Finset (Finset (Fin a))} {S : Fin r → Finset (Finset (Fin m))} {f : Fin r → Fin m → Fin a}
    {S₀ : Finset (Finset (Fin m₀))} {f₀ : Fin m₀ → Fin a} {E₀ : Finset (Fin m₀)} {v : Fin m₀} {E : Finset (Fin a)}
    (hX : Simp X) (hT : ∀ s, s ∈ T ↔ s = E ∨ s ∈ X)
    (hS : ∀ i, Simp (S i)) (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) (hSs : ∀ i, Sph j m (S i))
    (hS0 : Simp S₀) (hE₀ : E₀ ∈ S₀) (hcard : 2 ≤ E₀.card) (hmax : ∀ θ ∈ S₀, E₀ ⊆ θ → θ = E₀)
    (hup : ∀ u ∈ E₀, ∀ v, u ≤ v → v ∈ E₀) (hinj : ∀ u ∈ E₀, ∀ v ∈ E₀, f₀ u = f₀ v → u = v)
    (hE : ∀ v, v ∈ E ↔ ∃ u ∈ E₀, f₀ u = v) (hEn : E ∉ X) (hEX : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X)
    (hf₀ : ∀ θ ∈ S₀, θ ≠ E₀ → ∃ w ∈ X, ∀ u ∈ θ, f₀ u ∈ w) (hS0s : Sph j m₀ S₀)
    {D : Finset (Finset (Fin m₀))} (hD : ∀ σ, σ ∈ D ↔ σ ∈ S₀ ∧ σ ≠ E₀) (hDr : Red D {{v}}) :
    ∃ (r' m' : ℕ) (S' : Fin r' → Finset (Finset (Fin m'))) (f' : Fin r' → Fin m' → Fin a),
      (∀ i, Simp (S' i)) ∧ (∀ i, ∀ σ ∈ S' i, ∃ w ∈ T, ∀ u ∈ σ, f' i u ∈ w) ∧ (∀ i, Sph j m' (S' i)) ∧
      ∃ g : (Fin a ⊕ Fin r × Option (Fin m)) → (Fin a ⊕ Fin r' × Option (Fin m')), Injective g ∧
        Red (Att T S' f') (Img g (Att X S f)) := by
  have hEne : E₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hEne
  let η : Fin m ↪o Fin (m + m₀) := Fin.castAddOrderEmb m₀
  let η₀ : Fin m₀ ↪o Fin (m + m₀) := Fin.natAddOrderEmb m
  let S' : Fin (r + 1) → Finset (Finset (Fin (m + m₀))) := Fin.cons (Img η₀ S₀) fun i => Img η (S i)
  let f' : Fin (r + 1) → Fin (m + m₀) → Fin a :=
    Fin.cons (Function.extend η₀ f₀ fun _ => f₀ u₀) fun i => Function.extend η (f i) fun _ => f₀ u₀
  have hS'0 : S' 0 = Img η₀ S₀ := rfl
  have hS's : ∀ i, S' (Fin.succ i) = Img η (S i) := fun i => rfl
  have hf'0 : ∀ u, f' 0 (η₀ u) = f₀ u := fun u => η₀.injective.extend_apply f₀ (fun _ => f₀ u₀) u
  have hf's : ∀ i u, f' (Fin.succ i) (η u) = f i u := fun i u => η.injective.extend_apply (f i) (fun _ => f₀ u₀) u
  let S₁ : Fin (r + 1) → Finset (Finset (Fin (m + m₀))) := Fin.cons (Img η₀ D) fun i => Img η (S i)
  let S₂ : Fin (r + 1) → Finset (Finset (Fin (m + m₀))) := Fin.cons ∅ fun i => Img η (S i)
  have hS₁0 : S₁ 0 = Img η₀ D := rfl
  have hS₁s : ∀ i, S₁ (Fin.succ i) = Img η (S i) := fun i => rfl
  have hS₂0 : S₂ 0 = ∅ := rfl
  have hS₂s : ∀ i, S₂ (Fin.succ i) = Img η (S i) := fun i => rfl
  have hDs : D ⊆ S₀ := fun σ h => ((hD σ).mp h).1
  have hsD : Simp D := by
    intro s hs
    obtain ⟨h1, h2⟩ := (hD s).mp hs
    refine ⟨(hS0 s h1).1, fun t hts ht => (hD t).mpr ⟨(hS0 s h1).2 t hts ht, ?_⟩⟩
    rintro rfl; exact h2 (hmax s h1 hts)
  have hSS : ∀ i σ, σ ∈ S₁ i ↔ σ ∈ S' i ∧ (i = 0 → σ ≠ E₀.image η₀) := by
    intro i σ
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hS₁0, hS'0]
      constructor
      · intro h
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp h
        exact ⟨image_mem_Img (hDs hw), fun _ h' => ((hD w).mp hw).2 (Finset.image_injective η₀.injective h')⟩
      · rintro ⟨h, h'⟩
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp h
        exact image_mem_Img ((hD w).mpr ⟨hw, fun h2 => h' rfl (h2 ▸ rfl)⟩)
    · rw [hS₁s, hS's]
      exact ⟨fun h => ⟨h, fun h' => (Fin.succ_ne_zero i h').elim⟩, fun h => h.1⟩
  have hleg1 : ∀ i, ∀ σ ∈ S₁ i, ∃ w ∈ X, ∀ u ∈ σ, f' i u ∈ w := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro σ hσ
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp (hS₁0 ▸ hσ)
      obtain ⟨h1, h2⟩ := (hD w).mp hw
      obtain ⟨w', hw', h3⟩ := hf₀ w h1 h2
      refine ⟨w', hw', fun u hu => ?_⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      rw [hf'0]; exact h3 u' hu'
    · intro σ hσ
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp (hS₁s i ▸ hσ)
      obtain ⟨w', hw', h3⟩ := hf i w hw
      refine ⟨w', hw', fun u hu => ?_⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      rw [hf's]; exact h3 u' hu'
  have hET : E ∈ T := (hT E).mpr (Or.inl rfl)
  obtain ⟨hg, hpad⟩ := Img_pad (V := Fin a) (X := X) (S := S) (f := f) (S₂ := S₂) (f₂ := f') Fin.succ (Fin.succ_injective r) η
    (by
      intro i₂ σ₂
      constructor
      · refine Fin.cases ?_ (fun i => ?_) i₂
        · intro h; rw [hS₂0] at h; exact absurd h (Finset.notMem_empty _)
        · intro h; exact ⟨i, rfl, hS₂s i ▸ h⟩
      · rintro ⟨i, rfl, h⟩; rw [hS₂s]; exact h) hf's
  refine ⟨r + 1, m + m₀, S', f', ?_, ?_, ?_, _, hg, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hS'0]; exact simp_Img hS0
    · rw [hS's]; exact simp_Img (hS i)
  · intro i σ hσ
    by_cases h : i = 0 ∧ σ = E₀.image η₀
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨E, hET, fun u hu => ?_⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      rw [hf'0]; exact (hE _).mpr ⟨u', hu', rfl⟩
    · obtain ⟨w, hw, h1⟩ := hleg1 i σ ((hSS i σ).mpr ⟨hσ, fun h1 h2 => h ⟨h1, h2⟩⟩)
      exact ⟨w, (hT w).mpr (Or.inr hw), h1⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hS'0]; exact sph_pad η₀ hS0s
    · rw [hS's]; exact sph_pad η (hSs i)
  · rw [hpad]
    refine Relation.ReflTransGen.trans (red_free (i₀ := 0) (E₀ := E₀.image η₀) (E := E) hX hT hSS hleg1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hEn hEX)
      (red_disc (i₀ := 0) (v := η₀ v) ?_ hleg1 ?_ ?_)
    · rw [hS'0]; exact simp_Img hS0
    · rw [hS'0]; exact image_mem_Img hE₀
    · rw [Finset.card_image_of_injective _ η₀.injective]; exact hcard
    · intro θ hθ h
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp (hS'0 ▸ hθ)
      rw [hmax w hw ((Finset.image_subset_image_iff η₀.injective).mp h)]
    · intro u hu v huv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      have h1 : m + u'.1 ≤ v.1 := huv
      have hv := v.2
      have h2 : η₀ ⟨v.1 - m, by omega⟩ = v := by
        apply Fin.ext; change m + (v.1 - m) = v.1; omega
      rw [← h2]
      refine Finset.mem_image_of_mem _ (hup u' hu' _ ?_)
      change u'.1 ≤ v.1 - m; omega
    · intro u hu v hv h
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
      rw [hf'0, hf'0] at h; rw [hinj u' hu' v' hv' h]
    · intro w
      rw [hE]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨η₀ u, Finset.mem_image_of_mem _ hu, hf'0 u⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        exact ⟨u', hu', (hf'0 u').symm⟩
    · intro i σ
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hS₂0]; simp
      · rw [hS₂s, hS₁s]; simp [Fin.succ_ne_zero]
    · rw [hS₁0]; exact simp_Img hsD
    · rw [hS₁0]
      have h1 := Red_Img η₀.injective hDr
      have h2 : Img η₀ ({{v}} : Finset (Finset (Fin m₀))) = {{η₀ v}} := by
        ext s
        rw [mem_Img_iff]
        simp [eq_comm]
      rw [h2] at h1; exact h1

/-! ### Part 8: the bottom stage: the wedge with one sphere filled retracts to the smaller wedge -/

private def W (r k : ℕ) (t : Finset (Option (Fin r × Fin (k + 1)))) : Prop :=
  t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1

private lemma W_mono {r k : ℕ} {t t' : Finset (Option (Fin r × Fin (k + 1)))} (h : W r k t) (hs : t' ⊆ t) (hn : t'.Nonempty) : W r k t' :=
  ⟨hn, (Finset.card_le_card hs).trans h.2.1, fun a b ha hb => h.2.2 a b (hs ha) (hs hb)⟩

private def qq {r k : ℕ} : Option (Fin (r + 1) × Fin (k + 1)) → Option (Fin r × Fin (k + 1))
  | none => none
  | some (i, c) => Fin.cases (motive := fun _ => Option (Fin r × Fin (k + 1))) none (fun i' => some (i', c)) i

private def ss {r k : ℕ} : Option (Fin r × Fin (k + 1)) → Option (Fin (r + 1) × Fin (k + 1))
  | none => none
  | some (i, c) => some (i.succ, c)

private lemma qq_ss {r k : ℕ} (x : Option (Fin r × Fin (k + 1))) : qq (ss x) = x := by
  rcases x with _ | ⟨i, c⟩ <;> simp [qq, ss]

private lemma ss_qq {r k : ℕ} (y : Option (Fin (r + 1) × Fin (k + 1))) :
    (ss (qq y) = y ∧ ∀ c, y ≠ some (0, c)) ∨ ((∃ c, y = some (0, c)) ∧ qq y = none) := by
  rcases y with _ | ⟨i, c⟩
  · left; exact ⟨rfl, by simp⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · right; exact ⟨⟨c, rfl⟩, by simp [qq]⟩
    · left; exact ⟨by simp [qq, ss], by simp [Fin.succ_ne_zero]⟩

private lemma simp_of_iff {a r k : ℕ} (e : Fin a ≃ Option (Fin r × Fin (k + 1))) {X : Finset (Finset (Fin a))}
    (h : ∀ s, s ∈ X ↔ W r k (s.image e)) : Simp X := by
  intro s hs
  have hs' := (h s).mp hs
  exact ⟨Finset.image_nonempty.mp hs'.1, fun t hts ht => (h t).mpr (W_mono hs' (Finset.image_subset_image hts) (ht.image _))⟩

private lemma bottom {a r k : ℕ} (e : Fin a ≃ Option (Fin (r + 1) × Fin (k + 1))) {X T : Finset (Finset (Fin a))}
    (h : ∀ s, s ∈ X ↔ W (r + 1) k (s.image e)) {E : Finset (Fin a)}
    (hE : ∀ v, v ∈ E ↔ e v = none ∨ ∃ c, e v = some (0, c)) (hT : ∀ s, s ∈ T ↔ s = E ∨ s ∈ X)
    {b : ℕ} (e₂ : Fin b ≃ Option (Fin r × Fin (k + 1))) {Y : Finset (Finset (Fin b))} (hY : ∀ s, s ∈ Y ↔ W r k (s.image e₂)) :
    E.card = k + 2 ∧ (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) ∧ E ∉ X ∧ ∃ p, Good T Y p := by
  have hcard : E.card = k + 2 := by
    have h1 : E = (univ : Finset (Option (Fin (k + 1)))).image fun o => e.symm (o.map fun c => (0, c)) := by
      ext v
      rw [hE, Finset.mem_image]
      constructor
      · rintro (h1 | ⟨c, h1⟩)
        · exact ⟨none, Finset.mem_univ _, by simp [← h1]⟩
        · exact ⟨some c, Finset.mem_univ _, by simp [← h1]⟩
      · rintro ⟨_ | c, _, rfl⟩
        · left; simp
        · right; exact ⟨c, by simp⟩
    rw [h1, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      refine Option.map_injective (fun c c' h => ?_) (e.symm.injective hxy)
      simpa using h
  have hEX : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X := by
    intro t ht hne hn
    refine (h t).mpr ⟨hne.image _, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.injective]
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht, hn⟩)
      omega
    · intro x y hx hy
      have h0 : ∀ x, some x ∈ t.image e → x.1 = 0 := by
        intro x hx
        obtain ⟨v, hv, h1⟩ := Finset.mem_image.mp hx
        rcases (hE v).mp (ht hv) with h2 | ⟨c, h2⟩ <;> rw [h2] at h1
        · simp at h1
        · rw [Option.some.injEq] at h1; rw [← h1]
      rw [h0 x hx, h0 y hy]
  have hEn : E ∉ X := by
    intro hh
    have := ((h E).mp hh).2.1
    rw [Finset.card_image_of_injective _ e.injective] at this; omega
  have hX := simp_of_iff e h
  have hY' := simp_of_iff e₂ hY
  have hET : E ∈ T := (hT E).mpr (Or.inl rfl)
  have hTs : Simp T := by
    intro s hs
    rcases (hT s).mp hs with rfl | hs
    · refine ⟨Finset.card_pos.mp (by omega), fun t hts ht => (hT t).mpr ?_⟩
      by_cases hh : t = s
      · exact Or.inl hh
      · exact Or.inr (hEX t hts ht hh)
    · exact ⟨(hX s hs).1, fun t hts ht => (hT t).mpr (Or.inr ((hX s hs).2 t hts ht))⟩
  let p : Fin a → Fin b := fun v => e₂.symm (qq (e v))
  let g : Fin b → Fin a := fun x => e.symm (ss (e₂ x))
  have hpg : ∀ x, p (g x) = x := by intro x; simp [p, g, qq_ss]
  have hg : Injective g := fun x y hxy => by rw [← hpg x, hxy, hpg]
  have hEv : ∀ v, v ∈ E → g (p v) = e.symm none := by
    intro v hv
    rcases (hE v).mp hv with h1 | ⟨c, h1⟩ <;> simp [p, g, h1, qq, ss]
  -- a face lies in the filled sphere or is fixed by the retraction
  have hcl : ∀ τ ∈ T, (∀ v ∈ τ, v ∈ E) ∨ (τ ∈ X ∧ ∀ v ∈ τ, g (p v) = v) := by
    intro τ hτ
    by_cases hall : ∀ v ∈ τ, v ∈ E
    · exact Or.inl hall
    right
    have hτX : τ ∈ X := ((hT τ).mp hτ).resolve_left fun h' => hall (h' ▸ fun v hv => hv)
    refine ⟨hτX, fun v hv => ?_⟩
    push Not at hall
    obtain ⟨v₀, hv₀, h1⟩ := hall
    rw [hE] at h1
    push Not at h1
    have hw := ((h τ).mp hτX).2.2
    rcases ss_qq (e v) with ⟨h2, _⟩ | ⟨⟨c, h2⟩, _⟩
    · simp [p, g, h2]
    · exfalso
      rcases h3 : e v₀ with _ | ⟨i, c'⟩
      · exact h1.1 h3
      · have := hw (0, c) (i, c') (h2 ▸ Finset.mem_image_of_mem _ hv) (h3 ▸ Finset.mem_image_of_mem _ hv₀)
        simp only at this
        subst this
        exact h1.2 c' h3
  have hYX : ∀ w ∈ Y, w.image g ∈ X := by
    intro w hw
    have h1 := (hY w).mp hw
    refine (h _).mpr ⟨(Finset.image_nonempty.mp h1.1).image _ |>.image _, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_image_of_injective _ hg, ← Finset.card_image_of_injective _ e₂.injective]
      exact h1.2.1
    · have h2 : ∀ x, some x ∈ (w.image g).image e → ∃ y, some y ∈ w.image e₂ ∧ x.1 = Fin.succ y.1 := by
        intro x hx
        obtain ⟨v, hv, h3⟩ := Finset.mem_image.mp hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        rcases h4 : e₂ u with _ | y
        · simp [g, h4, ss] at h3
        · refine ⟨y, h4 ▸ Finset.mem_image_of_mem _ hu, ?_⟩
          simp only [g, h4, ss, Equiv.apply_symm_apply, Option.some.injEq] at h3
          rw [← h3]
      intro x y hx hy
      obtain ⟨x', hx', h3⟩ := h2 x hx
      obtain ⟨y', hy', h4⟩ := h2 y hy
      rw [h3, h4, h1.2.2 x' y' hx' hy']
  have hXY : ∀ τ ∈ X, (∀ v ∈ τ, g (p v) = v) → τ.image p ∈ Y := by
    intro τ hτ hfix
    have h1 := (h τ).mp hτ
    refine (hY _).mpr ⟨(Finset.image_nonempty.mp h1.1).image _ |>.image _, ?_, ?_⟩
    · refine Finset.card_image_le.trans (Finset.card_image_le.trans ?_)
      rw [← Finset.card_image_of_injective _ e.injective]; exact h1.2.1
    · have h2 : ∀ x, some x ∈ (τ.image p).image e₂ → ∃ y, some y ∈ τ.image e ∧ y.1 = Fin.succ x.1 := by
        intro x hx
        obtain ⟨v, hv, h3⟩ := Finset.mem_image.mp hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        refine ⟨(Fin.succ x.1, x.2), ?_, rfl⟩
        have h4 := hfix u hu
        rw [Finset.mem_image]
        refine ⟨u, hu, ?_⟩
        rw [← h4]
        simp only [g, h3, ss, Equiv.apply_symm_apply]
      intro x y hx hy
      obtain ⟨x', hx', h3⟩ := h2 x hx
      obtain ⟨y', hy', h4⟩ := h2 y hy
      exact Fin.succ_injective _ (by rw [← h3, ← h4, h1.2.2 x' y' hx' hy'])
  let z₀ := e.symm none
  have hz₀ : z₀ ∈ E := (hE _).mpr (Or.inl (by simp [z₀]))
  refine ⟨hcard, hEX, hEn, p, hTs, hY', ?_, Fin a, inferInstance, T, id, g, injective_id, hg, ?_, ?_, ?_⟩
  · intro τ hτ
    rcases hcl τ hτ with h1 | ⟨h1, h2⟩
    · refine ⟨{e₂.symm none}, (hY _).mpr ⟨by simp, by simp, by simp⟩, fun v hv => ?_⟩
      rw [Finset.mem_singleton]
      apply hg
      rw [hEv v (h1 v hv)]; simp [g, ss]
    · exact ⟨_, hXY τ h1 h2, fun v hv => Finset.mem_image_of_mem _ hv⟩
  · rw [Img_id]
  · have key : ∀ s ∈ T, s ∉ Img g Y → (∀ v ∈ s, v ∈ E) ∧ ∃ v ∈ s, v ≠ z₀ ∧ ∀ x, g x ≠ v := by
      intro s hs hsn
      rcases hcl s hs with h1 | ⟨h1, h2⟩
      · refine ⟨h1, ?_⟩
        by_contra hno
        push Not at hno
        refine hsn (mem_Img.mpr ⟨{e₂.symm none}, (hY _).mpr ⟨by simp, by simp, by simp⟩, fun y => ?_⟩)
        have h3 : ∀ y ∈ s, y = z₀ := by
          intro y hy
          by_contra hyz
          obtain ⟨x, hx⟩ := hno y hy hyz
          have h4 := hEv y (h1 y hy)
          rw [← hx, hpg] at h4
          exact hyz (hx ▸ h4)
        have h5 : z₀ ∈ s := by obtain ⟨y, hy⟩ := (hTs s hs).1; exact h3 y hy ▸ hy
        have h6 : g (e₂.symm none) = z₀ := by simp [g, ss, z₀]
        constructor
        · intro hy; exact ⟨_, Finset.mem_singleton_self _, by rw [h6, h3 y hy]⟩
        · rintro ⟨v, hv, rfl⟩; rw [Finset.mem_singleton.mp hv, h6]; exact h5
      · refine (hsn (mem_Img.mpr ⟨_, hXY s h1 h2, fun y => ?_⟩)).elim
        constructor
        · intro hy; exact ⟨p y, Finset.mem_image_of_mem _ hy, h2 y hy⟩
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          rw [h2 u hu]; exact hu
    refine matchRed (ι := Unit) hTs (simp_Img hY') ?_ (fun _ => ()) (fun _ => z₀) (fun _ _ _ => le_rfl) ?_ ?_
    · intro s hs
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
      exact (hT _).mpr (Or.inr (hYX w hw))
    · intro s hs hsn
      refine ⟨(hTs E hET).2 _ (fun v hv => ?_) (Finset.insert_nonempty _ _), rfl⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hz₀
      · exact (key s hs hsn).1 v hv
    · intro s hs hsn
      obtain ⟨_, v, hv, hvz, hvg⟩ := key s hs hsn
      have hm : v ∈ s.erase z₀ := Finset.mem_erase.mpr ⟨hvz, hv⟩
      refine ⟨⟨v, hm⟩, fun hh => ?_, rfl⟩
      obtain ⟨w, _, h1⟩ := mem_Img.mp hh
      obtain ⟨x, _, hx⟩ := (h1 v).mp hm
      exact hvg x hx
  · intro τ hτ
    rcases hcl τ hτ with h1 | ⟨h1, h2⟩
    · exact ⟨E, hET, fun v hv => ⟨h1 v hv, by rw [hEv v (h1 v hv)]; exact hz₀⟩⟩
    · exact ⟨τ, hτ, fun v hv => ⟨hv, by rw [h2 v hv]; exact hv⟩⟩

/-! ### Hypotheses of the sub-reduction -/

/-- H1 (cellular approximation for one layer): X' = K is X with (j + 1)-cells attached along rectilinear j-spheres.
    If the boundary of a simplex E with at most j + 1 vertices lies in X and extends continuously over E inside |X'|,
    then it extends continuously over E inside |X|. -/
def H1 : Prop :=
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

/-- H2 (relative simplicial approximation, Zeeman): if the boundary of a missing (k + 1)-simplex E bounds a disc in the finite
    complex X, there is a simplicial disc which does not subdivide the boundary, is collapsible, and closes up with E to a
    rectilinear (k + 1)-sphere. -/
def H2 : Prop :=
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

/-- H3 (cone extension): in a contractible complex the boundary of every simplex extends continuously over the simplex. -/
def H3 : Prop :=
  ∀ (N : ℕ) (X : Finset (Finset (Fin N))) (E : Finset (Fin N)), (∀ s ∈ X, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ X) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ} →
    (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) →
    ∃ G : C(↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1

open Classical

/-! ### Part 9: layers of a tower and the main theorem -/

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


private def Ext {V : Type} [Fintype V] (C : Finset (Finset V)) (E : Finset V) : Prop :=
  ∃ G : C(↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ C, ∀ u, 0 < x u → u ∈ σ}),
    ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1

private lemma ext_transport {V Z : Type} [Fintype V] [Fintype Z] (e : V ≃ Z) {C : Finset (Finset V)} {E : Finset V} {E' : Finset Z}
    (hE : ∀ v, e v ∈ E' ↔ v ∈ E) (h : Ext (Img e C) E') : Ext C E := by
  obtain ⟨G, hG⟩ := h
  let φ : C(↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : Z → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E'}) :=
    ⟨fun x => ⟨fun z => x.1 (e.symm z), ⟨fun z => x.2.1.1 _, by rw [e.symm.sum_comp]; exact x.2.1.2⟩,
      fun z hz => by have := (hE _).mpr (x.2.2 _ hz); simpa using this⟩, by
        refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
        exact (continuous_apply (e.symm z)).comp continuous_subtype_val⟩
  let ψ : C(↥{x : Z → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ Img e C, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ C, ∀ u, 0 < x u → u ∈ σ}) :=
    ⟨fun x => ⟨fun v => x.1 (e v), ⟨fun z => x.2.1.1 _, by rw [e.sum_comp]; exact x.2.1.2⟩, by
        obtain ⟨σ, hσ, h⟩ := x.2.2
        obtain ⟨w, hw, h'⟩ := mem_Img.mp hσ
        refine ⟨w, hw, fun v hv => ?_⟩
        obtain ⟨v', hv', h2⟩ := (h' _).mp (h _ hv)
        exact e.injective h2 ▸ hv'⟩, by
        refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
        exact (continuous_apply (e v)).comp continuous_subtype_val⟩
  refine ⟨ψ.comp (G.comp φ), ?_⟩
  rintro x ⟨u, hu, h0⟩
  have h1 := hG (φ x) ⟨e u, (hE u).mpr hu, by change x.1 (e.symm (e u)) = 0; simpa using h0⟩
  funext v
  change (G (φ x)).1 (e v) = x.1 v
  rw [h1]
  change x.1 (e.symm (e v)) = x.1 v
  simp

private lemma lay_face {a r' m b : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) {S : Fin r' → Finset (Finset (Fin m))}
    {f : Fin r' → Fin m → Fin a} (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) (e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b)
    {t : Finset (Fin a)} (ht : t.Nonempty) : t.image (fun v => e' (inl v)) ∈ Img e' (Att X S f) ↔ t ∈ X := by
  have h3 : t.image (fun v => e' (inl v)) = (t.image inl).image e' := by rw [Finset.image_image]; rfl
  rw [h3, image_mem_iff e'.injective]
  have h4 := inl_mem_Att (S := S) (f := f) hX hf ht
  convert h4

/-- One layer down: H1 in the numbering of a tower. -/
private lemma ext_down (h1 : H1) {j a b : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) {Y : Finset (Finset (Fin b))} {r' m : ℕ}
    {S : Fin r' → Finset (Finset (Fin m))} {f : Fin r' → Fin m → Fin a} {e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b}
    (hl : LayD j a b X Y r' m S f e') {E : Finset (Fin a)} (hc : E.card ≤ j + 1) (hE : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X)
    (h : Ext Y (E.image fun v => e' (inl v))) : Ext X E := by
  obtain ⟨_, _, _, h5⟩ := (lay_iff hX).mp hl
  rw [h5] at h
  have h6 : Ext (Att X S f) (E.image inl) := by
    refine ext_transport e' (fun v => ?_) h
    simp only [Finset.mem_image]
    exact exists_congr fun u => and_congr_right fun _ => e'.injective.eq_iff
  obtain ⟨l1, l2, _⟩ := hl
  refine h1 j a r' m X S f E hX l1 l2 hc hE ?_
  have hK : (univ.filter fun s : Finset (Fin a ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))) = Att X S f :=
    Finset.ext fun s => ks_iff hX S f s
  rw [← hK] at h6
  unfold Ext at h6
  convert h6

private abbrev TT := Σ a : ℕ, Finset (Finset (Fin a))
private def Lay (j : ℕ) (s t : TT) : Prop := ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin s.1)
    (e' : (Fin s.1 ⊕ Fin r' × Option (Fin m)) ≃ Fin t.1), LayD j s.1 t.1 s.2 t.2 r' m S f e'

/-- Attach the same cells to the second complex and number the vertices. -/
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

theorem main : H1 → H2 → H3 → OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 h3 N F hF hcon Tw k D r hk hD hT
  obtain ⟨M, X, ⟨e, he⟩, hst, hP⟩ := hT
  have he' : ∀ s, s ∈ X k ↔ W (r + 1) k (s.image e) := by
    intro s; rw [he s, Finset.mem_filter]; unfold W; simp only [Finset.mem_univ, true_and]
  have hXs : ∀ j, k ≤ j → j ≤ D → Simp (X j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact simp_of_iff e he'
    | succ j hj ih =>
      intro hjD
      obtain ⟨r', m, S, f, e', hl⟩ := hst j hj (by omega)
      have hl' : LayD j _ _ (X j) (X (j + 1)) r' m S f e' := hl
      rw [((lay_iff (ih (by omega))).mp hl').2.2.2]
      exact simp_Img simp_Att
  -- every (k + 1)-simplex boundary extends in every stage j with k + 1 <= j
  have hconD : ContractibleSpace ↥(simpReal (X D)) :=
    contractible_of_simpleEquiv hF (hXs D (by omega) le_rfl) hcon hP
  have hext : ∀ i j, j + i = D → k + 1 ≤ j → ∀ E : Finset (Fin (M j)), E.card = k + 2 →
      (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X j) → Ext (X j) E := by
    intro i
    induction i with
    | zero =>
      intro j hj hkj E hEc hEX
      obtain rfl : j = D := by omega
      exact h3 _ (X j) E (hXs j (by omega) le_rfl) hconD hEX
    | succ i ih =>
      intro j hj hkj E hEc hEX
      obtain ⟨r', m, S, f, e', hl⟩ := hst j (by omega) (by omega)
      have hl' : LayD j _ _ (X j) (X (j + 1)) r' m S f e' := hl
      have hXj := hXs j (by omega) (by omega)
      obtain ⟨_, g2, _, g4⟩ := (lay_iff hXj).mp hl'
      have hinj' : Injective fun v => e' (inl v) := e'.injective.comp inl_injective
      refine ext_down h1 hXj hl' (by omega) hEX (ih (j + 1) (by omega) (by omega) _ ?_ ?_)
      · rw [Finset.card_image_of_injective _ hinj', hEc]
      · intro t ht hne hn
        obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.mp ht
        have hne' := Finset.image_nonempty.mp hne
        rw [g4]
        exact (lay_face hXj g2 e' hne').mpr (hEX t' ht' hne' fun h => hn (h ▸ rfl))
  -- the bottom stage
  let E : Finset (Fin (M k)) := univ.filter fun v => e v = none ∨ ∃ c, e v = some (0, c)
  have hE : ∀ v, v ∈ E ↔ e v = none ∨ ∃ c, e v = some (0, c) := by intro v; simp [E]
  let T : Finset (Finset (Fin (M k))) := univ.filter fun s => s = E ∨ s ∈ X k
  have hT : ∀ s, s ∈ T ↔ s = E ∨ s ∈ X k := by intro s; simp [T]
  let b := Fintype.card (Option (Fin r × Fin (k + 1)))
  let e₂ : Fin b ≃ Option (Fin r × Fin (k + 1)) := (Fintype.equivFin _).symm
  let Y : Finset (Finset (Fin b)) := univ.filter fun s => W r k (s.image e₂)
  have hY : ∀ s, s ∈ Y ↔ W r k (s.image e₂) := by intro s; simp [Y]
  obtain ⟨hEc, hEX, hEn, p, hG⟩ := bottom e he' hE hT e₂ hY
  -- the stage k + 1
  obtain ⟨r', m, S, f, e', hl⟩ := hst k le_rfl (by omega)
  have hl' : LayD k _ _ (X k) (X (k + 1)) r' m S f e' := hl
  have hXk := hXs k le_rfl (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := (lay_iff hXk).mp hl'
  have g2T : ∀ i, ∀ σ ∈ S i, ∃ w ∈ T, ∀ u ∈ σ, f i u ∈ w := fun i σ hσ => by
    obtain ⟨w, hw, h⟩ := g2 i σ hσ; exact ⟨w, (hT w).mpr (Or.inr hw), h⟩
  have hG1 := (hG.att g2T).left e'
  obtain ⟨t₁, ht₁, p₁, hG1⟩ := lay_mk hG.2.1 g1 (legal_comp hG.2.2.1 g2T) g3 hG1
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  let E₁ : Finset (Fin (M (k + 1))) := E.image fun v => e' (inl v)
  have hinj' : Injective fun v => e' (inl v) := e'.injective.comp inl_injective
  have hE₁ : ∀ y, y ∈ E₁ ↔ ∃ v, e' (inl v) = y ∧ (e v = none ∨ ∃ c, e v = some (0, c)) := by
    intro y
    rw [Finset.mem_image]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, h, (hE v).mp hv⟩, fun ⟨v, h, hv⟩ => ⟨v, (hE v).mpr hv, h⟩⟩
  have hinl : ∀ t : Finset (Fin (M k)), t.Nonempty → (t.image (fun v => e' (inl v)) ∈ X (k + 1) ↔ t ∈ X k) := by
    intro t ht
    have h3 : t.image (fun v => e' (inl v)) = (t.image inl).image e' := by rw [Finset.image_image]; rfl
    rw [g4, h3, image_mem_iff e'.injective]
    have h4 := inl_mem_Att (S := S) (f := f) hXk g2 ht
    convert h4
  have hE₁c : E₁.card = k + 2 := by rw [Finset.card_image_of_injective _ hinj', hEc]
  have hE₁n : E₁ ∉ X (k + 1) := fun h => hEn ((hinl E hEne).mp h)
  have hE₁X : ∀ t ⊆ E₁, t.Nonempty → t ≠ E₁ → t ∈ X (k + 1) := by
    intro t ht hne hn
    obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.mp ht
    have hne' := Finset.image_nonempty.mp hne
    exact (hinl t' hne').mpr (hEX t' ht' hne' fun h => hn (h ▸ rfl))
  have hT₁ : ∀ s, s ∈ Img e' (Att T S f) ↔ s = E₁ ∨ s ∈ X (k + 1) := by
    intro s
    constructor
    · intro hs
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
      obtain ⟨hne, hb | hc⟩ := mem_Att.mp hw
      · obtain ⟨w', hw', h3⟩ := base_eq hG.1 hne hb
        have h5 : w.image e' = w'.image fun v => e' (inl v) := by
          ext y; simp only [h3, Finset.mem_image, exists_exists_and_eq_and]
        rw [h5]
        rcases (hT w').mp hw' with rfl | hw'
        · exact Or.inl rfl
        · exact Or.inr ((hinl w' (hXk w' hw').1).mpr hw')
      · right; rw [g4]; exact image_mem_Img (mem_Att.mpr ⟨hne, Or.inr hc⟩)
    · rintro (rfl | hs)
      · refine mem_Img.mpr ⟨E.image inl, mem_Att.mpr ⟨hEne.image _, Or.inl ⟨E, (hT E).mpr (Or.inl rfl), fun y hy => ?_⟩⟩, fun y => ?_⟩
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, hv, rfl⟩
        · simp only [E₁, Finset.mem_image, exists_exists_and_eq_and]
      · rw [g4] at hs
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
        obtain ⟨hne, h⟩ := mem_Att.mp hw
        exact image_mem_Img (mem_Att.mpr ⟨hne, h.imp (fun ⟨w', hw', h⟩ => ⟨w', (hT w').mpr (Or.inr hw'), h⟩) id⟩)
  -- the disc and the stage k + 2
  have hXk1 := hXs (k + 1) (by omega) (by omega)
  obtain ⟨m₀, S₀, f₀, E₀, v, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ :=
    h2 k (M (k + 1)) (X (k + 1)) E₁ hk hXk1 hE₁c hE₁n hE₁X (hext (D - (k + 1)) (k + 1) (by omega) le_rfl E₁ hE₁c hE₁X)
  have hDr : Red (S₀.erase E₀) {{v}} := by
    refine d9 (fun C => Red C {{v}}) Relation.ReflTransGen.refl ?_
    intro C σ τ q1 q2 q3 q4 q5 q6 q7
    refine Relation.ReflTransGen.head (EC_mk q1 σ τ q2 q3 q4 q5 q6 fun s => ?_) q7
    rw [Finset.mem_erase, Finset.mem_erase]
  obtain ⟨r₂, m₂, S₂, f₂, e₃, hm⟩ := hst (k + 1) (by omega) (by omega)
  have hm' : LayD (k + 1) _ _ (X (k + 1)) (X (k + 1 + 1)) r₂ m₂ S₂ f₂ e₃ := hm
  obtain ⟨n1, n2, n3, n4⟩ := (lay_iff hXk1).mp hm'
  have hE₀c : 2 ≤ E₀.card := by
    have h3 : E₁.card ≤ E₀.card := by rw [← d6]; exact Finset.card_image_le
    omega
  obtain ⟨r₃, m₃, S₃, f₃, q1, q2, q3, g, hg, hred⟩ := trade (E := E₁) (D := S₀.erase E₀) hXk1 hT₁ n1 n2 n3 d1 d2 hE₀c d3 d4 d5
    (fun y => by rw [← d6, Finset.mem_image]) hE₁n hE₁X
    (fun θ hθ hn => ⟨_, d7 θ hθ hn, fun u hu => Finset.mem_image_of_mem _ hu⟩) d8
    (fun σ => by rw [Finset.mem_erase, and_comm]) hDr
  have hG2 := ((hG1.att q2).restrict simp_Att hg hred).left e₃
  rw [← n4] at hG2
  obtain ⟨t₂, ht₂, p₂, hG2⟩ := lay_mk hG1.2.1 q1 (legal_comp hG1.2.2.1 q2) q3 hG2
  -- the upper stages
  obtain ⟨u, hu0, hu⟩ := chain (n₀ := k + 2) (D := D) (fun j t => ∃ p, Good (X j) t.2 p) t₂ ⟨p₂, hG2⟩ (by
    rintro j ⟨b', Y'⟩ hj hjD ⟨p', hG'⟩
    obtain ⟨r₄, m₄, S₄, f₄, e₄, hq⟩ := hst j (by omega) hjD
    have hq' : LayD j _ _ (X j) (X (j + 1)) r₄ m₄ S₄ f₄ e₄ := hq
    obtain ⟨o1, o2, o3, o4⟩ := (lay_iff hG'.1).mp hq'
    have hG3 := (hG'.att o2).left e₄
    rw [← o4] at hG3
    exact lay_mk hG'.2.1 o1 (legal_comp hG'.2.2.1 o2) o3 hG3)
  let U : ℕ → TT := fun j => if j = k then ⟨b, Y⟩ else if j = k + 1 then t₁ else u j
  have hU0 : U k = ⟨b, Y⟩ := by simp [U]
  have hU1 : U (k + 1) = t₁ := by simp [U]
  have hU2 : ∀ j, k + 2 ≤ j → U j = u j := by
    intro j hj
    have h3 : j ≠ k := by omega
    have h4 : j ≠ k + 1 := by omega
    simp [U, h3, h4]
  have hUl : ∀ j, k ≤ j → j < D → Lay j (U j) (U (j + 1)) := by
    intro j hj hjD
    rcases Nat.lt_or_ge j (k + 2) with h3 | h3
    · rcases Nat.lt_or_ge j (k + 1) with h4 | h4
      · obtain rfl : j = k := by omega
        rw [hU0, hU1]; exact ht₁
      · obtain rfl : j = k + 1 := by omega
        rw [hU1, hU2 (k + 1 + 1) (by omega), hu0]; exact ht₂
    · rw [hU2 j h3, hU2 (j + 1) (by omega)]; exact (hu j h3).2 hjD
  refine ⟨fun j => (U j).1, fun j => (U j).2, ?_, ?_, ?_⟩
  · have h3 : ∃ e₅ : Fin (U k).1 ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ (U k).2 ↔ W r k (s.image e₅) := by
      rw [hU0]; exact ⟨e₂, hY⟩
    obtain ⟨e₅, h3⟩ := h3
    refine ⟨e₅, fun s => ?_⟩
    rw [h3 s, Finset.mem_filter]; unfold W; simp only [Finset.mem_univ, true_and]
  · intro j hj hjD
    exact hUl j hj hjD
  · intro P hiso hcol hPD
    refine hP P hiso hcol ?_
    have h3 : P (U D).2 := hPD
    rw [hU2 D hD] at h3
    obtain ⟨p₅, hG5⟩ := (hu D hD).1 le_rfl
    exact (hG5.iff (P := P) hiso hcol).mp h3

end OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1
