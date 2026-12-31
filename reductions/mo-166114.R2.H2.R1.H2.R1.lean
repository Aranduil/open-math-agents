import OMAReductions.R_mo_166114_R2_H2_R1

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/166114
-- Equality in the spherical diameter bound forces the regular 4-simplex.
namespace OMA.R_mo_166114_R2_H2_R1_H2_R1

open Set TopologicalSpace Metric OMA.S_mo_166114
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000 in
private lemma simplex (K : Hyperspace) (fin : (K.1 : Set E).Finite)
    (full : ∀ v : E, v ≠ 0 → ∃ x ∈ (K.1 : Set E), ⟪x,v⟫ < 0)
    (bd : diameter K ^ 2 ≤ 5 / 2) :
    ∃ z : Fin 5 → E, range z = (K.1 : Set E) ∧
      ∀ i j, ⟪z i,z j⟫ = if i = j then 1 else -(1/4:ℝ) := by
  classical
  have h0 : (0 : E) ∈ convexHull ℝ (K.1 : Set E) := by
    by_contra hn
    obtain ⟨f,c,hc,hf⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) (fin.isClosed_convexHull ℝ) hn
    rw [map_zero] at hc
    obtain ⟨u,hu⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    have rep (x : E) : ⟪x,u⟫ = f x := by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,hu]
    have hp (x : E) (hx : x ∈ (K.1 : Set E)) : 0 < ⟪x,u⟫ := by
      rw [rep]
      exact hc.trans (hf x (subset_convexHull ℝ _ hx))
    have nz : u ≠ 0 := by
      obtain ⟨x,hx⟩ := K.1.nonempty
      intro he
      simpa [he] using hp x hx
    obtain ⟨x,hx,h⟩ := full u nz
    exact lt_asymm h (hp x hx)
  have unit (x : E) (hx : x ∈ (K.1 : Set E)) : ‖x‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (K.2.1 hx)
  have pair (x : E) (hx : x ∈ (K.1 : Set E)) (y : E) (hy : y ∈ (K.1 : Set E)) :
      -1 ≤ 4 * ⟪x,y⟫ := by
    have hd : dist x y ≤ diameter K := dist_le_diam_of_mem K.1.isCompact.isBounded hx hy
    have hs := (pow_le_pow_left₀ dist_nonneg hd 2).trans bd
    rw [dist_eq_norm,norm_sub_sq_real,unit x hx,unit y hy] at hs
    linarith
  obtain ⟨ι,fi,z,w,sub,ind,pos,one,eq⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have : Nonempty ι := by
    by_contra! h'
    simp at one
  have mem (i : ι) := sub (mem_range_self i)
  have bal (u : E) : ∑ i, w i * ⟪z i,u⟫ = 0 := by
    simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using
      congrArg (fun x : E ↦ ⟪x,u⟫) eq
  have low (i j : ι) : (if i = j then 5 * w i else 0) ≤ w j + 4*(w j*⟪z j,z i⟫) := by
    split
    · subst j
      rw [real_inner_self_eq_norm_sq,unit _ (mem i)]
      linarith
    · linarith [mul_le_mul_of_nonneg_left (pair _ (mem j) _ (mem i)) (pos j).le]
  have small (i : ι) : 5*w i ≤ 1 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ low i j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, bal, one] at h
    simpa using h
  have card : Fintype.card ι = 5 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ small i)
    rw [← Finset.mul_sum,one] at h
    have lo : (5:ℝ) ≤ Fintype.card ι := by simpa using h
    have hi := (vectorSpan ℝ (range z)).finrank_le
    rw [finrank_euclideanSpace_fin] at hi
    have ll : 5 ≤ Fintype.card ι := by exact_mod_cast lo
    rw [← ind.finrank_vectorSpan_add_one] at ll ⊢
    omega
  have wt (i : ι) : 5*w i = 1 := by
    apply (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun j _ ↦ small j)).mp _ i (Finset.mem_univ _)
    rw [← Finset.mul_sum,one]
    simp [card]
  have gram (i j : ι) : ⟪z i,z j⟫ = if i = j then 1 else -(1/4:ℝ) := by
    have he := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun k _ ↦ low j k)).mp
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, bal, one]; simp [wt]) i (Finset.mem_univ _)
    have wi : w i = 1/5 := by linarith [wt i]
    rw [wi] at he
    split
    · subst j
      simp [unit _ (mem i)]
    · rename_i h
      rw [if_neg (Ne.symm h)] at he
      linarith
  let b : AffineBasis ι ℝ E := ⟨z,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [finrank_euclideanSpace_fin]; exact card)⟩
  have allmem : (K.1 : Set E) ⊆ range z := by
    intro x hx
    let a := fun i ↦ b.coord i x
    have total : ∑ i, a i = 1 := b.sum_coord_apply_eq_one x
    have rep : ∑ i, a i • z i = x := b.linear_combination_coord_eq_self x
    have inner_rep (u : E) : ∑ i, a i * ⟪z i,u⟫ = ⟪x,u⟫ := by
      simpa only [sum_inner, real_inner_smul_left] using congrArg (fun y : E ↦ ⟪y,u⟫) rep
    have nn (i : ι) : 0 ≤ a i := by
      have hh : 0 ≤ 5*a i := calc
        0 ≤ 1 + 4 * ⟪x,z i⟫ := by linarith [pair x hx _ (mem i)]
        _ = ∑ j, (a j + 4*(a j * ⟪z j,z i⟫)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,total,inner_rep]
        _ = ∑ j, if j=i then 5*a i else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [gram]
          split
          · subst j
            ring
          · ring
        _ = 5*a i := by simp
      linarith
    obtain ⟨i,hi,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)
    have zero : ∑ j, a j * ‖z j - x‖ ^ 2 = 0 := by
      calc
        _ = ∑ j, (2*a j - 2*(a j * ⟪z j,x⟫)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_sub_sq_real,unit _ (mem j),unit _ hx]
          ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,total,inner_rep,
            real_inner_self_eq_norm_sq,unit _ hx]
          ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (nn j) (sq_nonneg ‖z j - x‖))).mp zero i hi
    exact ⟨i,sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left ha)))⟩
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨z ∘ e, (e.surjective.range_comp z).trans (sub.antisymm allmem), ?_⟩
  intro i j
  simp [gram]

private lemma matching {z y : Fin 5 → E} (h : ∀ i j, ⟪z i,z j⟫ = ⟪y i,y j⟫)
    (s : Finset (Fin 5)) : ∃ g : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, g (z i) = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨g,hg⟩ := ih
    let W := (Submodule.span ℝ ({g (z a) - y a} : Set E)).orthogonal
    refine ⟨g.trans W.reflection, ?_⟩
    intro i hi
    rw [LinearIsometryEquiv.trans_apply]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · apply Submodule.reflection_sub
      rw [g.norm_map]
      have he := h i i
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
      nlinarith [norm_nonneg (z i),norm_nonneg (y i)]
    · rw [hg i hi]
      apply Submodule.reflection_mem_subspace_eq_self
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      have hh := g.inner_map_map (z a) (z i)
      rw [hg i hi] at hh
      rw [inner_sub_left,hh,h,sub_self]

-- Diameter bound for local minima with at most five points.
def H1 : Prop :=
  ∀ K : Hyperspace, (K.1 : Set E).Finite → (K.1 : Set E).ncard ≤ 5 →
    (∀ v : E, v ≠ 0 → ∃ x ∈ (K.1 : Set E), ⟪x,v⟫ < 0) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ y : ↥(K.1 : Set E) → E,
      (∀ x, y x ∈ sphere (0 : E) 1 ∧ dist x.val (y x) ≤ δ) →
        diameter K ≤ diam (range y)) →
    diameter K ^ 2 ≤ 5 / 2

-- Exclude larger local minima meeting every open hemisphere.
def H2 : Prop :=
  ∀ K : Hyperspace, (K.1 : Set E).Finite → 5 < (K.1 : Set E).ncard →
    (∀ v : E, v ≠ 0 → ∃ x ∈ (K.1 : Set E), ⟪x,v⟫ < 0) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ y : ↥(K.1 : Set E) → E,
      (∀ x, y x ∈ sphere (0 : E) 1 ∧ dist x.val (y x) ≤ δ) →
        diameter K ≤ diam (range y)) →
    False

theorem main : H1 → H2 → OMA.R_mo_166114_R2_H2_R1.H2 := by
  intro small large K L fk fl _ pk pl test
  have bound (J : Hyperspace) (hj : J ∈ ({K,L} : Set Hyperspace))
      (fj : (J.1 : Set E).Finite) (pj : ∀ v : E, v ≠ 0 → ∃ x ∈ (J.1 : Set E), ⟪x,v⟫ < 0) :
      diameter J ^ 2 ≤ 5 / 2 := by
    rcases le_or_gt (J.1 : Set E).ncard 5 with h | h
    · exact small J fj h pj (test J hj)
    · exact (large J fj h pj (test J hj)).elim
  obtain ⟨z,hz,gz⟩ := simplex K fk pk (bound K (by simp) fk pk)
  obtain ⟨y,hy,gy⟩ := simplex L fl pl (bound L (by simp) fl pl)
  obtain ⟨g,hg⟩ := matching (fun i j ↦ (gz i j).trans (gy i j).symm) Finset.univ
  refine ⟨g, ?_⟩
  have he : g ∘ z = y := funext (fun i ↦ hg i (Finset.mem_univ _))
  rw [← hz, ← hy, ← Set.range_comp,he]

end OMA.R_mo_166114_R2_H2_R1_H2_R1
