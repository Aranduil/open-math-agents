import OMAStatements.S_mo_216280_c2

namespace OMA.S_mo_216280_c2

open Matrix

namespace Example4

noncomputable section

abbrev V4 := Fin 4 → ℝ
abbrev Z4 := Fin 4 → ℤ

def axis {R : Type} [Zero R] [One R] (i : Fin 4) : Fin 4 → R := Pi.single i 1

lemma axis_expansion {R : Type} [CommRing R] (x : Fin 4 → R) :
    (∑ i, x i • (axis i : Fin 4 → R)) = x := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, axis, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Fintype.sum_ite_eq]

lemma axes_sum (R : Type) [CommRing R] :
    (∑ i, (axis i : Fin 4 → R)) = 1 := by
  simpa only [Pi.one_apply, one_smul] using axis_expansion (1 : Fin 4 → R)

lemma axes_span {R : Type} [CommRing R] (N : Submodule R (Fin 4 → R))
    (h : ∀ i, (axis i : Fin 4 → R) ∈ N) : ⊤ ≤ N := by
  intro x _
  rw [← axis_expansion x]
  exact N.sum_mem fun i _ => N.smul_mem _ (h i)

lemma axis_self (i : Fin 4) : (axis i : V4) i = 1 := by
  rw [axis, Pi.single_apply, if_pos rfl]

lemma axis_other {i j : Fin 4} (h : j ≠ i) : (axis i : V4) j = 0 := by
  rw [axis, Pi.single_apply, if_neg h]

lemma axis_sum (i : Fin 4) : (∑ j, (axis i : V4) j) = 1 :=
  Fintype.sum_pi_single' i (1 : ℝ)

lemma axis_ne_zero (i : Fin 4) : (axis i : V4) ≠ 0 := by
  intro h
  have h' := axis_self i
  rw [h, Pi.zero_apply] at h'
  norm_num at h'

lemma sum_four (a : ℝ) : (∑ _ : Fin 4, a) = 4 * a := by
  norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

-- The poles are the two constant vectors with entries 1 and -1.
def side (i : Fin 4) : V4 := 1 - axis i
def zside (i : Fin 4) : Z4 := 1 - axis i
def generators : Set V4 := insert 1 (insert (-1) (Set.range side))
def poly : Set V4 := convexHull ℝ generators

lemma side_self (i : Fin 4) : side i i = 0 := by
  rw [side, Pi.sub_apply, Pi.one_apply, axis_self, sub_self]

lemma side_other {i j : Fin 4} (h : j ≠ i) : side i j = 1 := by
  rw [side, Pi.sub_apply, Pi.one_apply, axis_other h, sub_zero]

lemma side_sum (i : Fin 4) : (∑ j, side i j) = 3 := by
  simp only [side, Pi.sub_apply, Pi.one_apply, Finset.sum_sub_distrib, sum_four, axis_sum]
  norm_num

lemma real_one : toReal (1 : Z4) = 1 := by
  funext i
  simp only [toReal, Pi.one_apply, Int.cast_one]

lemma real_neg_one : toReal (-1 : Z4) = -1 := by
  funext i
  simp only [toReal, Pi.neg_apply, Pi.one_apply, Int.cast_neg, Int.cast_one]

lemma real_side (i : Fin 4) : toReal (zside i) = side i := by
  funext j
  by_cases h : j = i
  · subst j
    rw [side_self]
    simp only [toReal, zside, Pi.sub_apply, Pi.one_apply, axis, Pi.single_apply, if_true,
      ↓reduceIte, sub_self, Int.cast_zero]
  · rw [side_other h]
    simp only [toReal, zside, Pi.sub_apply, Pi.one_apply, axis, Pi.single_apply, if_neg h,
      sub_zero, Int.cast_one]

lemma lattice : ∃ V : Finset Z4, poly = convexHull ℝ (toReal '' (V : Set Z4)) := by
  have hf : (insert (1 : Z4) (insert (-1) (Set.range zside))).Finite :=
    ((Set.finite_range zside).insert (-1)).insert 1
  refine ⟨hf.toFinset, ?_⟩
  simp only [poly, generators, hf.coe_toFinset, Set.image_insert_eq, ← Set.range_comp',
    real_one, real_neg_one, real_side]

lemma generators_finite : generators.Finite :=
  ((Set.finite_range side).insert (-1)).insert 1

lemma pole_mem : (1 : V4) ∈ poly :=
  subset_convexHull ℝ generators (Or.inl rfl)

lemma neg_pole_mem : (-1 : V4) ∈ poly :=
  subset_convexHull ℝ generators (Or.inr (Or.inl rfl))

lemma side_mem (i : Fin 4) : side i ∈ poly :=
  subset_convexHull ℝ generators (Or.inr (Or.inr ⟨i, rfl⟩))

lemma full_span : vectorSpan ℝ poly = ⊤ := by
  apply le_antisymm le_top
  apply axes_span
  intro i
  have h : (1 : V4) - side i ∈ vectorSpan ℝ poly :=
    vsub_mem_vectorSpan ℝ pole_mem (side_mem i)
  rwa [side, sub_sub_cancel] at h

lemma full_dim : dim poly = 4 := by
  rw [dim, full_span, finrank_top, Module.finrank_fin_fun]

lemma sum_axis_values (l : StrongDual ℝ V4) :
    (∑ i, l (axis i)) = l 1 := by
  rw [← map_sum, axes_sum]

lemma positive_value (l : StrongDual ℝ V4) (hne : l ≠ 0) :
    ∃ x ∈ poly, 0 < l x := by
  by_contra! h
  have hn := h _ neg_pole_mem
  rw [map_neg] at hn
  have h1 : l 1 = 0 := by linarith [h _ pole_mem]
  have he : ∀ i : Fin 4, 0 ≤ l (axis i) := by
    intro i
    have hi := h _ (side_mem i)
    rw [side, map_sub] at hi
    linarith
  have hz : ∀ i : Fin 4, l (axis i) = 0 := by
    have hs := (sum_axis_values l).trans h1
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun j => l (axis j)) (fun j _ => he j)).mp hs
    exact fun i => hz' i (Finset.mem_univ i)
  apply hne
  apply ContinuousLinearMap.ext
  intro x
  change l x = 0
  rw [← axis_expansion x, map_sum]
  simp only [map_smul, hz, smul_zero, Finset.sum_const_zero]

lemma origin_interior : (0 : V4) ∈ interior poly := by
  have hc : Convex ℝ poly := convex_convexHull ℝ generators
  have hi : (interior poly).Nonempty := by
    rw [hc.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V4 V4
        (show poly.Nonempty from ⟨1, pole_mem⟩)]
    exact full_span
  by_contra h
  obtain ⟨l, hl, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hc h hi
  obtain ⟨x, hx, hp⟩ := positive_value l hl
  have hle := hmax x hx
  rw [map_zero] at hle
  exact hp.not_ge hle

-- Count the extreme points of a face using its affine dimension.
lemma hull_dim_bound (T : Set V4) (hf : T.Finite) (hn : T.Nonempty) :
    dim (convexHull ℝ T) + 1 ≤ T.ncard := by
  letI : Fintype T := hf.fintype
  letI : Nonempty T := hn.to_subtype
  have h := finrank_vectorSpan_range_add_one_le ℝ ((↑) : T → V4)
  rw [Subtype.range_coe, Set.fintypeCard_eq_ncard] at h
  rw [dim, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  exact h

lemma extreme_subset {F : Set V4} (he : IsExposed ℝ poly F) :
    F.extremePoints ℝ ⊆ generators := by
  intro x hx
  apply extremePoints_convexHull_subset (𝕜 := ℝ) (A := generators)
  exact he.isExtreme.extremePoints_subset_extremePoints hx

lemma facet_card {F : Set V4} (he : IsExposed ℝ poly F) (hn : F.Nonempty)
    (hd : dim F + 1 = 4) : 4 ≤ (F.extremePoints ℝ).ncard := by
  have hc : IsCompact F := he.isCompact (generators_finite.isCompact_convexHull ℝ)
  have hv : Convex ℝ F := he.convex (convex_convexHull ℝ generators)
  have hf := generators_finite.subset (extreme_subset he)
  have hh := closure_convexHull_extremePoints hc hv
  rw [(hf.isClosed_convexHull ℝ).closure_eq] at hh
  have h := hull_dim_bound _ hf (hc.extremePoints_nonempty hn)
  rwa [hh, hd] at h

lemma facet_support {F : Set V4} (he : IsExposed ℝ poly F) (hn : F.Nonempty)
    (hd : dim F + 1 = 4) :
    ∃ (l : StrongDual ℝ V4) (a : ℝ), 0 < a ∧ l 1 ≤ a ∧ ∀ x ∈ F, l x = a := by
  obtain ⟨l, hl⟩ := he hn
  have hne : l ≠ 0 := by
    intro h
    have heq : F = poly := by
      apply Set.Subset.antisymm he.subset
      rw [hl, h]
      exact fun x hx => ⟨hx, fun _ _ => le_rfl⟩
    rw [heq, full_dim] at hd
    omega
  obtain ⟨x, hx, hpos⟩ := positive_value l hne
  obtain ⟨p, hp⟩ := hn
  rw [hl] at hp ⊢
  exact ⟨l, l p, hpos.trans_le (hp.2 x hx), hp.2 1 pole_mem,
    fun y hy => le_antisymm (hp.2 y hy.1) (hy.2 p hp.1)⟩

lemma missing_side {F : Set V4} {l : StrongDual ℝ V4} {a : ℝ}
    (ha : 0 < a) (hb : l 1 ≤ a) (h : ∀ x ∈ F, l x = a) :
    ∃ i, side i ∉ F := by
  by_contra! hall
  have he : ∀ i : Fin 4, l (axis i) = l 1 - a := by
    intro i
    have hi := h _ (hall i)
    rw [side, map_sub] at hi
    linarith
  have hs := sum_axis_values l
  simp only [he, sum_four] at hs
  linarith

lemma choose_pole {F : Set V4} {l : StrongDual ℝ V4} {a : ℝ}
    (ha : 0 < a) (h : ∀ x ∈ F, l x = a) :
    ∃ u : Z4, (u = 1 ∨ u = -1) ∧
      ((1 : V4) ∈ F → toReal u = 1) ∧ ((-1 : V4) ∈ F → toReal u = -1) := by
  by_cases hp : (1 : V4) ∈ F
  · refine ⟨1, Or.inl rfl, fun _ => real_one, ?_⟩
    intro hn
    have hh := h _ hn
    rw [map_neg, h _ hp] at hh
    exfalso
    linarith
  · exact ⟨-1, Or.inr rfl, fun hm => (hp hm).elim, fun _ => real_neg_one⟩

def frame (i : Fin 4) (u : Z4) (j : Fin 4) : Z4 := if j = i then u else zside j

lemma frame_spans (i : Fin 4) {u : Z4} (hu : u = 1 ∨ u = -1) :
    ⊤ ≤ Submodule.span ℤ (Set.range (frame i u)) := by
  let N := Submodule.span ℤ (Set.range (frame i u))
  have hv (j : Fin 4) : frame i u j ∈ N := Submodule.subset_span ⟨j, rfl⟩
  have h1 : (1 : Z4) ∈ N := by
    have hm := hv i
    rw [frame, if_pos rfl] at hm
    rcases hu with h | h
    · rwa [h] at hm
    · rw [h] at hm
      simpa only [neg_neg] using N.neg_mem hm
  have ha (j : Fin 4) (hj : j ≠ i) : (axis j : Z4) ∈ N := by
    have hm := N.sub_mem h1 (hv j)
    rwa [frame, if_neg hj, zside, sub_sub_cancel] at hm
  apply axes_span N
  intro j
  by_cases hj : j = i
  · subst j
    have he : (∑ k ∈ Finset.univ.erase i, (axis k : Z4)) ∈ N :=
      N.sum_mem fun k hk => ha k (Finset.ne_of_mem_erase hk)
    have hs := Finset.add_sum_erase Finset.univ (axis (R := ℤ)) (Finset.mem_univ i)
    rw [axes_sum] at hs
    have hm := N.sub_mem h1 he
    rwa [← hs, add_sub_cancel_right] at hm
  · exact ha j hj

lemma frame_covers {F : Set V4} (he : IsExposed ℝ poly F)
    {i : Fin 4} (hi : side i ∉ F) {u : Z4}
    (hp : (1 : V4) ∈ F → toReal u = 1) (hn : (-1 : V4) ∈ F → toReal u = -1) :
    F.extremePoints ℝ ⊆ Set.range (fun j => toReal (frame i u j)) := by
  intro x hx
  have hF : x ∈ F := extremePoints_subset hx
  have hg := extreme_subset he hx
  simp only [generators, Set.mem_insert_iff] at hg
  rcases hg with rfl | rfl | ⟨j, rfl⟩
  · exact ⟨i, by dsimp only; rw [frame, if_pos rfl, hp hF]⟩
  · exact ⟨i, by dsimp only; rw [frame, if_pos rfl, hn hF]⟩
  · have hj : j ≠ i := by
      intro h
      subst j
      exact hi hF
    exact ⟨j, by dsimp only; rw [frame, if_neg hj, real_side]⟩

lemma range_card (v : Fin 4 → V4) : (Set.range v).ncard ≤ 4 := by
  letI := (Set.finite_range v).fintype
  have h := Fintype.card_range_le v
  rwa [Set.fintypeCard_eq_ncard, Fintype.card_fin] at h

lemma smooth : IsSmoothFano poly := by
  refine ⟨lattice, origin_interior, ?_⟩
  intro F he hn hd
  obtain ⟨l, a, ha, hb, hl⟩ := facet_support he hn hd
  obtain ⟨i, hi⟩ := missing_side ha hb hl
  obtain ⟨u, hu, hp, hm⟩ := choose_pole ha hl
  have hc : Fintype.card (Fin 4) = Module.finrank ℤ Z4 := by
    rw [Module.finrank_fin_fun, Fintype.card_fin]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (frame i u) (frame_spans i hu) hc, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact Set.eq_of_subset_of_ncard_le (frame_covers he hi hp hm)
    ((range_card _).trans (facet_card he hn hd)) (Set.finite_range _)

-- Two supporting inequalities. Equality in x k ≤ 1 forces the sum to be at least 3.
def coordSum (s : Finset (Fin 4)) : V4 →ₗ[ℝ] ℝ :=
  ∑ i ∈ s, (LinearMap.proj i : V4 →ₗ[ℝ] ℝ)

lemma coordSum_apply (s : Finset (Fin 4)) (x : V4) :
    coordSum s x = ∑ i ∈ s, x i := by
  simp only [coordSum, LinearMap.sum_apply, LinearMap.proj_apply]

lemma poly_bound (l : V4 →ₗ[ℝ] ℝ) (h : ∀ y ∈ generators, l y ≤ 1)
    {x : V4} (hx : x ∈ poly) : l x ≤ 1 := by
  have hs : generators ⊆ {y | l y ≤ 1} := fun y hy => h y hy
  exact convexHull_min hs (convex_halfSpace_le l.isLinear 1) hx

lemma side_le (i k : Fin 4) : side i k ≤ 1 := by
  by_cases h : k = i
  · subst k
    rw [side_self]
    norm_num
  · exact (side_other h).le

lemma coord_le {x : V4} (hx : x ∈ poly) (k : Fin 4) : x k ≤ 1 := by
  refine poly_bound (LinearMap.proj k : V4 →ₗ[ℝ] ℝ) ?_ hx
  intro y hy
  change y k ≤ 1
  simp only [generators, Set.mem_insert_iff] at hy
  rcases hy with rfl | rfl | ⟨i, rfl⟩
  · exact le_rfl
  · change (-1 : ℝ) ≤ 1
    norm_num
  · exact side_le i k

lemma lower_wall {x : V4} (hx : x ∈ poly) (k : Fin 4) :
    7 * x k - 2 * (∑ j, x j) ≤ 1 := by
  let l : V4 →ₗ[ℝ] ℝ :=
    (7 : ℝ) • (LinearMap.proj k : V4 →ₗ[ℝ] ℝ) - (2 : ℝ) • coordSum Finset.univ
  have hl (y : V4) : l y = 7 * y k - 2 * (∑ j, y j) := by
    change 7 * y k - 2 * coordSum Finset.univ y = _
    rw [coordSum_apply]
  rw [← hl]
  refine poly_bound l ?_ hx
  intro y hy
  rw [hl]
  simp only [generators, Set.mem_insert_iff] at hy
  rcases hy with rfl | rfl | ⟨i, rfl⟩
  · norm_num [Pi.one_apply, sum_four]
  · norm_num [Pi.neg_apply, Pi.one_apply, sum_four]
  · rw [side_sum]
    linarith [side_le i k]

-- A cut fixes every coordinate in s at its maximum, before applying A.
def cut (A : V4 ≃ₗ[ℝ] V4) (s : Finset (Fin 4)) : Set V4 :=
  A '' {x ∈ poly | ∀ j ∈ s, x j = 1}

lemma cut_exposed (A : V4 ≃ₗ[ℝ] V4) (s : Finset (Fin 4)) :
    IsExposed ℝ (A '' poly) (cut A s) := by
  let l : StrongDual ℝ V4 :=
    LinearMap.toContinuousLinearMap ((coordSum s).comp A.symm.toLinearMap)
  have ev (x : V4) : l (A x) = ∑ j ∈ s, x j := by
    change coordSum s (A.symm (A x)) = _
    rw [A.symm_apply_apply, coordSum_apply]
  have ub (x : V4) (hx : x ∈ poly) : l (A x) ≤ l (A 1) := by
    rw [ev, ev]
    exact Finset.sum_le_sum fun j _ => coord_le hx j
  intro _
  refine ⟨l, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨hx, he⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [ev, ev]
    exact Finset.sum_le_sum fun j hj => (coord_le hy j).trans (he j hj).ge
  · rintro _ ⟨⟨x, hx, rfl⟩, hm⟩
    have he := le_antisymm (ub x hx) (hm (A 1) ⟨1, pole_mem, rfl⟩)
    rw [ev, ev] at he
    have hle : ∀ j ∈ s, x j ≤ (1 : V4) j := fun j _ => coord_le hx j
    have he' := (Finset.sum_eq_sum_iff_of_le (f := x) (g := (1 : V4)) hle).mp he
    exact ⟨x, ⟨hx, he'⟩, rfl⟩

lemma cut_pole (A : V4 ≃ₗ[ℝ] V4) (s : Finset (Fin 4)) : A 1 ∈ cut A s :=
  ⟨1, ⟨pole_mem, fun _ _ => rfl⟩, rfl⟩

lemma cut_side (A : V4 ≃ₗ[ℝ] V4) {s : Finset (Fin 4)} {i : Fin 4} (hi : i ∉ s) :
    A (side i) ∈ cut A s := by
  refine ⟨side i, ⟨side_mem i, ?_⟩, rfl⟩
  intro j hj
  apply side_other
  intro h
  subst j
  exact hi hj

lemma cut_dim_pos (A : V4 ≃ₗ[ℝ] V4) {s : Finset (Fin 4)} {i : Fin 4} (hi : i ∉ s) :
    1 ≤ dim (cut A s) := by
  rw [dim, Submodule.one_le_finrank_iff]
  intro h
  have hs := (vectorSpan_eq_bot_iff_subsingleton ℝ).mp h
  have he := A.injective (hs (cut_side A hi) (cut_pole A s))
  have hh := side_self i
  rw [he, Pi.one_apply] at hh
  norm_num at hh

lemma dim_of_level {F : Set V4} (l : V4 →ₗ[ℝ] ℝ) (hp : F.Nonempty)
    (h : ∀ y ∈ F, l y = 1) : dim F + 1 ≤ 4 := by
  have hker : vectorSpan ℝ F ≤ LinearMap.ker l := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    apply LinearMap.mem_ker.mpr
    change l (x - y) = 0
    rw [map_sub, h x hx, h y hy, sub_self]
  have hne : vectorSpan ℝ F ≠ ⊤ := by
    intro heq
    obtain ⟨p, hp⟩ := hp
    have hm : p ∈ vectorSpan ℝ F := by
      rw [heq]
      exact Submodule.mem_top
    have hz := LinearMap.mem_ker.mp (hker hm)
    rw [h p hp] at hz
    norm_num at hz
  have hl := Submodule.finrank_lt hne
  rw [Module.finrank_fin_fun] at hl
  exact hl

lemma cut_dim_lt (A : V4 ≃ₗ[ℝ] V4) {s : Finset (Fin 4)} {k : Fin 4} (hk : k ∈ s) :
    dim (cut A s) + 1 ≤ 4 := by
  let l := (LinearMap.proj k : V4 →ₗ[ℝ] ℝ).comp A.symm.toLinearMap
  refine dim_of_level l ⟨A 1, cut_pole A s⟩ ?_
  rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
  change A.symm (A x) k = 1
  rw [A.symm_apply_apply]
  exact hx k hk

lemma dot_nonneg (x : V4) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)

lemma dot_pos {x : V4} (h : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (dot_nonneg x) fun he => h (dotProduct_self_eq_zero.mp he.symm)

-- Test the quadratic along a line at its stationary parameter.
lemma quadratic_test {a d : ℝ} (hd : 0 < d)
    (h : ∀ t : ℝ, 0 ≤ t * (t * d + 2 * a)) : a = 0 := by
  let t := -a / d
  have ht : t * d = -a := div_mul_cancel₀ _ (ne_of_gt hd)
  have hs : 0 ≤ t * d * (t * d + 2 * a) := by
    calc
      0 ≤ t * (t * d + 2 * a) * d := mul_nonneg (h t) hd.le
      _ = _ := by ring
  rw [ht] at hs
  by_contra ha
  nlinarith only [hs, mul_self_pos.mpr ha]

lemma foot_perp {F : Set V4} {p w : V4} (hp : p ∈ F)
    (hmin : ∀ q ∈ affineSpan ℝ F, p ⬝ᵥ p ≤ q ⬝ᵥ q)
    (hw : w ∈ vectorSpan ℝ F) (hne : w ≠ 0) : p ⬝ᵥ w = 0 := by
  apply quadratic_test (dot_pos hne)
  intro t
  have hq : t • w + p ∈ affineSpan ℝ F :=
    vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan (mem_affineSpan ℝ hp)
      ((vectorSpan ℝ F).smul_mem t hw)
  have h := hmin _ hq
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  rw [dotProduct_comm w p] at h
  nlinarith only [h]

lemma cut_foot (A : V4 ≃ₗ[ℝ] V4) (hs : IsSphereLike (A '' poly))
    {s : Finset (Fin 4)} {i k : Fin 4} (hi : i ∉ s) (hk : k ∈ s) :
    ∃ x ∈ poly, (∀ j ∈ s, x j = 1) ∧
      ∀ j ∉ s, A x ⬝ᵥ A (axis j) = 0 := by
  obtain ⟨p, hp, hmin⟩ := hs _ (cut_exposed A s) (cut_dim_pos A hi) (cut_dim_lt A hk)
  obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := hp
  refine ⟨x, hx, hx', ?_⟩
  intro j hj
  have hm : A 1 - A (side j) ∈ vectorSpan ℝ (cut A s) :=
    vsub_mem_vectorSpan ℝ (cut_pole A s) (cut_side A hj)
  rw [← map_sub, side, sub_sub_cancel] at hm
  refine foot_perp (F := cut A s) ⟨x, ⟨hx, hx'⟩, rfl⟩ hmin hm ?_
  intro he
  apply axis_ne_zero j
  apply A.injective
  rw [he, map_zero]

lemma edge_identity (x : V4) (i : Fin 4) (h : ∀ j, j ≠ i → x j = 1) :
    x + (1 - x i) • (axis i : V4) = 1 := by
  funext j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
  by_cases he : j = i
  · subst j
    rw [axis_self]
    ring
  · rw [axis_other he, h j he, mul_zero, add_zero]

lemma edge_nonneg (A : V4 ≃ₗ[ℝ] V4) (hs : IsSphereLike (A '' poly)) (i : Fin 4) :
    0 ≤ A 1 ⬝ᵥ A (axis i) := by
  obtain ⟨k, hk⟩ := exists_ne i
  have hm : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
  obtain ⟨x, hx, he, ho⟩ := cut_foot A hs (Finset.notMem_erase i Finset.univ) hm
  have hid := edge_identity x i fun j hj => he j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  have hz := ho i (Finset.notMem_erase i Finset.univ)
  have ht : 0 ≤ 1 - x i := by linarith [coord_le hx i]
  rw [← hid, map_add, map_smul, add_dotProduct, hz, zero_add, smul_dotProduct, smul_eq_mul]
  exact mul_nonneg ht (dot_nonneg _)

lemma dot_expansion (A : V4 ≃ₗ[ℝ] V4) (p x : V4) :
    p ⬝ᵥ A x = ∑ i, x i * (p ⬝ᵥ A (axis i)) := by
  calc
    p ⬝ᵥ A x = p ⬝ᵥ A (∑ i, x i • (axis i : V4)) := by rw [axis_expansion]
    _ = _ := by simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

lemma facet_foot (A : V4 ≃ₗ[ℝ] V4) (hs : IsSphereLike (A '' poly)) (k : Fin 4) :
    ∃ x : V4, x k = 1 ∧ 3 ≤ (∑ j, x j) ∧
      ∀ y : V4, A x ⬝ᵥ A y = y k * (A x ⬝ᵥ A (axis k)) := by
  obtain ⟨i, hi⟩ := exists_ne k
  have hn : i ∉ ({k} : Finset (Fin 4)) := fun h => hi (Finset.mem_singleton.mp h)
  obtain ⟨x, hx, he, ho⟩ := cut_foot A hs hn (Finset.mem_singleton_self k)
  have hxk := he k (Finset.mem_singleton_self k)
  refine ⟨x, hxk, ?_, ?_⟩
  · linarith [lower_wall hx k]
  · intro y
    rw [dot_expansion]
    apply Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
    intro j _ hj
    rw [ho j (fun h => hj (Finset.mem_singleton.mp h)), mul_zero]

-- The normals are the integral rows of the inverse transformation.
def DualRows (A : V4 ≃ₗ[ℝ] V4) (m : Fin 4 → Z4) : Prop :=
  ∀ i y, toReal (m i) ⬝ᵥ y = A.symm y i

def gram (m : Fin 4 → Z4) (k j : Fin 4) : ℝ :=
  toReal (m k) ⬝ᵥ toReal (m j)

lemma row_pair {A : V4 ≃ₗ[ℝ] V4} {m : Fin 4 → Z4} (hm : DualRows A m)
    (i : Fin 4) (x : V4) : toReal (m i) ⬝ᵥ A x = x i := by
  rw [hm i, A.symm_apply_apply]

lemma row_ne {A : V4 ≃ₗ[ℝ] V4} {m : Fin 4 → Z4} (hm : DualRows A m)
    {k j : Fin 4} (h : j ≠ k) : toReal (m k) ≠ toReal (m j) := by
  intro he
  have hh := row_pair hm k (axis k)
  rw [he, row_pair hm, axis_other h, axis_self] at hh
  norm_num at hh

lemma row_coords {A : V4 ≃ₗ[ℝ] V4} {m : Fin 4 → Z4} (hm : DualRows A m)
    (k j : Fin 4) : A.symm (toReal (m k)) j = gram m k j := by
  rw [← hm j, gram, dotProduct_comm]

lemma gram_sum {A : V4 ≃ₗ[ℝ] V4} {m : Fin 4 → Z4} (hm : DualRows A m)
    (hs : IsSphereLike (A '' poly)) (k : Fin 4) :
    3 * gram m k k ≤ ∑ j, gram m k j := by
  obtain ⟨x, hx, hsum, hperp⟩ := facet_foot A hs k
  let c := A x ⬝ᵥ A (axis k)
  have hc (j : Fin 4) : x j = gram m k j * c := by
    have h := hperp (A.symm (toReal (m j)))
    rw [A.apply_symm_apply, dotProduct_comm (A x), row_pair hm, ← hm k] at h
    exact h
  have hkc := hc k
  rw [hx] at hkc
  have hn : 0 ≤ gram m k k := dot_nonneg (toReal (m k))
  calc
    3 * gram m k k ≤ (∑ j, x j) * gram m k k := mul_le_mul_of_nonneg_right hsum hn
    _ = ∑ j, gram m k j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hc j]
      calc
        gram m k j * c * gram m k k = gram m k j * (gram m k k * c) := by ring
        _ = _ := by rw [← hkc, mul_one]

lemma cast_dot (v w : Z4) : toReal v ⬝ᵥ toReal w = ((v ⬝ᵥ w : ℤ) : ℝ) := by
  simp only [dotProduct, toReal, Int.cast_sum, Int.cast_mul]

lemma integer_gap {a b : ℤ} (h : (a : ℝ) < (b : ℝ)) : (a : ℝ) + 1 ≤ (b : ℝ) := by
  have hlt : a < b := Int.cast_lt.mp h
  have hle : a + 1 ≤ b := by omega
  simpa only [Int.cast_add, Int.cast_one] using (Int.cast_le (R := ℝ)).mpr hle

lemma longest_gap {A : V4 ≃ₗ[ℝ] V4} {m : Fin 4 → Z4} (hm : DualRows A m)
    {k : Fin 4} (hk : ∀ j, gram m j j ≤ gram m k k)
    (j : Fin 4) (hj : j ≠ k) : gram m k j + 1 ≤ gram m k k := by
  have hpos := dot_pos (sub_ne_zero.mpr (row_ne hm hj))
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (toReal (m j)) (toReal (m k))] at hpos
  have hlt : gram m k j < gram m k k := by
    change 0 < gram m k k - gram m k j - (gram m k j - gram m j j) at hpos
    linarith only [hpos, hk j]
  simp only [gram, cast_dot] at hlt ⊢
  exact integer_gap hlt

-- Off the diagonal each entry loses at least one. Even omitting any
-- one entry, the other three together lose at least two.
lemma row_lower_bound (d : V4) (k : Fin 4) (hs : 3 * d k ≤ ∑ j, d j)
    (hg : ∀ j, j ≠ k → d j + 1 ≤ d k) (i : Fin 4) : 2 ≤ d i := by
  have he (j : Fin 4) : 0 ≤ d k - 1 + (axis k : V4) j - d j := by
    by_cases h : j = k
    · subst j
      rw [axis_self]
      linarith
    · rw [axis_other h]
      linarith [hg j h]
  have hle := Finset.single_le_sum
    (f := fun j => d k - 1 + (axis k : V4) j - d j)
    (fun j _ => he j) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_four, axis_sum] at hle
  by_cases h : i = k
  · subst i
    rw [axis_self] at hle
    linarith
  · rw [axis_other h] at hle
    linarith

lemma large_row {A : V4 ≃ₗ[ℝ] V4} {m : Fin 4 → Z4} (hm : DualRows A m)
    (hs : IsSphereLike (A '' poly)) : ∃ k, ∀ j, 2 ≤ gram m k j := by
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => gram m i i)
  exact ⟨k, row_lower_bound (gram m k) k (gram_sum hm hs k) (longest_gap hm hk)⟩

lemma pole_norm (A : V4 ≃ₗ[ℝ] V4) {b : Z4} (hb : A 1 = toReal b) :
    1 ≤ A 1 ⬝ᵥ A 1 := by
  have hne : A 1 ≠ 0 := by
    intro h
    have he : (1 : V4) = 0 := A.injective (h.trans (map_zero A).symm)
    have he' := congrFun he 0
    change (1 : ℝ) = 0 at he'
    norm_num at he'
  have hp := dot_pos hne
  rw [hb, cast_dot] at hp ⊢
  have hz : ((0 : ℤ) : ℝ) < ((b ⬝ᵥ b : ℤ) : ℝ) := by rwa [Int.cast_zero]
  simpa only [Int.cast_zero, zero_add] using integer_gap hz

lemma impossible {A : V4 ≃ₗ[ℝ] V4} {m : Fin 4 → Z4} (hm : DualRows A m)
    {b : Z4} (hb : A 1 = toReal b) (hs : IsSphereLike (A '' poly)) : False := by
  obtain ⟨k, hk⟩ := large_row hm hs
  have hlarge : 2 * (A 1 ⬝ᵥ A 1) ≤ A 1 ⬝ᵥ toReal (m k) := by
    calc
      2 * (A 1 ⬝ᵥ A 1) = ∑ i, 2 * (A 1 ⬝ᵥ A (axis i)) := by
        rw [dot_expansion A (A 1) 1, Finset.mul_sum]
        simp only [Pi.one_apply, one_mul]
      _ ≤ ∑ i, A.symm (toReal (m k)) i * (A 1 ⬝ᵥ A (axis i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [row_coords hm]
        exact mul_le_mul_of_nonneg_right (hk i) (edge_nonneg A hs i)
      _ = A 1 ⬝ᵥ toReal (m k) := by
        rw [← dot_expansion A (A 1) (A.symm (toReal (m k))), A.apply_symm_apply]
  rw [dotProduct_comm (A 1) (toReal (m k)), row_pair hm, Pi.one_apply] at hlarge
  linarith only [hlarge, pole_norm A hb]

def actionOf (φ : SpecialLinearGroup (Fin 4) ℤ) : V4 ≃ₗ[ℝ] V4 :=
  SpecialLinearGroup.toLin' (SpecialLinearGroup.map (Int.castRingHom ℝ) φ)

def rowsOf (φ : SpecialLinearGroup (Fin 4) ℤ) : Fin 4 → Z4 :=
  fun i => (φ⁻¹ : SpecialLinearGroup (Fin 4) ℤ) i

lemma action_apply (φ : SpecialLinearGroup (Fin 4) ℤ) (x : V4) :
    actionOf φ x = (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x :=
  rfl

lemma inverse_rows (φ : SpecialLinearGroup (Fin 4) ℤ) :
    DualRows (actionOf φ) (rowsOf φ) := by
  intro i y
  rw [actionOf, SpecialLinearGroup.toLin'_symm_apply, ← map_inv, Matrix.toLin'_apply] <;> rfl

lemma action_pole (φ : SpecialLinearGroup (Fin 4) ℤ) :
    actionOf φ 1 = toReal ((φ : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ (1 : Z4)) := by
  funext i
  rw [action_apply]
  change toReal (φ i) ⬝ᵥ (1 : V4) = ((φ i ⬝ᵥ (1 : Z4) : ℤ) : ℝ)
  rw [← cast_dot, real_one]

lemma no_image (φ : SpecialLinearGroup (Fin 4) ℤ) :
    ¬ IsSphereLike ((fun x => (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x)
      '' poly) := by
  have h : (fun x => (φ : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x) =
      (actionOf φ : V4 → V4) := funext fun x => (action_apply φ x).symm
  rw [h]
  exact impossible (inverse_rows φ) (action_pole φ)

end

end Example4

theorem main_false : ¬ (∀ (n : ℕ) (P : Set (Fin n → ℝ)), IsSmoothFano P →
    ∃ φ : SpecialLinearGroup (Fin n) ℤ,
      IsSphereLike ((fun x => (φ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x) '' P)) := by
  intro hall
  obtain ⟨φ, hφ⟩ := hall 4 Example4.poly Example4.smooth
  exact Example4.no_image φ hφ

end OMA.S_mo_216280_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216280_c2.main) := OMA.S_mo_216280_c2.main_false
