import OMAStatements.S_mo_378752

open OMA.S_mo_378752

namespace OMA

private theorem evaluate_factor {V : Type*} (pt : V → Point) (c j : V)
    (a b : ℝ) (h : (pt j).1 ≠ (pt c).1) :
    evaluate pt c j a b = ((pt j).1 - (pt c).1) * (a + b * ordinate pt c j) := by
  unfold evaluate ordinate
  field_simp [sub_ne_zero.mpr h]

private theorem surrounds_at_iff {V : Type*} (pt : V → Point) (c : V) (T : Finset V)
    (h : ∀ j ∈ T, (pt j).1 ≠ (pt c).1) :
    SurroundsAt pt c T ↔ Surrounds (plusRays pt c T) (minusRays pt c T) := by
  classical
  constructor
  · intro hs a b hab
    obtain ⟨j, hj, hjpos⟩ := hs a b hab
    rw [evaluate_factor pt c j a b (h j hj), mul_pos_iff] at hjpos
    rcases hjpos with ⟨hx, he⟩ | ⟨hx, he⟩
    · exact Or.inl ⟨_, Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, sub_pos.mp hx⟩, rfl⟩, he⟩
    · exact Or.inr ⟨_, Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, sub_neg.mp hx⟩, rfl⟩, he⟩
  · intro hs a b hab
    rcases hs a b hab with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hj, hx⟩ := Finset.mem_filter.mp hj
      exact ⟨j, hj, (evaluate_factor pt c j a b (h j hj)).symm ▸
        mul_pos (sub_pos.mpr hx) he⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hj, hx⟩ := Finset.mem_filter.mp hj
      exact ⟨j, hj, (evaluate_factor pt c j a b (h j hj)).symm ▸
        mul_pos_of_neg_of_neg (sub_neg.mpr hx) he⟩

-- The two strict crossings give a positive evaluation for either sign of the slope coefficient.
private theorem surrounds_of_crossings {P M : Finset ℝ}
    (h₁ : ∃ p ∈ P, ∃ m ∈ M, p < m) (h₂ : ∃ m ∈ M, ∃ p ∈ P, m < p) :
    Surrounds P M := by
  obtain ⟨p, hp, m, hm, hpm⟩ := h₁
  obtain ⟨v, hv, u, hu, hvu⟩ := h₂
  intro a b hab
  by_contra! h
  obtain ⟨hP, hM⟩ := h
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have := mul_neg_of_neg_of_pos hb (sub_pos.mpr hpm)
    linarith [hP p hp, hM m hm]
  · have ha : a = 0 := by linarith [hP p hp, hM m hm]
    exact hab.elim (fun h => h ha) (fun h => h rfl)
  · have := mul_pos hb (sub_pos.mpr hvu)
    linarith [hP u hu, hM v hv]

-- Strictly overlapping slope ranges give an endpoint inside the opposite range
-- or two distinct endpoints common to both ranges.
private theorem surrounding_shapes {X Y : Finset ℝ} (h : Surrounds X Y) :
    (∃ y ∈ Y, ∃ l ∈ X, ∃ r ∈ X, l < y ∧ y < r) ∨
    (∃ y ∈ X, ∃ l ∈ Y, ∃ r ∈ Y, l < y ∧ y < r) ∨
    (∃ l ∈ X ∩ Y, ∃ r ∈ X ∩ Y, l < r) := by
  have hX : X.Nonempty := by
    rcases h 1 0 (Or.inl one_ne_zero) with ⟨p, hp, _⟩ | ⟨m, hm, hc⟩
    · exact ⟨p, hp⟩
    · norm_num at hc
  have hY : Y.Nonempty := by
    rcases h (-1) 0 (Or.inl (by norm_num)) with ⟨p, hp, hc⟩ | ⟨m, hm, _⟩
    · norm_num at hc
    · exact ⟨m, hm⟩
  let xl := X.min' hX
  let xr := X.max' hX
  let yl := Y.min' hY
  let yr := Y.max' hY
  have hxl : xl ∈ X := X.min'_mem hX
  have hxr : xr ∈ X := X.max'_mem hX
  have hyl : yl ∈ Y := Y.min'_mem hY
  have hyr : yr ∈ Y := Y.max'_mem hY
  have h₁ : xl < yr := by
    rcases h xl (-1) (Or.inr (by norm_num)) with ⟨p, hp, hc⟩ | ⟨m, hm, hc⟩
    · linarith [X.min'_le p hp]
    · linarith [Y.le_max' m hm]
  have h₂ : yl < xr := by
    rcases h (-xr) 1 (Or.inr one_ne_zero) with ⟨p, hp, hc⟩ | ⟨m, hm, hc⟩
    · linarith [X.le_max' p hp]
    · linarith [Y.min'_le m hm]
  rcases lt_trichotomy xl yl with hl | hl | hl
  · exact Or.inl ⟨yl, hyl, xl, hxl, xr, hxr, hl, h₂⟩
  · rcases lt_trichotomy xr yr with hr | hr | hr
    · exact Or.inr (Or.inl ⟨xr, hxr, yl, hyl, yr, hyr, h₂, hr⟩)
    · exact Or.inr (Or.inr ⟨xl, Finset.mem_inter.mpr ⟨hxl, hl ▸ hyl⟩,
        xr, Finset.mem_inter.mpr ⟨hxr, hr ▸ hyr⟩, hr ▸ h₁⟩)
    · exact Or.inl ⟨yr, hyr, xl, hxl, xr, hxr, h₁, hr⟩
  · exact Or.inr (Or.inl ⟨xl, hxl, yl, hyl, yr, hyr, hl, h₁⟩)

private theorem best_ends {S : Finset ℝ} {w : ℝ → ℝ} {l y r : ℝ}
    (hl : l ∈ S) (hr : r ∈ S) (hly : l < y) (hyr : y < r) :
    ∃ a b, BestEnds S w y a b := by
  classical
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image (S.filter (· < y)) w
    ⟨l, Finset.mem_filter.mpr ⟨hl, hly⟩⟩
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (S.filter (y < ·)) w
    ⟨r, Finset.mem_filter.mpr ⟨hr, hyr⟩⟩
  obtain ⟨haS, hay⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hyb⟩ := Finset.mem_filter.mp hb
  exact ⟨a, b, haS, hbS, hay, hyb, fun x hx hxy => hamin x (Finset.mem_filter.mpr ⟨hx, hxy⟩),
    fun x hx hyx => hbmin x (Finset.mem_filter.mpr ⟨hx, hyx⟩)⟩

private theorem best_lines {S : Finset ℝ} {w : ℝ → ℝ} {l r : ℝ}
    (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r) : ∃ a b, BestLines S w a b := by
  classical
  let U := (S ×ˢ S).filter (fun z => z.1 < z.2)
  have hmem (x z : ℝ) : (x, z) ∈ U ↔ (x ∈ S ∧ z ∈ S) ∧ x < z := by
    simp [U, Finset.mem_product]
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := Finset.exists_min_image U
    (fun z => w z.1 + w z.2) ⟨(l, r), (hmem l r).mpr ⟨⟨hl, hr⟩, hlr⟩⟩
  obtain ⟨⟨ha, hb⟩, hlt⟩ := (hmem a b).mp hab
  exact ⟨a, b, ha, hb, hlt, fun x hx z hz hxz => hmin (x, z) ((hmem x z).mpr ⟨⟨hx, hz⟩, hxz⟩)⟩

private theorem candidate_le (P M : Finset ℝ) (wp wm : ℝ → ℝ)
    (hwp : ∀ x, 0 ≤ wp x) (hwm : ∀ x, 0 ≤ wm x)
    (X Y : Finset ℝ) (hX : X ⊆ P) (hY : Y ⊆ M) (h : Surrounds X Y) :
    ∃ A B, Candidate P M wp wm A B ∧ Surrounds A B ∧
      rayCost wp wm A B ≤ rayCost wp wm X Y := by
  classical
  have sum_le {s t : Finset ℝ} {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hst : s ⊆ t) :
      ∑ x ∈ s, w x ≤ ∑ x ∈ t, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg hst fun x _ _ => hw x
  have pair_le {s : Finset ℝ} {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x)
      {l r : ℝ} (hl : l ∈ s) (hr : r ∈ s) (hlt : l < r) :
      w l + w r ≤ ∑ x ∈ s, w x := by
    simpa [Finset.sum_pair hlt.ne] using sum_le hw (show {l, r} ⊆ s by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hl
      · exact hr)
  have single_le {s : Finset ℝ} {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x)
      {x : ℝ} (hx : x ∈ s) : w x ≤ ∑ z ∈ s, w z :=
    Finset.single_le_sum (fun z _ => hw z) hx
  rcases surrounding_shapes h with ⟨y, hy, l, hl, r, hr, hly, hyr⟩ |
    ⟨y, hy, l, hl, r, hr, hly, hyr⟩ | ⟨l, hl, r, hr, hlr⟩
  · obtain ⟨a, b, hab⟩ := best_ends (w := wp) (hX hl) (hX hr) hly hyr
    have ⟨_, _, hay, hyb, hamin, hbmin⟩ := hab
    refine ⟨{a, b}, {y}, Or.inl ⟨y, hY hy, a, b, hab, rfl, rfl⟩, ?_, ?_⟩
    · exact surrounds_of_crossings ⟨a, by simp, y, by simp, hay⟩
        ⟨y, by simp, b, by simp, hyb⟩
    · simp only [rayCost, Finset.sum_pair (hay.trans hyb).ne, Finset.sum_singleton]
      exact add_le_add
        ((add_le_add (hamin l (hX hl) hly) (hbmin r (hX hr) hyr)).trans
          (pair_le hwp hl hr (hly.trans hyr)))
        (single_le hwm hy)
  · obtain ⟨a, b, hab⟩ := best_ends (w := wm) (hY hl) (hY hr) hly hyr
    have ⟨_, _, hay, hyb, hamin, hbmin⟩ := hab
    refine ⟨{y}, {a, b}, Or.inr (Or.inl ⟨y, hX hy, a, b, hab, rfl, rfl⟩), ?_, ?_⟩
    · exact surrounds_of_crossings ⟨y, by simp, b, by simp, hyb⟩
        ⟨a, by simp, y, by simp, hay⟩
    · simp only [rayCost, Finset.sum_pair (hay.trans hyb).ne, Finset.sum_singleton]
      exact add_le_add (single_le hwp hy)
        ((add_le_add (hamin l (hY hl) hly) (hbmin r (hY hr) hyr)).trans
          (pair_le hwm hl hr (hly.trans hyr)))
  · obtain ⟨hlX, hlY⟩ := Finset.mem_inter.mp hl
    obtain ⟨hrX, hrY⟩ := Finset.mem_inter.mp hr
    have hl' : l ∈ P ∩ M := Finset.mem_inter.mpr ⟨hX hlX, hY hlY⟩
    have hr' : r ∈ P ∩ M := Finset.mem_inter.mpr ⟨hX hrX, hY hrY⟩
    obtain ⟨a, b, hab⟩ := best_lines (w := fun z => wp z + wm z) hl' hr' hlr
    have ⟨_, _, hablt, hmin⟩ := hab
    refine ⟨{a, b}, {a, b}, Or.inr (Or.inr ⟨a, b, hab, rfl, rfl⟩), ?_, ?_⟩
    · exact surrounds_of_crossings ⟨a, by simp, b, by simp, hablt⟩
        ⟨a, by simp, b, by simp, hablt⟩
    · simp only [rayCost, Finset.sum_pair hablt.ne]
      linarith [hmin l hl' r hr' hlr, pair_le hwp hlX hrX hlr, pair_le hwm hlY hrY hlr]

-- Two reflected triangles have centers at horizontal distance ten.
private noncomputable def points (c : Fin 8) : Point :=
  match c.val with
  | 0 => (0, 0)
  | 1 => (-1, 0)
  | 2 => (1, 1)
  | 3 => (1, -1)
  | 4 => (10, 0)
  | 5 => (11, 0)
  | 6 => (9, 1)
  | _ => (9, -1)

private def spokes (c : Fin 8) : Finset (Fin 8) :=
  if c = 0 then {1, 2, 3} else if c = 4 then {5, 6, 7} else ∅

private def side (c : Fin 8) : Bool := c.val < 4

private theorem points_injective : Function.Injective points := by
  intro i j h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;>
    first | rfl | (norm_num [points] at hx; done) | norm_num [points] at hy

private theorem spokes_surround (c : Fin 8) (hc : c = 0 ∨ c = 4) :
    SurroundsAt points c (spokes c) := by
  intro a b hab
  by_contra! h
  rcases hc with rfl | rfl
  · have h₁ := h 1 (by decide)
    have h₂ := h 2 (by decide)
    have h₃ := h 3 (by decide)
    norm_num [evaluate, points, Fin.val_ofNat] at h₁ h₂ h₃
    exact hab.elim (fun ha => ha (by linarith)) (fun hb => hb (by linarith))
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    have h₃ := h 7 (by decide)
    norm_num [evaluate, points, Fin.val_ofNat] at h₁ h₂ h₃
    exact hab.elim (fun ha => ha (by linarith)) (fun hb => hb (by linarith))

-- Each normal separates one local spoke from the other two.
private noncomputable def normal (j : Fin 8) : Point :=
  match j.val with
  | 1 => (-1, 0)
  | 2 => (1, 2)
  | 3 => (1, -2)
  | 5 => (1, 0)
  | 6 => (-1, 2)
  | 7 => (-1, -2)
  | _ => (0, 0)

private theorem normal_nonzero {c j : Fin 8} (hc : c = 0 ∨ c = 4)
    (hj : j ∈ spokes c) :
    (normal j).1 ≠ 0 ∨ (normal j).2 ≠ 0 := by
  rcases hc with rfl | rfl
  all_goals
    simp [spokes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> left <;> norm_num [normal, Fin.val_ofNat]

private theorem normal_exposes {c j k : Fin 8} (hc : c = 0 ∨ c = 4)
    (hj : j ∈ spokes c) (hk : k ∈ spokes c) (hne : k ≠ j) :
    evaluate points c k (normal j).1 (normal j).2 ≤ 0 := by
  rcases hc with rfl | rfl
  all_goals
    simp [spokes, Finset.mem_insert, Finset.mem_singleton] at hj hk
    rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | norm_num [evaluate, points, normal, Fin.val_ofNat]

private theorem spokes_cost_lt (c : Fin 8) (hc : c = 0 ∨ c = 4) :
    cost points c (spokes c) < 5 := by
  have hs : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rcases hc with rfl | rfl
  · rw [show spokes 0 = {1, 2, 3} by decide, cost,
      Finset.sum_insert (s := ({2, 3} : Finset (Fin 8))) (by decide : (1 : Fin 8) ∉ _),
      Finset.sum_pair (by decide : (2 : Fin 8) ≠ 3)]
    norm_num [length, points, Fin.val_ofNat]
    linarith
  · rw [show spokes 4 = {5, 6, 7} by decide, cost,
      Finset.sum_insert (s := ({6, 7} : Finset (Fin 8))) (by decide : (5 : Fin 8) ∉ _),
      Finset.sum_pair (by decide : (6 : Fin 8) ≠ 7)]
    norm_num [length, points, Fin.val_ofNat]
    linarith

private theorem nonlocal_length {c j : Fin 8} (hc : c = 0 ∨ c = 4)
    (hne : j ≠ c) (hj : j ∉ spokes c) : 9 ≤ length points c j := by
  rcases hc with rfl | rfl
  all_goals
    fin_cases j
    all_goals
      first
      | exact (hne rfl).elim
      | exact (hj (by decide)).elim
      | apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
        norm_num [points, Fin.val_ofNat]

private theorem spokes_optimal (c : Fin 8) (hc : c = 0 ∨ c = 4) :
    UniqueOptimum points c (spokes c) := by
  classical
  refine ⟨?_, spokes_surround c hc, ?_⟩
  · rcases hc with rfl | rfl <;> decide
  intro T hTc hT
  by_cases hsub : T ⊆ spokes c
  · left
    refine hsub.antisymm ?_
    intro j hj
    obtain ⟨k, hk, hpos⟩ := hT (normal j).1 (normal j).2 (normal_nonzero hc hj)
    have hkj : k = j := by
      by_contra hne
      exact (not_lt_of_ge (normal_exposes hc hj (hsub hk) hne)) hpos
    exact hkj ▸ hk
  · right
    obtain ⟨j, hjT, hj⟩ := Finset.not_subset.mp hsub
    have hne : j ≠ c := fun he => hTc (he ▸ hjT)
    have hle : length points c j ≤ cost points c T :=
      Finset.single_le_sum (f := length points c) (fun _ _ => Real.sqrt_nonneg _) hjT
    linarith [spokes_cost_lt c hc, nonlocal_length hc hne hj]

private theorem no_surround_of_support (c : Fin 8) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ j, evaluate points c j a b ≤ 0) (T : Finset (Fin 8)) :
    ¬ SurroundsAt points c T := by
  intro hs
  obtain ⟨j, _, hj⟩ := hs a b hab
  exact (not_lt_of_ge (h j)) hj

private theorem outer_not_surrounded (c : Fin 8) (h₀ : c ≠ 0) (h₄ : c ≠ 4)
    (T : Finset (Fin 8)) : ¬ SurroundsAt points c T := by
  fin_cases c
  · exact (h₀ rfl).elim
  · apply no_surround_of_support _ (-1) 0 (Or.inl (by norm_num))
    intro j
    fin_cases j <;> norm_num [evaluate, points]
  · apply no_surround_of_support _ 0 1 (Or.inr one_ne_zero)
    intro j
    fin_cases j <;> norm_num [evaluate, points]
  · apply no_surround_of_support _ 0 (-1) (Or.inr (by norm_num))
    intro j
    fin_cases j <;> norm_num [evaluate, points]
  · exact (h₄ rfl).elim
  · apply no_surround_of_support _ 1 0 (Or.inl one_ne_zero)
    intro j
    fin_cases j <;> norm_num [evaluate, points]
  · apply no_surround_of_support _ 0 1 (Or.inr one_ne_zero)
    intro j
    fin_cases j <;> norm_num [evaluate, points]
  · apply no_surround_of_support _ 0 (-1) (Or.inr (by norm_num))
    intro j
    fin_cases j <;> norm_num [evaluate, points]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_378752.main := by
  refine ⟨fun _ => surrounds_at_iff, candidate_le, ?_⟩
  refine ⟨points, spokes, side, points_injective, ?_, ?_, ⟨0, 1, by decide, rfl⟩,
    ⟨4, 5, by decide, rfl⟩⟩
  · intro c
    by_cases h₀ : c = 0
    · exact Or.inl (spokes_optimal c (Or.inl h₀))
    by_cases h₄ : c = 4
    · exact Or.inl (spokes_optimal c (Or.inr h₄))
    exact Or.inr ⟨by simp [spokes, h₀, h₄], outer_not_surrounded c h₀ h₄⟩
  · intro c j hj
    fin_cases c <;> fin_cases j <;> simp [spokes, side] at hj ⊢
