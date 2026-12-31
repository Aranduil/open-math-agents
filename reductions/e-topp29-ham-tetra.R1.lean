import OMAStatements.S_e_topp29_ham_tetra
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join

-- Credit: @HenryHe520
open OMA.S_e_topp29_ham_tetra
open Set hiding card_le_card mem_singleton eq_of_subset_of_card_le mem_toFinset mem_insert mem_inter
open Filter Topology
open Finset (mem_erase mem_filter mem_inter mem_insert card_erase_of_mem
  mem_insert_of_mem eq_of_subset_of_card_le card_le_card mem_singleton coe_subset
  mem_insert_self card_pos sum_const_nat erase_subset filter_subset
  sum_le_sum exists_mem_notMem_of_card_lt_card)
open List (mem_toFinset mem_append_left mem_append_right mem_append mem_cons_self
  mem_cons perm_cons_erase isChain_cons_cons not_mem_nil exists_mem_of_ne_nil)
open scoped Classical

namespace OMA.R_e_topp29_ham_tetra_R1

/-! ### Affine coordinates, separation and coverage by matching walls -/

/- A tetrahedron is a basis, with nonnegative coordinates on its hull. -/

lemma cell_basis {V t : Cell} (ht : IsTet V t) :
    ∃ b : AffineBasis t ℝ Point, ∀ i, b i = i.val := by
  have hc : Fintype.card t = Module.finrank ℝ Point + 1 := by
    rw [Fintype.card_coe, ht.2.1, Module.finrank_pi, Fintype.card_fin]
  exact ⟨⟨_, ht.2.2, ht.2.2.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hc⟩, fun _ => rfl⟩

lemma cell_range {t : Cell} {b : AffineBasis t ℝ Point}
    (hb : ∀ i, b i = i.val) : range b = (t : Set Point) := by
  ext p
  exact ⟨by rintro ⟨i, rfl⟩; rw [hb]; exact i.property,
    fun hp => ⟨⟨p, hp⟩, hb _⟩⟩

lemma cell_coords {t : Cell} {b : AffineBasis t ℝ Point}
    (hb : ∀ i, b i = i.val) {p : Point} :
    p ∈ region t ↔ ∀ i, 0 ≤ b.coord i p := by
  rw [region, ← cell_range hb, b.convexHull_eq_nonneg_coord]
  rfl

lemma scalar_coord {t : Cell} (b : AffineBasis t ℝ Point)
    (f : Point →ᵃ[ℝ] ℝ) (i : t) (hf : ∀ j, i ≠ j → f (b j) = 0) (x : Point) :
    f x = f (b i) * b.coord i x := by
  have he : f = f (b i) • b.coord i := by
    apply AffineMap.ext_on b.tot
    rintro _ ⟨j, rfl⟩
    change f (b j) = f (b i) * b.coord i (b j)
    by_cases h : i = j
    · subst j
      rw [b.coord_apply_eq, mul_one]
    · rw [hf j h, b.coord_apply_ne h, mul_zero]
  exact DFunLike.congr_fun he x

lemma face_of_zero {t : Cell} {b : AffineBasis t ℝ Point}
    (hb : ∀ i, b i = i.val) {z : Point} (hz : z ∈ region t)
    {F : Set Point} (hc : ∀ i, b.coord i z ≠ 0 → b i ∈ F) :
    z ∈ convexHull ℝ F := by
  classical
  let S := Finset.univ.filter (fun i : t => b.coord i z ≠ 0)
  have hs : ∑ i ∈ S, b.coord i z = 1 := by
    rw [← b.sum_coord_apply_eq_one z]
    apply Finset.sum_subset (filter_subset _ _)
    intro i hi hn
    by_contra h
    exact hn (mem_filter.mpr ⟨hi, h⟩)
  have hw : ∑ i ∈ S, b.coord i z • b i = z := by
    refine Eq.trans ?_ (b.linear_combination_coord_eq_self z)
    apply Finset.sum_subset (filter_subset _ _)
    intro i hi hn
    have h : b.coord i z = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hi, h⟩)
    rw [h, zero_smul]
  exact hw ▸ (convex_convexHull ℝ F).sum_mem (fun i _ => (cell_coords hb).mp hz i) hs
    (fun i hi => subset_convexHull ℝ F (hc i (mem_filter.mp hi).2))

lemma affine_nonneg_hull {F : Set Point} (f : Point →ᵃ[ℝ] ℝ)
    (h : ∀ v ∈ F, 0 ≤ f v) {x : Point} (hx : x ∈ convexHull ℝ F) :
    0 ≤ f x := by
  exact convexHull_min (t := f ⁻¹' Ici 0) (fun v hv => h v hv)
    ((convex_Ici (0 : ℝ)).affine_preimage f) hx

/- Strict separation away from the common vertices suffices even on flat facets. -/
lemma separate_cells {V t u : Cell} (ht : IsTet V t)
    (h : ∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
      (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))) :
    region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point)) := by
  obtain ⟨f, hft, hfu⟩ := h
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro x ⟨hxt, hxu⟩
  have hx : f x ≤ 0 := by
    exact convexHull_min (t := f ⁻¹' Iic 0) (fun p hp => (hfu p hp).1)
      ((convex_Iic (0 : ℝ)).affine_preimage f) hxu
  obtain ⟨b, hb⟩ := cell_basis ht
  apply face_of_zero hb hxt
  intro i hi
  have hit : b i ∈ t := by rw [hb]; exact i.property
  refine ⟨hit, (hft (b i) hit).2 ?_⟩
  have e : ∑ j, b.coord j x * f (b j) = f x := by
    have eq := Finset.univ.map_affineCombination b (fun j => b.coord j x)
      (b.sum_coord_apply_eq_one x) f
    rw [b.affineCombination_coord_eq_self, Finset.univ.affineCombination_eq_linear_combination
      _ _ (b.sum_coord_apply_eq_one x)] at eq
    simpa [smul_eq_mul, Function.comp_def] using eq.symm
  have hp : 0 < b.coord i x := lt_of_le_of_ne ((cell_coords hb).mp hxt i) (Ne.symm hi)
  have hle : b.coord i x * f (b i) ≤ 0 :=
    calc
      _ ≤ ∑ j, b.coord j x * f (b j) := by
        apply Finset.single_le_sum _ (Finset.mem_univ i)
        intro j _
        exact mul_nonneg ((cell_coords hb).mp hxt j)
          (hft (b j) (by rw [hb]; exact j.property)).1
      _ ≤ 0 := e.trans_le hx
  exact le_antisymm (nonpos_of_mul_nonpos_right hle hp) (hft _ hit).1

/- A ray from x in a generic direction never first meets a cell along
   a lower-dimensional face. Exclude one affine hyperplane per pair of
   coordinates when the first is negative at x. -/

lemma avoid_affine {ι : Type} [Finite ι] (f g : ι → Point →ᵃ[ℝ] ℝ)
    (hfg : ∀ i, f i ≠ g i) {U : Set Point} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ i, f i y ≠ g i y := by
  have hd (i : ι) : Dense {y | f i y ≠ g i y} := by
    apply dense_iff_inter_open.mpr
    intro W hw hwne
    by_contra h
    refine hfg i (AffineMap.ext_on (hw.affineSpan_eq_top hwne) ?_)
    intro y hy
    by_contra hne'
    exact h ⟨y, hy, hne'⟩
  have ha : Dense (⋂ i, {y | f i y ≠ g i y}) := by
    exact dense_iInter_of_isOpen (fun i => isOpen_ne_fun (f i).continuous_of_finiteDimensional
      (g i).continuous_of_finiteDimensional) hd
  obtain ⟨y, hy, hy'⟩ := ha.inter_open_nonempty U ho hne
  exact ⟨y, hy, mem_iInter.mp hy'⟩

lemma generic_point {ι : Type} [Finite ι] (T : ι → Cell)
    (B : ∀ k, AffineBasis (T k) ℝ Point) (x : Point)
    {U : Set Point} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ k (i j : T k) (s : ℝ), 0 < s → (B k).coord i x < 0 →
      (B k).coord i (AffineMap.lineMap x y s) = 0 →
      (B k).coord j (AffineMap.lineMap x y s) = 0 → i = j := by
  classical
  let J := Σ k : ι, {p : (T k) × (T k) // p.1 ≠ p.2 ∧ (B k).coord p.1 x < 0}
  let f : J → Point →ᵃ[ℝ] ℝ := fun ⟨k, p⟩ =>
    (B k).coord p.val.1 x • (B k).coord p.val.2
  let g : J → Point →ᵃ[ℝ] ℝ := fun ⟨k, p⟩ =>
    (B k).coord p.val.2 x • (B k).coord p.val.1
  have hn : ∀ q, f q ≠ g q := by
    rintro ⟨k, ⟨⟨i, j⟩, hij, hi⟩⟩ h
    have eq := DFunLike.congr_fun h (B k j)
    change (B k).coord i x * (B k).coord j (B k j) =
      (B k).coord j x * (B k).coord i (B k j) at eq
    rw [(B k).coord_apply_eq, (B k).coord_apply_ne hij, mul_one, mul_zero] at eq
    exact ne_of_lt hi eq
  obtain ⟨y, hy, hy'⟩ := avoid_affine f g hn ho hne
  refine ⟨y, hy, ?_⟩
  intro k i j s hs hx hi hj
  by_contra hij
  apply hy' ⟨k, ⟨(i, j), hij, hx⟩⟩
  change (B k).coord i x * (B k).coord j y =
    (B k).coord j x * (B k).coord i y
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at hi hj
  apply mul_left_cancel₀ hs.ne'
  linear_combination (B k).coord i x * hj - (B k).coord j x * hi

lemma first_parameter {S : Set Point} (hS : IsClosed S) {x y : Point}
    (hx : x ∉ S) (hy : y ∈ S) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ AffineMap.lineMap x y s ∈ S ∧
      ∀ r : ℝ, 0 ≤ r → r < s → AffineMap.lineMap x y r ∉ S := by
  let f : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap x y
  have hc : IsCompact (Icc (0 : ℝ) 1 ∩ f ⁻¹' S) :=
    isCompact_Icc.inter_right (hS.preimage f.continuous_of_finiteDimensional)
  obtain ⟨s, ⟨hs, hs'⟩, hmin⟩ := hc.exists_isLeast
    ⟨1, right_mem_Icc.mpr zero_le_one, by simpa [f] using hy⟩
  have hpos : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    rintro rfl
    exact hx (by simpa [f] using hs')
  refine ⟨s, hpos, hs.2, hs', ?_⟩
  intro r hr hrs hmem
  exact hrs.not_ge (hmin ⟨⟨hr, hrs.le.trans hs.2⟩, hmem⟩)

lemma first_face {t : Cell} {b : AffineBasis t ℝ Point}
    (hb : ∀ i, b i = i.val) {x y : Point} {s : ℝ} (hs : 0 < s)
    (hz : AffineMap.lineMap x y s ∈ region t)
    (hmiss : ∀ r : ℝ, 0 ≤ r → r < s → AffineMap.lineMap x y r ∉ region t) :
    ∃ i, b.coord i x < 0 ∧ b.coord i (AffineMap.lineMap x y s) = 0 := by
  let z := AffineMap.lineMap x y s
  have hp : ∀ i, 0 ≤ b.coord i z := (cell_coords hb).mp hz
  by_contra! h
  have hn : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ∀ i, 0 ≤ b.coord i (AffineMap.lineMap x z r) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : b.coord i x < 0
    · have hpos : 0 < b.coord i z := lt_of_le_of_ne (hp i) (Ne.symm (h i hi))
      have ht : Continuous (fun r : ℝ => b.coord i (AffineMap.lineMap x z r)) :=
        (continuous_barycentric_coord b i).comp
          (AffineMap.lineMap x z : ℝ →ᵃ[ℝ] Point).continuous_of_finiteDimensional
      have hpos' : 0 < b.coord i (AffineMap.lineMap x z (1 : ℝ)) := by simpa using hpos
      exact ((ht.continuousAt.eventually (eventually_gt_nhds hpos')).filter_mono
        nhdsWithin_le_nhds).mono fun _ h' => h'.le
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) (not_lt.mp hi))
        (mul_nonneg hr.1.le (hp i))
  obtain ⟨r, hr, hr'⟩ := (hn.and (show ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1
    from Ioo_mem_nhdsLT zero_lt_one)).exists
  apply hmiss (r * s) (mul_nonneg hr'.1.le hs.le) (mul_lt_of_lt_one_left hs hr'.2)
  rw [← AffineMap.lineMap_lineMap_right]
  exact (cell_coords hb).mpr hr

/- Crossing the relative interior of a triangle reverses the sign of
   the missing barycentric coordinate, even with other coplanar sites. -/

lemma no_support {V t : Cell} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (i : t) {x : Point} (hx : x ∈ convexHull ℝ (V : Set Point)) (hix : b.coord i x < 0)
    (f : Point →ᵃ[ℝ] ℝ) (hi : 0 < f i.val) (hf : ∀ p ∈ t, p ≠ i.val → f p = 0)
    (hv : ∀ p ∈ V, 0 ≤ f p) : False := by
  have hf' (j : t) (h : i ≠ j) : f (b j) = 0 := by
    rw [hb]
    exact hf _ j.property (fun e => h (Subtype.ext e.symm))
  have h0 := affine_nonneg_hull f hv hx
  rw [scalar_coord b f i hf' x, hb] at h0
  exact (mul_neg_of_pos_of_neg hi hix).not_ge h0

lemma across_wall {t u : Cell} {b : AffineBasis t ℝ Point} {c : AffineBasis u ℝ Point}
    (hb : ∀ i, b i = i.val) (hc : ∀ j, c j = j.val) (hcard : t.card = u.card)
    (i : t) (hni : i.val ∉ u) (hface : ∀ p ∈ t, p ≠ i.val → p ∈ u)
    (hsep : ∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
      (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t)))
    {z x : Point} (hz : z ∈ region t) (hi : b.coord i z = 0) (hx : b.coord i x < 0) :
    z ∈ region u ∧ ∃ j, 0 < c.coord j x ∧ c.coord j z = 0 := by
  classical
  have hu : z ∈ region u := by
    apply face_of_zero hb hz
    intro l hl
    rw [hb]
    exact hface _ l.property (fun e => hl ((Subtype.ext e : l = i) ▸ hi))
  have hneq : t ≠ u := by
    rintro rfl
    exact hni i.property
  obtain ⟨q, hqu, hqt⟩ : ∃ q ∈ u, q ∉ t := by
    by_contra! h
    exact hneq (eq_of_subset_of_card_le h hcard.le).symm
  let j : u := ⟨q, hqu⟩
  have hs : t.erase i.val ⊆ u.erase q := by
    intro p hp
    obtain ⟨hne, hpt⟩ := mem_erase.mp hp
    exact mem_erase.mpr ⟨by rintro rfl; exact hqt hpt, hface _ hpt hne⟩
  have he : t.erase i.val = u.erase q := eq_of_subset_of_card_le hs (by
    rw [card_erase_of_mem i.property, card_erase_of_mem hqu, hcard])
  obtain ⟨f, ht, hu'⟩ := hsep
  have hfi : 0 < f (b i) := by
    rw [hb]
    exact lt_of_le_of_ne (ht _ i.property).1 (fun e => hni ((ht _ i.property).2 e.symm))
  have hfj : f (c j) < 0 := by
    rw [hc]
    exact lt_of_le_of_ne (hu' _ hqu).1 (fun e => hqt ((hu' _ hqu).2 e))
  have ht0 (l : t) (h : i ≠ l) : f (b l) = 0 := by
    rw [hb]
    have hl := hface _ l.property (fun e => h (Subtype.ext e.symm))
    exact le_antisymm (hu' _ hl).1 (ht _ l.property).1
  have hu0 (l : u) (h : j ≠ l) : f (c l) = 0 := by
    rw [hc]
    have hl : l.val ∈ u.erase q := mem_erase.mpr
      ⟨fun e => h (Subtype.ext e.symm), l.property⟩
    rw [← he] at hl
    exact le_antisymm (hu' _ l.property).1 (ht _ (mem_erase.mp hl).2).1
  have hz0 : f z = 0 := by rw [scalar_coord b f i ht0, hi, mul_zero]
  have hx0 : f x < 0 := by
    rw [scalar_coord b f i ht0]
    exact mul_neg_of_pos_of_neg hfi hx
  rw [scalar_coord c f j hu0] at hz0 hx0
  refine ⟨hu, j, ?_, (mul_eq_zero.mp hz0).resolve_left hfj.ne⟩
  by_contra! h
  exact hx0.not_ge (mul_nonneg_of_nonpos_of_nonpos hfj.le h)

/- The local test is in the spirit of the intersection and cocircuit
   conditions in J. Rambau, TOPCOM (ZIB Report 02-17). We prove it
   directly for the geometric definitions used by TOPP 29. -/
lemma mesh_of_walls {V : Cell} {ts : List Cell}
    (hne : ts ≠ []) (ht : ∀ t ∈ ts, IsTet V t)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, t ≠ u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))))
    (hw : ∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u) :
    IsTetrahedralization V ts := by
  classical
  refine ⟨ht, ?_, fun t h u k e => separate_cells (ht t h) (hsep t h u k e)⟩
  intro x
  constructor
  · intro hx
    let T := ts.toFinset
    have hmem (k : T) : k.val ∈ ts := mem_toFinset.mp k.property
    obtain ⟨t₀, ht₀⟩ := exists_mem_of_ne_nil ts hne
    let k₀ : T := ⟨t₀, mem_toFinset.mpr ht₀⟩
    choose B hB using fun k : T => cell_basis (ht _ (hmem k))
    let S : Set Point := ⋃ k : T, region k.val
    have hS : IsClosed S := isClosed_iUnion_of_finite fun k =>
      (k.val.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hne' : (interior (region t₀)).Nonempty := by
      apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      have hb := (B k₀).tot
      rw [cell_range (hB k₀)] at hb
      exact hb
    obtain ⟨y, hy, hg⟩ := generic_point (fun k : T => k.val) B x isOpen_interior hne'
    suffices x ∈ S by
      obtain ⟨k, hk⟩ := mem_iUnion.mp this
      exact ⟨_, hmem k, hk⟩
    by_contra hxo
    have hys : y ∈ S := mem_iUnion.mpr ⟨k₀, interior_subset hy⟩
    obtain ⟨s, hs, _, hz, hmiss⟩ := first_parameter hS hxo hys
    let z := AffineMap.lineMap x y s
    have hfront (k : T) (hk : z ∈ region k.val) :
        ∃ i, (B k).coord i x < 0 ∧ (B k).coord i z = 0 := by
      apply first_face (hB k) hs hk
      intro r hr hrs h
      exact hmiss r hr hrs (mem_iUnion.mpr ⟨k, h⟩)
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    obtain ⟨i, hix, hiz⟩ := hfront k hk
    rcases hw _ (hmem k) i.val i.property with ⟨f, hi, hf, hv⟩ | ⟨u, hut, hni, hf⟩
    · exact no_support (hB k) i hx hix f hi hf hv
    · let l : T := ⟨u, mem_toFinset.mpr hut⟩
      have hcard : k.val.card = l.val.card :=
        (ht _ (hmem k)).2.1.trans (ht _ (hmem l)).2.1.symm
      have hneq : k.val ≠ u := fun e => hni (e ▸ i.property)
      obtain ⟨hl, j, hjx, hjz⟩ := across_wall (hB k) (hB l) hcard i hni hf
        (hsep _ (hmem k) u hut hneq) hk hiz hix
      obtain ⟨m, hmx, hmz⟩ := hfront l hl
      have he : m = j := hg l m j s hs hmx hmz hjz
      exact hjx.not_ge (he ▸ hmx.le)
  · rintro ⟨t, h, hx⟩
    exact convexHull_mono (coe_subset.mpr (ht t h).1) hx

/-! ### Dual connectivity and necessity of the wall conditions -/

lemma triangle_of_switch {V t u : Cell} (ht : IsTet V t) {a : Point}
    (ha : a ∈ t) (ha' : a ∉ u) (h : ∀ p ∈ t, p ≠ a → p ∈ u) :
    ShareTriangle t u := by
  classical
  have he : t ∩ u = t.erase a := by
    ext p
    rw [mem_inter, mem_erase]
    constructor
    · rintro ⟨hp, hpu⟩
      exact ⟨by rintro rfl; exact ha' hpu, hp⟩
    · rintro ⟨hpa, hp⟩
      exact ⟨hp, h _ hp hpa⟩
  change (t ∩ u).card = 3
  rw [he, card_erase_of_mem ha, ht.2.1]

lemma inner_exclusive {V t u : Cell} (ht : IsTet V t) (hu : IsTet V u) (hne : t ≠ u)
    (he : region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point)))
    {x : Point} (hx : x ∈ interior (region t)) : x ∉ region u := by
  intro hxu
  have h : x ∈ convexHull ℝ ((t : Set Point) ∩ (u : Set Point)) :=
    he ▸ (show x ∈ region t ∩ region u from ⟨interior_subset hx, hxu⟩)
  obtain ⟨p, hpt, hpu⟩ : ∃ p ∈ t, p ∉ u := by
    by_contra! hs
    exact hne (eq_of_subset_of_card_le hs (by rw [ht.2.1, hu.2.1]))
  obtain ⟨b, hb⟩ := cell_basis ht
  let i : t := ⟨p, hpt⟩
  rw [region, ← cell_range hb, b.interior_convexHull] at hx
  apply (show 0 < b.coord i x from hx i).not_ge
  refine convexHull_min (t := b.coord i ⁻¹' Iic 0) ?_
    ((convex_Iic (0 : ℝ)).affine_preimage _) h
  rintro q ⟨hqt, hqu⟩
  let j : t := ⟨q, hqt⟩
  have hij : i ≠ j := by
    intro h
    have e : p = q := congrArg Subtype.val h
    exact hpu (e ▸ hqu)
  have heq : b.coord i q = 0 := by simpa only [hb] using b.coord_apply_ne hij
  exact heq.le

/- Every proper nonempty subfamily leaves an internal wall unpaired. -/
lemma dual_cross {V : Cell} {ts A : List Cell}
    (ht : ∀ t ∈ ts, IsTet V t)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, t ≠ u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))))
    (hw : ∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u)
    (hA : A ≠ []) (hsub : A ⊆ ts) (hproper : ∃ t ∈ ts, t ∉ A) :
    ∃ t ∈ A, ∃ u ∈ ts, u ∉ A ∧ ShareTriangle t u := by
  by_contra! hno
  have ha : IsTetrahedralization V A := by
    refine mesh_of_walls hA (fun t h => ht t (hsub h))
      (fun t h u k => hsep t (hsub h) u (hsub k)) ?_
    intro t h a hat
    rcases hw t (hsub h) a hat with hd | ⟨u, hu, hnu, hf⟩
    · exact Or.inl hd
    · refine Or.inr ⟨u, ?_, hnu, hf⟩
      by_contra hna
      exact hno t h u hu hna (triangle_of_switch (ht _ (hsub h)) hat hnu hf)
  obtain ⟨t, hts, hnt⟩ := hproper
  obtain ⟨b, hb⟩ := cell_basis (ht _ hts)
  have hn : (interior (region t)).Nonempty := by
    rw [region, ← cell_range hb]
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr b.tot
  obtain ⟨x, hx⟩ := hn
  have hxv : x ∈ convexHull ℝ (V : Set Point) :=
    convexHull_mono (coe_subset.mpr (ht _ hts).1) (interior_subset hx)
  obtain ⟨u, hua, hxu⟩ := (ha.2.1 x).mp hxv
  have hne : t ≠ u := by rintro rfl; exact hnt hua
  exact inner_exclusive (ht _ hts) (ht _ (hsub hua)) hne
    (separate_cells (ht _ hts) (hsep t hts u (hsub hua) hne)) hx hxu

/- Coordinates detect precisely which vertices of a simplex are needed
   to represent a point. This also handles intersections of lower rank. -/

lemma zero_off_face {t : Cell} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {F : Set Point} (hf : F ⊆ (t : Set Point)) {x : Point}
    (hx : x ∈ convexHull ℝ F) {i : t} (hi : b i ∉ F) :
    b.coord i x = 0 := by
  have hn : 0 ≤ b.coord i x := (cell_coords hb).mp (convexHull_mono hf hx) i
  refine le_antisymm ?_ hn
  refine convexHull_min (t := b.coord i ⁻¹' Iic 0) ?_
    ((convex_Iic (0 : ℝ)).affine_preimage _) hx
  intro q hq
  let j : t := ⟨q, hf hq⟩
  have hj : b j = q := hb _
  have hij : i ≠ j := by
    rintro rfl
    exact hi (by rwa [hj])
  have h0 := b.coord_apply_ne hij
  rw [hj] at h0
  exact h0.le

lemma center_of_face {t : Cell} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (I : Finset t) (hI : I.Nonempty) :
    ∃ z ∈ region t, (∀ i ∈ I, 0 < b.coord i z) ∧ ∀ i ∉ I, b.coord i z = 0 := by
  let z := I.centroid ℝ b
  have hp (i : t) (hi : i ∈ I) : 0 < b.coord i z := by
    dsimp [z]
    rw [b.coord_apply_centroid hi]
    exact inv_pos.mpr (by exact_mod_cast card_pos.mpr hI)
  have hz (i : t) (hi : i ∉ I) : b.coord i z = 0 := by
    exact b.coord_apply_combination_of_notMem hi (I.sum_centroidWeights_eq_one_of_nonempty ℝ hI)
  refine ⟨z, (cell_coords hb).mpr ?_, hp, hz⟩
  intro i
  by_cases hi : i ∈ I
  · exact (hp i hi).le
  · exact (hz i hi).ge

lemma step_inside {t : Cell} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {z y : Point} (hz : z ∈ region t) (hy : ∀ i, b.coord i z = 0 → 0 ≤ b.coord i y) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ AffineMap.lineMap y z r ∈ region t := by
  by_contra! h
  have hz' : AffineMap.lineMap y z (1 : ℝ) ∈ region t := by simpa using hz
  obtain ⟨i, hi, h0⟩ := first_face hb zero_lt_one hz' h
  exact hi.not_ge (hy i (by simpa using h0))

lemma positive_extra {u : Cell} {c : AffineBasis u ℝ Point} (hc : ∀ j, c j = j.val)
    {F : Set Point} (hf : F ⊆ (u : Set Point)) {y : Point}
    (hy : y ∈ convexHull ℝ F) : ∃ j, c j ∈ F ∧ 0 < c.coord j y := by
  have hnu : y ∈ region u := convexHull_mono hf hy
  by_contra! h
  have hz (j : u) : c.coord j y = 0 := by
    by_cases hj : c j ∈ F
    · exact le_antisymm (h j hj) ((cell_coords hc).mp hnu j)
    · exact zero_off_face hc hf hy hj
  have hsum := c.sum_coord_apply_eq_one y
  simp [hz] at hsum

lemma cone_disjoint {t u : Cell} {b : AffineBasis t ℝ Point} {c : AffineBasis u ℝ Point}
    (hb : ∀ i, b i = i.val) (hc : ∀ j, c j = j.val)
    (he : region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point))) :
    Disjoint (convexHull ℝ ((u : Set Point) \ (t : Set Point)))
      {x | ∀ i, b i ∉ u → 0 ≤ b.coord i x} := by
  classical
  apply Set.disjoint_left.mpr
  intro y hy hcon
  have huy : y ∈ region u := convexHull_mono sdiff_subset hy
  obtain ⟨j, hj, hjpos⟩ := positive_extra hc sdiff_subset hy
  let I := Finset.univ.filter fun i : t => b i ∈ u
  have hz : ∃ z ∈ region t, z ∈ region u ∧ ∀ i, b.coord i z = 0 → 0 ≤ b.coord i y := by
    by_cases hI : I.Nonempty
    · obtain ⟨z, hz, hp, h0⟩ := center_of_face hb I hI
      refine ⟨z, hz, face_of_zero hb hz ?_, ?_⟩
      · intro i hi
        have hm : i ∈ I := by
          by_contra hn
          exact hi (h0 i hn)
        exact (mem_filter.mp hm).2
      · intro i hzero
        apply hcon i
        intro hi
        exact (hp i (mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)).ne' hzero
    · have ha (i : t) : 0 ≤ b.coord i y :=
        hcon i (fun hi => hI ⟨i, mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      exact ⟨y, (cell_coords hb).mpr ha, huy, fun i _ => ha i⟩
  obtain ⟨z, hzt, hzu, hcond⟩ := hz
  obtain ⟨r, hr, hlt, hw⟩ := step_inside hb hzt hcond
  have hw' : AffineMap.lineMap y z r ∈ region u := by
    rw [AffineMap.lineMap_apply_module]
    exact convex_convexHull ℝ _ huy hzu (sub_nonneg.mpr hlt.le) hr (sub_add_cancel _ _)
  have hf := he ▸ (show AffineMap.lineMap y z r ∈ region t ∩ region u from ⟨hw, hw'⟩)
  have h0 := zero_off_face hc inter_subset_right hf (i := j) (fun h => hj.2 h.1)
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at h0
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hjpos)
    (mul_nonneg hr ((cell_coords hc).mp hzu j))).ne' h0

/- A separating functional for each ordered pair of cells.
   First enforce strictness only on the second difference, then subtract
   the opposite functional to get strictness on both differences. -/

lemma ray_min {f : Point →ᵃ[ℝ] ℝ} {a : ℝ} {p q : Point}
    (h : ∀ r : ℝ, 0 ≤ r → a < f (AffineMap.lineMap p q r)) : f p ≤ f q := by
  by_contra! hn
  have hp : a < f p := by simpa using h 0 le_rfl
  have hpos : 0 < f p - f q := sub_pos.mpr hn
  let r := (f p - a) / (f p - f q)
  have hr := h r (div_nonneg (sub_nonneg.mpr hp.le) hpos.le)
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring'] at hr
  have hd : r * (f p - f q) = f p - a := div_mul_cancel₀ _ hpos.ne'
  linarith

lemma one_side {V t u : Cell} (ht : IsTet V t) (hu : IsTet V u)
    (he : region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point))) :
    ∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p) ∧ (∀ p ∈ t, p ∈ u → f p = 0) ∧
      ∀ p ∈ u, p ∉ t → f p < 0 := by
  classical
  obtain ⟨b, hb⟩ := cell_basis ht
  obtain ⟨c, hc⟩ := cell_basis hu
  let W : Set Point := {x | ∀ i, b i ∉ u → 0 ≤ b.coord i x}
  have hw (p : Point) (hp : p ∈ t) : p ∈ W :=
    fun i _ => (cell_coords hb).mp (subset_convexHull ℝ _ hp) i
  have hW : W = ⋂ i, ⋂ (_ : b i ∉ u), (b.coord i ⁻¹' Ici 0) := by
    ext x
    simp only [W, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ici]
  have hwc : Convex ℝ W := by
    rw [hW]
    exact convex_iInter fun i => convex_iInter fun _ =>
      (convex_Ici (0 : ℝ)).affine_preimage (b.coord i)
  have hws : IsClosed W := by
    rw [hW]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_Ici.preimage (continuous_barycentric_coord b i)
  obtain ⟨L, a, d, hL, had, hd⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ ((u : Set Point) \ (t : Set Point)))
    (u.finite_toSet.sdiff.isCompact_convexHull ℝ) hwc hws (cone_disjoint hb hc he)
  let l : Point →ᵃ[ℝ] ℝ := L.toLinearMap.toAffineMap
  have hu' (p : Point) (hp : p ∈ u) (hn : p ∉ t) : l p < a :=
    hL _ (subset_convexHull ℝ _ ⟨hp, hn⟩)
  have hmin (p : Point) (hp : p ∈ t) (hpu : p ∈ u) (q : Point) (hq : q ∈ t) :
      l p ≤ l q := by
    apply ray_min (a := d)
    intro r hr
    apply hd
    intro i hi
    have hz : b.coord i p = 0 := by
      let j : t := ⟨p, hp⟩
      have heq : b j = p := hb _
      have hij : i ≠ j := by
        intro e
        apply hi
        rwa [e, heq]
      rw [← heq, b.coord_apply_ne hij]
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hz, mul_zero, zero_add]
    exact mul_nonneg hr (hw q hq i hi)
  by_cases h : ∃ p ∈ t, p ∈ u
  · obtain ⟨p, hpt, hpu⟩ := h
    refine ⟨l - AffineMap.const ℝ Point (l p), fun q hq => sub_nonneg.mpr (hmin p hpt hpu q hq),
      fun q hqt hqu => sub_eq_zero.mpr (le_antisymm (hmin q hqt hqu p hpt) (hmin p hpt hpu q hqt)),
      fun q hqu hqt => sub_neg.mpr ((hu' q hqu hqt).trans (had.trans (hd p (hw p hpt))))⟩
  · exact ⟨l - AffineMap.const ℝ Point a, fun q hq => sub_nonneg.mpr (had.trans (hd q (hw q hq))).le,
      fun q hqt hqu => (h ⟨q, hqt, hqu⟩).elim, fun q hqu hqt => sub_neg.mpr (hu' q hqu hqt)⟩

lemma exact_separator {V t u : Cell} (ht : IsTet V t) (hu : IsTet V u)
    (he : region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point))) :
    (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))) := by
  obtain ⟨f, hft, hf0, hfu⟩ := one_side ht hu he
  obtain ⟨g, hgu, hg0, hgt⟩ := one_side hu ht (by rw [inter_comm, inter_comm (u : Set Point), he])
  refine ⟨f - g, ?_, ?_⟩
  · intro p hp
    change 0 ≤ f p - g p ∧ (f p - g p = 0 → p ∈ u)
    by_cases h : p ∈ u
    · simp [hf0 p hp h, hg0 p h hp, h]
    · have hpos := sub_pos.mpr ((hgt p hp h).trans_le (hft p hp))
      exact ⟨hpos.le, fun e => (hpos.ne' e).elim⟩
  · intro p hp
    change f p - g p ≤ 0 ∧ (f p - g p = 0 → p ∈ t)
    by_cases h : p ∈ t
    · simp [hf0 p h hp, hg0 p hp h, h]
    · have hneg := sub_neg.mpr ((hfu p hp h).trans_le (hgu p hp))
      exact ⟨hneg.le, fun e => (hneg.ne e).elim⟩

lemma wall_of_mesh {V : Cell} {ts : List Cell} (h : IsTetrahedralization V ts)
    (t : Cell) (ht : t ∈ ts) (a : Point) (ha : a ∈ t) :
    (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u := by
  classical
  obtain ⟨b, hb⟩ := cell_basis (h.1 t ht)
  let i : t := ⟨a, ha⟩
  have hbi : b i = a := hb _
  by_cases hs : ∀ v ∈ V, 0 ≤ b.coord i v
  · refine Or.inl ⟨b.coord i, ?_, ?_, hs⟩
    · rw [← hbi, b.coord_apply_eq]
      exact zero_lt_one
    · intro p hp hne
      let j : t := ⟨p, hp⟩
      have hbj : b j = p := hb _
      have hij : i ≠ j := fun e => hne (congrArg Subtype.val e.symm)
      rw [← hbj, b.coord_apply_ne hij]
  push Not at hs
  obtain ⟨v, hv, hneg⟩ := hs
  let I := Finset.univ.erase i
  have hI : I.Nonempty := by
    apply card_pos.mp
    rw [show I = Finset.univ.erase i from rfl, card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_coe, (h.1 t ht).2.1]
    decide
  obtain ⟨z, hzt, hpos, hzero⟩ := center_of_face hb I hI
  have hz : b.coord i z = 0 := hzero i (Finset.notMem_erase _ _)
  let U := ts.toFinset.erase t
  let S := ⋃ u ∈ U, region u
  have hclosed : IsClosed S := isClosed_biUnion_finset fun u _ =>
    (u.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hzs : z ∈ S := by
    by_contra hn
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), AffineMap.lineMap z v r ∈ Sᶜ := by
      have hb' : AffineMap.lineMap z v (0 : ℝ) ∈ Sᶜ := by simpa using hn
      have hcont : Continuous (AffineMap.lineMap z v : ℝ →ᵃ[ℝ] Point) :=
        AffineMap.continuous_of_finiteDimensional _
      exact (hcont.continuousAt.eventually (hclosed.isOpen_compl.eventually_mem hb')).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨r, hrs, hr⟩ := (hev.and (show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1
      from Ioo_mem_nhdsGT zero_lt_one)).exists
    have hp : AffineMap.lineMap z v r ∈ convexHull ℝ (V : Set Point) := by
      rw [AffineMap.lineMap_apply_module]
      exact convex_convexHull ℝ _ ((h.2.1 z).mpr ⟨t, ht, hzt⟩)
        (subset_convexHull ℝ _ hv) (sub_nonneg.mpr hr.2.le) hr.1.le (sub_add_cancel _ _)
    obtain ⟨u, hu, hp'⟩ := (h.2.1 _).mp hp
    have hne : u ≠ t := by
      rintro rfl
      have hc := (cell_coords hb).mp hp' i
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hz, mul_zero, zero_add] at hc
      exact (mul_neg_of_pos_of_neg hr.1 hneg).not_ge hc
    exact hrs (mem_biUnion (mem_erase.mpr ⟨hne, mem_toFinset.mpr hu⟩) hp')
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hzs
  obtain ⟨hne, hu'⟩ := mem_erase.mp hu
  have hut := mem_toFinset.mp hu'
  have he := h.2.2 t ht u hut hne.symm
  have hf : z ∈ convexHull ℝ ((t : Set Point) ∩ (u : Set Point)) :=
    he ▸ (show z ∈ region t ∩ region u from ⟨hzt, hzu⟩)
  have hshare (p : Point) (hp : p ∈ t) (hpa : p ≠ a) : p ∈ u := by
    let j : t := ⟨p, hp⟩
    have hm : j ∈ I := mem_erase.mpr
      ⟨fun e => hpa (congrArg Subtype.val e), Finset.mem_univ j⟩
    by_contra hn
    apply (hpos j hm).ne'
    apply zero_off_face hb inter_subset_left hf
    rw [hb]
    exact fun k => hn k.2
  refine Or.inr ⟨u, hut, ?_, hshare⟩
  intro hau
  have hsub : t ⊆ u := by
    intro p hp
    by_cases heq : p = a
    · exact heq.symm ▸ hau
    · exact hshare _ hp heq
  exact hne (eq_of_subset_of_card_le hsub (by
    rw [(h.1 t ht).2.1, (h.1 u hut).2.1])).symm

section

open AffineSubspace

lemma vertex_range (V : Cell) : range (fun v : V => v.val) = (V : Set Point) := by
  ext x
  exact ⟨by rintro ⟨v, rfl⟩; exact v.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩

lemma vertex_rank {V : Cell} (hv : IsVertexSet V) :
    Module.finrank ℝ (vectorSpan ℝ (range (fun v : V => v.val))) = 3 := by
  rw [vertex_range V, vectorSpan_eq_top_of_affineSpan_eq_top ℝ Point Point hv.1,
    finrank_top, Module.finrank_pi, Fintype.card_fin]

lemma vertex_count {V : Cell} (hv : IsVertexSet V) : 4 ≤ V.card := by
  have hs : affineSpan ℝ (range (fun v : V => v.val)) = ⊤ := by
    rw [vertex_range V, hv.1]
  have : Nonempty V :=
    Fintype.card_pos_iff.mp (card_pos_of_affineSpan_eq_top ℝ Point Point hs)
  have hc := finrank_vectorSpan_range_add_one_le ℝ (fun v : V => v.val)
  rw [vertex_rank hv, Fintype.card_coe] at hc
  exact hc

lemma base_case (V : Cell) (hv : IsVertexSet V) (hc : V.card = 4) :
    IsTetrahedralization V [V] := by
  have hi : AffineIndependent ℝ (fun v : V => v.val) :=
    (affineIndependent_iff_finrank_vectorSpan_eq ℝ (fun v : V => v.val)
      (n := 3) (by rw [Fintype.card_coe, hc])).mpr (vertex_rank hv)
  refine ⟨?_, ?_, ?_⟩
  · simpa using (show IsTet V V from ⟨Finset.Subset.refl V, hc, hi⟩)
  · simp [region]
  · simp

end

theorem mesh_iff_walls {V : Cell} {ts : List Cell} (hne : ts ≠ []) :
    IsTetrahedralization V ts ↔
    (∀ t ∈ ts, IsTet V t) ∧
    (∀ t ∈ ts, ∀ u ∈ ts, t ≠ u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t)))) ∧
    (∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u) := by
  constructor
  · intro h
    exact ⟨h.1, fun t ht u hu htu =>
      exact_separator (h.1 t ht) (h.1 u hu) (h.2.2 t ht u hu htu), wall_of_mesh h⟩
  · rintro ⟨ht, hsep, hw⟩
    exact mesh_of_walls hne ht hsep hw

theorem mesh_dual_cut {V : Cell} {ts A : List Cell}
    (hm : IsTetrahedralization V ts) (hA : A ≠ []) (hsub : A ⊆ ts)
    (hproper : ∃ t ∈ ts, t ∉ A) :
    ∃ t ∈ A, ∃ u ∈ ts, u ∉ A ∧ ShareTriangle t u := by
  have hne : ts ≠ [] := by
    obtain ⟨t, ht, _⟩ := hproper
    rintro rfl
    simp at ht
  obtain ⟨ht', hsep, hw⟩ := (mesh_iff_walls hne).mp hm
  exact dual_cross ht' hsep hw hA hsub hproper

/-! ### A local certificate with one singly covered point -/

lemma regular_ray {ι : Type} [Finite ι] (T : ι → Cell)
    (B : ∀ k, AffineBasis (T k) ℝ Point) (x : Point)
    {U : Set Point} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ k (i j : T k) (s : ℝ), 0 < s → (B k).coord i x ≠ 0 →
      (B k).coord i (AffineMap.lineMap x y s) = 0 →
      (B k).coord j (AffineMap.lineMap x y s) = 0 → i = j := by
  classical
  let J := Σ k : ι, {p : (T k) × (T k) // p.1 ≠ p.2 ∧ (B k).coord p.1 x ≠ 0}
  let f : J → Point →ᵃ[ℝ] ℝ := fun ⟨k, p⟩ =>
    (B k).coord p.val.1 x • (B k).coord p.val.2
  let g : J → Point →ᵃ[ℝ] ℝ := fun ⟨k, p⟩ =>
    (B k).coord p.val.2 x • (B k).coord p.val.1
  have hn : ∀ q, f q ≠ g q := by
    rintro ⟨k, ⟨⟨i, j⟩, hij, hi⟩⟩ h
    have eq := DFunLike.congr_fun h (B k j)
    change (B k).coord i x * (B k).coord j (B k j) =
      (B k).coord j x * (B k).coord i (B k j) at eq
    rw [(B k).coord_apply_eq, (B k).coord_apply_ne hij, mul_one, mul_zero] at eq
    exact hi eq
  obtain ⟨y, hy, hy'⟩ := avoid_affine f g hn ho hne
  refine ⟨y, hy, ?_⟩
  intro k i j s hs hx hi hj
  by_contra hij
  apply hy' ⟨k, ⟨(i, j), hij, hx⟩⟩
  change (B k).coord i x * (B k).coord j y =
    (B k).coord j x * (B k).coord i y
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at hi hj
  apply mul_left_cancel₀ hs.ne'
  linear_combination (B k).coord i x * hj - (B k).coord j x * hi

lemma point_off_walls {ι : Type} [Finite ι] (T : ι → Cell)
    (B : ∀ k, AffineBasis (T k) ℝ Point)
    {U : Set Point} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ k i, (B k).coord i x ≠ 0 := by
  let f : (Σ k, T k) → Point →ᵃ[ℝ] ℝ := fun ⟨k, i⟩ => (B k).coord i
  have hn : ∀ q, f q ≠ 0 := by
    rintro ⟨k, i⟩ h
    have eq := DFunLike.congr_fun h (B k i)
    change (B k).coord i (B k i) = 0 at eq
    exact one_ne_zero (((B k).coord_apply_eq i).symm.trans eq)
  obtain ⟨x, hx, h⟩ := avoid_affine f (fun _ => 0) hn ho hne
  exact ⟨x, hx, fun k i => h ⟨k, i⟩⟩

lemma approach_inside {t : Cell} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {z x : Point} (hz : z ∈ region t) (hx : ∀ i, b.coord i z = 0 → 0 < b.coord i x) :
    ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), AffineMap.lineMap x z r ∈ interior (region t) := by
  rw [region, ← cell_range hb, b.interior_convexHull]
  change ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ∀ i, 0 < b.coord i (AffineMap.lineMap x z r)
  apply Filter.eventually_all.mpr
  intro i
  rcases ((cell_coords hb).mp hz i).eq_or_lt with hi | hi
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, ← hi, mul_zero, add_zero]
    exact mul_pos (sub_pos.mpr hr.2) (hx i hi.symm)
  · have ht : Continuous (fun r : ℝ => b.coord i (AffineMap.lineMap x z r)) :=
      (continuous_barycentric_coord b i).comp
        (AffineMap.lineMap x z : ℝ →ᵃ[ℝ] Point).continuous_of_finiteDimensional
    have hpos : 0 < b.coord i (AffineMap.lineMap x z (1 : ℝ)) := by simpa using hi
    exact (ht.continuousAt.eventually (eventually_gt_nhds hpos)).filter_mono nhdsWithin_le_nhds

lemma closed_cells {ts : List Cell} {P : Cell → Prop} {S : Cell → Set Point}
    (h : ∀ t ∈ ts, IsClosed (S t)) :
    IsClosed {x | ∃ t ∈ ts, P t ∧ x ∈ S t} := by
  have hf : {t | t ∈ ts ∧ P t}.Finite := ts.finite_toSet.subset (fun _ ht => ht.1)
  have he : {x | ∃ t ∈ ts, P t ∧ x ∈ S t} = ⋃ t ∈ {t | t ∈ ts ∧ P t}, S t := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, and_assoc]
  rw [he]
  exact hf.isClosed_biUnion fun t ht => h t ht.1

lemma closed_region (t : Cell) : IsClosed (region t) :=
  (t.finite_toSet.isCompact_convexHull ℝ).isClosed

lemma inner_nonempty {V t : Cell} (ht : IsTet V t) : (interior (region t)).Nonempty := by
  obtain ⟨b, hb⟩ := cell_basis ht
  rw [region, ← cell_range hb]
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr b.tot

lemma inner_dense {V t : Cell} (ht : IsTet V t) {z : Point} (hz : z ∈ region t)
    {O : Set Point} (ho : IsOpen O) (hzo : z ∈ O) : (O ∩ interior (region t)).Nonempty := by
  have hd := (convex_convexHull ℝ (t : Set Point)).closure_interior_eq_closure_of_nonempty_interior
    (inner_nonempty ht)
  have h : z ∈ closure (interior (region t)) := by
    rw [region, hd]
    exact subset_closure hz
  exact mem_closure_iff.mp h O ho hzo

lemma switch_mate {V : Cell} {ts : List Cell}
    (ht : ∀ t ∈ ts, IsTet V t)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, ShareTriangle t u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))))
    (hw : ∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u)
    (B : ∀ k : {t // t ∈ ts}, AffineBasis k.val ℝ Point)
    (hB : ∀ k i, B k i = i.val)
    {x z : Point} (hx : x ∈ convexHull ℝ (V : Set Point))
    (k : {t // t ∈ ts}) (hk : z ∈ region k.val)
    (i : k.val) (hix : (B k).coord i x < 0) (hiz : (B k).coord i z = 0) :
    ∃ l : {t // t ∈ ts}, ShareTriangle k.val l.val ∧ z ∈ region l.val ∧
      ∃ j, 0 < (B l).coord j x ∧ (B l).coord j z = 0 := by
  rcases hw _ k.property i.val i.property with ⟨f, hi, hf, hv⟩ | ⟨u, hut, hni, hf⟩
  · exact (no_support (hB k) i hx hix f hi hf hv).elim
  · let l : {t // t ∈ ts} := ⟨u, hut⟩
    have hcard : k.val.card = l.val.card :=
      (ht _ k.property).2.1.trans (ht _ l.property).2.1.symm
    have hsh := triangle_of_switch (ht _ k.property) i.property hni hf
    exact ⟨l, hsh, across_wall (hB k) (hB l) hcard i hni hf
      (hsep _ k.property _ hut hsh) hk hiz hix⟩

/- A nonempty selected part with a hole must expose an internal
   triangle. The crossing can be localized in any open convex set. -/
lemma local_cross {V : Cell} {ts : List Cell}
    (ht : ∀ t ∈ ts, IsTet V t)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, ShareTriangle t u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))))
    (hw : ∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u)
    (A : Cell → Prop) {O : Set Point} (ho : IsOpen O) (hco : Convex ℝ O)
    {x : Point} (hx : x ∈ convexHull ℝ (V : Set Point)) (hxo : x ∈ O)
    (hxa : ∀ t ∈ ts, A t → x ∉ region t)
    {w : Cell} (hw' : w ∈ ts) (ha : A w) (how : (O ∩ region w).Nonempty) :
    ∃ t ∈ ts, ∃ u ∈ ts, A t ∧ ¬A u ∧ ShareTriangle t u ∧
      (O ∩ region t ∩ region u).Nonempty := by
  classical
  let I := {t // t ∈ ts}
  have : Finite I := ts.finite_toSet
  choose B hB using fun k : I => cell_basis (ht _ k.property)
  let S := {z | ∃ t ∈ ts, A t ∧ z ∈ region t}
  have hS : IsClosed S := closed_cells (fun t _ => closed_region t)
  obtain ⟨p, hpo, hp⟩ := how
  obtain ⟨y, ⟨hyo, hy⟩, hg⟩ := generic_point (fun k : I => k.val) B x
    (ho.inter isOpen_interior) (inner_dense (ht w hw') hp ho hpo)
  have hxs : x ∉ S := by
    rintro ⟨t, h, h', h''⟩
    exact hxa t h h' h''
  have hys : y ∈ S := ⟨w, hw', ha, interior_subset hy⟩
  obtain ⟨s, hs, hs1, hz, hmiss⟩ := first_parameter hS hxs hys
  let z := AffineMap.lineMap x y s
  have hzo : z ∈ O := by
    dsimp [z]
    rw [AffineMap.lineMap_apply_module]
    exact hco hxo hyo (sub_nonneg.mpr hs1) hs.le (sub_add_cancel _ _)
  have hfront (k : I) (ha' : A k.val) (hk : z ∈ region k.val) :
      ∃ i, (B k).coord i x < 0 ∧ (B k).coord i z = 0 := by
    apply first_face (hB k) hs hk
    intro r hr hrs h
    exact hmiss r hr hrs ⟨_, k.property, ha', h⟩
  obtain ⟨t, ht', hat, hzt⟩ := hz
  let k : I := ⟨t, ht'⟩
  obtain ⟨i, hix, hiz⟩ := hfront k hat hzt
  obtain ⟨l, hsh, hl, j, hjx, hjz⟩ := switch_mate ht hsep hw B hB hx k hzt i hix hiz
  refine ⟨t, ht', _, l.property, hat, ?_, hsh, z, ⟨hzo, hzt⟩, hl⟩
  intro hal
  obtain ⟨m, hmx, hmz⟩ := hfront l hal hl
  have he : m = j := hg l m j s hs hmx hmz hjz
  exact hjx.not_ge (he ▸ hmx.le)

lemma near_triangle {V t u v : Cell} (ht : IsTet V t) (hu : IsTet V u) (hv : IsTet V v)
    (hne : t ≠ u) (hvt : ShareTriangle v t)
    (het : region v ∩ region t = convexHull ℝ ((v : Set Point) ∩ (t : Set Point)))
    (heu : region v ∩ region u = convexHull ℝ ((v : Set Point) ∩ (u : Set Point)))
    {z : Point} (hzt : z ∈ region t) (hzu : z ∈ region u) (hzv : z ∈ region v)
    {b : AffineBasis v ℝ Point} (hb : ∀ i, b i = i.val)
    (hr : ∀ i j, b.coord i z = 0 → b.coord j z = 0 → i = j) :
    ShareTriangle t u := by
  classical
  obtain ⟨a, ha, hat⟩ : ∃ a ∈ v, a ∉ t := by
    by_contra! h
    change (v ∩ t).card = 3 at hvt
    rw [Finset.inter_eq_left.mpr h, hv.2.1] at hvt
    contradiction
  have hzt' : z ∈ convexHull ℝ ((v : Set Point) ∩ (t : Set Point)) := het ▸ (show z ∈ region v ∩ region t from ⟨hzv, hzt⟩)
  have hzu' : z ∈ convexHull ℝ ((v : Set Point) ∩ (u : Set Point)) := heu ▸ (show z ∈ region v ∩ region u from ⟨hzv, hzu⟩)
  let i : v := ⟨a, ha⟩
  have hi : b.coord i z = 0 :=
    zero_off_face hb inter_subset_left hzt' (by rw [hb]; exact fun h => hat h.2)
  have hsub : v ∩ t ⊆ t ∩ u := by
    intro p hp
    obtain ⟨hpv, hpt⟩ := mem_inter.mp hp
    refine mem_inter.mpr ⟨hpt, ?_⟩
    by_contra hpu
    let j : v := ⟨p, hpv⟩
    have hj : b.coord j z = 0 :=
      zero_off_face hb inter_subset_left hzu' (by rw [hb]; exact fun h => hpu h.2)
    have he : a = p := congrArg Subtype.val (hr i j hi hj)
    exact hat (he ▸ hpt)
  have hlt : (t ∩ u).card < t.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
    intro h
    exact hne (eq_of_subset_of_card_le (Finset.inter_eq_left.mp h)
      (by rw [ht.2.1, hu.2.1]))
  change (v ∩ t).card = 3 at hvt
  have hle := card_le_card hsub
  rw [ht.2.1] at hlt
  change (t ∩ u).card = 3
  omega

lemma share_symm {t u : Cell} (h : ShareTriangle t u) : ShareTriangle u t := by
  classical
  unfold ShareTriangle at *
  rwa [Finset.inter_comm]

lemma predecessor {V : Cell} {ts : List Cell}
    (ht : ∀ t ∈ ts, IsTet V t)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, ShareTriangle t u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))))
    (hw : ∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u)
    (B : ∀ k : {t // t ∈ ts}, AffineBasis k.val ℝ Point)
    (hB : ∀ k i, B k i = i.val)
    {x z : Point} (hx : x ∈ convexHull ℝ (V : Set Point))
    (hx' : ∀ k i, (B k).coord i x ≠ 0)
    (hr : ∀ k i j, (B k).coord i z = 0 → (B k).coord j z = 0 → i = j)
    (k : {t // t ∈ ts}) (hk : z ∈ region k.val) :
    ∃ l : {t // t ∈ ts}, (l.val = k.val ∨ ShareTriangle l.val k.val) ∧
      z ∈ region l.val ∧
      ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), AffineMap.lineMap x z r ∈ interior (region l.val) := by
  by_cases h : ∀ i, (B k).coord i z = 0 → 0 < (B k).coord i x
  · exact ⟨k, Or.inl rfl, hk, approach_inside (hB k) hk h⟩
  push Not at h
  obtain ⟨i, hiz, hix⟩ := h
  obtain ⟨l, hsh, hl, j, hjx, hjz⟩ := switch_mate ht hsep hw B hB hx k hk i
    (lt_of_le_of_ne hix (hx' k i)) hiz
  refine ⟨l, Or.inr (share_symm hsh), hl, approach_inside (hB l) hl ?_⟩
  intro m hm
  rwa [hr l m j hm hjz]

/- At a generic contact of two non-neighbors the two cells have
   distinct predecessors. A single predecessor would force both
   new cells to have the same three vertices on its crossed face. -/
lemma before_pair {V : Cell} {ts : List Cell}
    (ht : ∀ t ∈ ts, IsTet V t)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, ShareTriangle t u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))))
    (hw : ∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u)
    (B : ∀ k : {t // t ∈ ts}, AffineBasis k.val ℝ Point)
    (hB : ∀ k i, B k i = i.val)
    {x z : Point} (hx : x ∈ convexHull ℝ (V : Set Point))
    (hx' : ∀ k i, (B k).coord i x ≠ 0)
    (hr : ∀ k i j, (B k).coord i z = 0 → (B k).coord j z = 0 → i = j)
    {t u : Cell} (hts : t ∈ ts) (hus : u ∈ ts) (hne : t ≠ u) (hn : ¬ShareTriangle t u)
    (hzt : z ∈ region t) (hzu : z ∈ region u) :
    ∃ v ∈ ts, ∃ w ∈ ts, v ≠ w ∧ ¬ShareTriangle v w ∧
      ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), AffineMap.lineMap x z r ∈ region v ∩ region w := by
  obtain ⟨⟨v, hvs⟩, ht', hzv, hv⟩ :=
    predecessor ht hsep hw B hB hx hx' hr ⟨t, hts⟩ hzt
  obtain ⟨⟨w, hws⟩, hu', hzw, hw'⟩ :=
    predecessor ht hsep hw B hB hx hx' hr ⟨u, hus⟩ hzu
  change v = t ∨ ShareTriangle v t at ht'
  change w = u ∨ ShareTriangle w u at hu'
  have hvw : v ≠ w := by
    rintro rfl
    rcases ht' with rfl | ht'
    · exact hu'.elim hne hn
    rcases hu' with rfl | hu'
    · exact hn (share_symm ht')
    exact hn (near_triangle (ht t hts) (ht u hus) (ht v hvs) hne ht'
      (separate_cells (ht v hvs) (hsep v hvs t hts ht'))
      (separate_cells (ht v hvs) (hsep v hvs u hus hu')) hzt hzu hzv
      (hB ⟨v, hvs⟩) (hr ⟨v, hvs⟩))
  refine ⟨v, hvs, w, hws, hvw, ?_, ?_⟩
  · intro he
    obtain ⟨r, hv', hw''⟩ := (hv.and hw').exists
    exact inner_exclusive (ht v hvs) (ht w hws) hvw
      (separate_cells (ht v hvs) (hsep v hvs w hws he)) hv' (interior_subset hw'')
  · exact (hv.and hw').mono fun _ h => ⟨interior_subset h.1, interior_subset h.2⟩

lemma no_double {V : Cell} {ts : List Cell}
    (ht : ∀ t ∈ ts, IsTet V t)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, ShareTriangle t u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))))
    (hw : ∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u)
    (hn : (∃ a ∈ ts, ∃ x ∈ region a, ∀ u ∈ ts, x ∈ region u → u = a))
    {t u : Cell} (hts : t ∈ ts) (hus : u ∈ ts) (hne : t ≠ u)
    {p : Point} (hp : p ∈ interior (region t)) (hp' : p ∈ interior (region u)) :
    False := by
  classical
  by_cases htu : ShareTriangle t u
  · exact inner_exclusive (ht t hts) (ht u hus) hne
      (separate_cells (ht t hts) (hsep t hts u hus htu)) hp (interior_subset hp')
  let I := {t // t ∈ ts}
  have : Finite I := ts.finite_toSet
  choose B hB using fun k : I => cell_basis (ht _ k.property)
  let S := {z | ∃ v ∈ ts, True ∧
    ∃ w ∈ ts, (v ≠ w ∧ ¬ShareTriangle v w) ∧ z ∈ region v ∩ region w}
  have hS : IsClosed S := by
    apply closed_cells (P := fun _ => True)
      (S := fun v => {z | ∃ w ∈ ts,
        (v ≠ w ∧ ¬ShareTriangle v w) ∧ z ∈ region v ∩ region w})
    intro v _
    exact closed_cells (P := fun w => v ≠ w ∧ ¬ShareTriangle v w)
      (S := fun w => region v ∩ region w) (fun w _ => (closed_region v).inter (closed_region w))
  obtain ⟨a, ha, d, hd, hd'⟩ := hn
  have hds : d ∈ Sᶜ := by
    rintro ⟨v, hv, _, w, hw', ⟨hne', _⟩, hdv, hdw⟩
    exact hne' ((hd' v hv hdv).trans (hd' w hw' hdw).symm)
  obtain ⟨x, ⟨hxs, hxa⟩, hx'⟩ := point_off_walls (fun k : I => k.val) B
    (hS.isOpen_compl.inter isOpen_interior) (inner_dense (ht _ ha) hd hS.isOpen_compl hds)
  have hx : x ∈ convexHull ℝ (V : Set Point) :=
    convexHull_mono (coe_subset.mpr (ht _ ha).1) (interior_subset hxa)
  obtain ⟨y, ⟨hyt, hyu⟩, hg⟩ := regular_ray (fun k : I => k.val) B x
    (isOpen_interior.inter isOpen_interior)
    (show (interior (region t) ∩ interior (region u)).Nonempty from ⟨p, hp, hp'⟩)
  have hys : y ∈ S := ⟨t, hts, trivial, u, hus, ⟨hne, htu⟩,
    interior_subset hyt, interior_subset hyu⟩
  obtain ⟨s, hs, _, ⟨v, hv, _, w, hw', ⟨hne', hvw⟩, hzv, hzw⟩, hmiss⟩ :=
    first_parameter hS hxs hys
  obtain ⟨v', hv', w', hw'', hne'', hvw', hev⟩ := before_pair ht hsep hw B hB hx hx'
    (fun k i j => hg k i j s hs (hx' k i)) hv hw' hne' hvw hzv hzw
  obtain ⟨r, hr, hr'⟩ := (hev.and (show ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1
    from Ioo_mem_nhdsLT zero_lt_one)).exists
  apply hmiss (r * s) (mul_nonneg hr'.1.le hs.le) (mul_lt_of_lt_one_left hs hr'.2)
  rw [← AffineMap.lineMap_lineMap_right]
  exact ⟨v', hv', trivial, w', hw'', ⟨hne'', hvw'⟩, hr⟩

lemma incident_ball (ts : List Cell) (z : Point) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ ts, ∀ p ∈ Metric.ball z ε, p ∈ region w → z ∈ region w := by
  let S := {p | ∃ w ∈ ts, z ∉ region w ∧ p ∈ region w}
  have hS : IsClosed S := closed_cells (fun w _ => closed_region w)
  have hz : z ∈ Sᶜ := by rintro ⟨_, _, h, h'⟩; exact h h'
  obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.mp hS.isOpen_compl z hz
  exact ⟨ε, hε, fun w hw p hp hpw => by
    by_contra hn
    exact hε' hp ⟨w, hw, hn, hpw⟩⟩

lemma cross_near {V : Cell} {ts : List Cell}
    (ht : ∀ t ∈ ts, IsTet V t)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, ShareTriangle t u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))))
    (hw : ∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u)
    (hn : (∃ a ∈ ts, ∃ x ∈ region a, ∀ u ∈ ts, x ∈ region u → u = a))
    (A : Cell → Prop) {t u : Cell} (hts : t ∈ ts) (hus : u ∈ ts)
    (hat : A t) (hau : ¬A u) {z : Point} (hzt : z ∈ region t) (hzu : z ∈ region u) :
    ∃ v ∈ ts, ∃ w ∈ ts, A v ∧ ¬ A w ∧ ShareTriangle v w ∧
      z ∈ region v ∩ region w := by
  obtain ⟨ε, hε, he⟩ := incident_ball ts z
  have hz := Metric.mem_ball_self hε (x := z)
  obtain ⟨x, hxo, hxu⟩ := inner_dense (ht u hus) hzu Metric.isOpen_ball hz
  have hx : x ∈ convexHull ℝ (V : Set Point) :=
    convexHull_mono (coe_subset.mpr (ht _ hus).1) (interior_subset hxu)
  have hxa (w : Cell) (hw' : w ∈ ts) (haw : A w) (hxw : x ∈ region w) : False := by
    have hne : w ≠ u := by rintro rfl; exact hau haw
    obtain ⟨p, hpu, hpw⟩ := inner_dense (ht _ hw') hxw isOpen_interior hxu
    exact no_double ht hsep hw hn hw' hus hne hpw hpu
  obtain ⟨v, hv, w, hw', hav, haw, hsh, p, ⟨hpo, hpv⟩, hpw⟩ :=
    local_cross ht hsep hw A Metric.isOpen_ball (convex_ball _ _) hx hxo hxa
      hts hat ⟨z, hz, hzt⟩
  exact ⟨v, hv, w, hw', hav, haw, hsh, he _ hv _ hpo hpv, he _ hw' _ hpo hpw⟩

lemma compatible_local {V : Cell} {ts : List Cell}
    (ht : ∀ t ∈ ts, IsTet V t)
    (hsep : ∀ t ∈ ts, ∀ u ∈ ts, ShareTriangle t u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t))))
    (hw : ∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u)
    (hn : (∃ a ∈ ts, ∃ x ∈ region a, ∀ u ∈ ts, x ∈ region u → u = a))
    {t u : Cell} (hts : t ∈ ts) (hus : u ∈ ts) :
    region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point)) := by
  classical
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro z ⟨hzt, hzu⟩
  obtain ⟨b, hb⟩ := cell_basis (ht _ hts)
  apply face_of_zero hb hzt
  intro i hi
  refine ⟨by rw [hb]; exact i.property, ?_⟩
  by_contra hni
  let A := fun w : Cell => z ∉ region (w.erase (b i))
  have hat : A t := by
    intro h
    exact hi (zero_off_face hb (coe_subset.mpr (erase_subset (b i) t))
      h (by simp))
  have hau : ¬ A u := by
    dsimp [A]
    rw [Finset.erase_eq_of_notMem hni]
    exact not_not.mpr hzu
  obtain ⟨v, hv, w, hw', hav, haw, hsh, hz⟩ :=
    cross_near ht hsep hw hn A hts hus hat hau hzt hzu
  have hz' : z ∈ region (v ∩ w) := by
    rw [region, Finset.coe_inter, ← separate_cells (ht v hv) (hsep _ hv _ hw' hsh)]
    exact hz
  have he := (ht w hw').2.2.convexHull_inter (t₁ := v ∩ w) Finset.inter_subset_right
    (erase_subset (b i) w)
  have hh : z ∈ convexHull ℝ ((↑(v ∩ w) : Set Point) ∩ ↑(w.erase (b i))) := by
    rw [he]
    exact ⟨hz', not_not.mp haw⟩
  apply hav
  refine convexHull_mono ?_ hh
  rintro p ⟨hp, hp'⟩
  exact mem_erase.mpr ⟨(mem_erase.mp hp').1, (mem_inter.mp hp).1⟩

/- Only one singly covered point is required. The remaining separation
   tests apply solely to pairs with three common vertices. -/
theorem mesh_iff_local {V : Cell} {ts : List Cell} :
    IsTetrahedralization V ts ∧ ts ≠ [] ↔
    (∀ t ∈ ts, IsTet V t) ∧
    (∀ t ∈ ts, ∀ u ∈ ts, ShareTriangle t u →
      (∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
        (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t)))) ∧
    (∀ t ∈ ts, ∀ a ∈ t,
      (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ t, p ≠ a → f p = 0) ∧
        ∀ v ∈ V, 0 ≤ f v) ∨
      ∃ u ∈ ts, a ∉ u ∧ ∀ p ∈ t, p ≠ a → p ∈ u) ∧
    (∃ a ∈ ts, ∃ x ∈ region a, ∀ u ∈ ts, x ∈ region u → u = a) := by
  classical
  constructor
  · rintro ⟨hm, hne⟩
    obtain ⟨ht, hsep, hw⟩ := (mesh_iff_walls hne).mp hm
    obtain ⟨a, ha⟩ := exists_mem_of_ne_nil ts hne
    obtain ⟨x, hx⟩ := inner_nonempty (ht a ha)
    refine ⟨ht, ?_, hw, a, ha, x, interior_subset hx, ?_⟩
    · intro t hts u hus h
      apply hsep t hts u hus
      rintro rfl
      change (t ∩ t).card = 3 at h
      rw [Finset.inter_self, (ht t hts).2.1] at h
      contradiction
    · intro u hu hxu
      by_contra hne'
      exact inner_exclusive (ht _ ha) (ht _ hu) (Ne.symm hne')
        (hm.2.2 a ha u hu (Ne.symm hne')) hx hxu
  · rintro ⟨ht, hsep, hw, hn⟩
    obtain ⟨a, ha, y, hy, _⟩ := id hn
    refine ⟨⟨ht, ?_, fun _ h _ k _ => compatible_local ht hsep hw hn h k⟩, ?_⟩
    · intro x
      constructor
      · intro hx
        by_contra! h
        obtain ⟨_, _, _, _, _, hfalse, _⟩ :=
          local_cross ht hsep hw (fun _ => True) isOpen_univ (convex_univ) hx (mem_univ _)
            (fun t hts _ => h t hts) ha trivial ⟨y, mem_univ _, hy⟩
        exact hfalse trivial
      · rintro ⟨t, hts, hx⟩
        exact convexHull_mono (coe_subset.mpr (ht t hts).1) hx
    · rintro rfl
      simp at ha

/- Every face star is connected by shared triangles through that point,
   including when the point lies on a flat facet of the hull. -/
theorem star_cut {V : Cell} {ts : List Cell} (hm : IsTetrahedralization V ts)
    (A : Cell → Prop) {t u : Cell} (hts : t ∈ ts) (hus : u ∈ ts)
    (hat : A t) (hau : ¬A u) {z : Point} (hzt : z ∈ region t) (hzu : z ∈ region u) :
    ∃ v ∈ ts, ∃ w ∈ ts, A v ∧ ¬ A w ∧ ShareTriangle v w ∧
      z ∈ region v ∩ region w := by
  have he : ts ≠ [] := by rintro rfl; simp at hts
  obtain ⟨ht, hsep, hw, hn⟩ := mesh_iff_local.mp ⟨hm, he⟩
  exact cross_near ht hsep hw hn A hts hus hat hau hzt hzu

/-! ### Permutations, path concatenation and a two-block criterion -/

lemma mesh_perm {V : Cell} {L M : List Cell} (h : L.Perm M)
    (hm : IsTetrahedralization V L) : IsTetrahedralization V M := by
  refine ⟨fun t ht => hm.1 t (h.mem_iff.mpr ht), ?_,
    fun t ht u hu => hm.2.2 t (h.mem_iff.mpr ht) u (h.mem_iff.mpr hu)⟩
  intro x
  rw [hm.2.1 x]
  exact ⟨by rintro ⟨t, h', h''⟩; exact ⟨t, h.mem_iff.mp h', h''⟩,
    by rintro ⟨t, h', h''⟩; exact ⟨t, h.mem_iff.mpr h', h''⟩⟩

-- uses note #3315097
lemma path_splice (as bs : List Cell) (t u : Cell)
    (ha : (as ++ [t]).IsChain ShareTriangle)
    (hb : (u :: bs).IsChain ShareTriangle)
    (h : ShareTriangle t u) :
    (as ++ t :: u :: bs).IsChain ShareTriangle := by
  simpa [List.IsChain, h] using List.IsChain.append ha hb

lemma join_ends {A B : List Cell} {t u : Cell}
    (ha : ∃ l, (t :: l).Perm A ∧ (t :: l).IsChain ShareTriangle)
    (hb : ∃ l, (u :: l).Perm B ∧ (u :: l).IsChain ShareTriangle)
    (h : ShareTriangle t u) :
    ∃ L : List Cell, L.Perm (A ++ B) ∧ L.IsChain ShareTriangle := by
  obtain ⟨a, hpa, hca⟩ := ha
  obtain ⟨b, hpb, hcb⟩ := hb
  have hpr := ((List.reverse_perm _).trans hpa).append hpb
  have hr : (t :: a).reverse.IsChain ShareTriangle :=
    List.isChain_reverse.mpr (hca.imp fun _ _ e => share_symm e)
  rw [List.reverse_cons] at hr hpr
  rw [List.append_assoc, List.singleton_append] at hpr
  exact ⟨_, hpr, path_splice _ _ _ _ hr hcb h⟩

lemma split_edge {V : Cell} {A B : List Cell} (hm : IsTetrahedralization V (A ++ B))
    (hd : (A ++ B).Nodup) (ha : A ≠ []) (hb : B ≠ []) :
    ∃ t ∈ A, ∃ u ∈ B, ShareTriangle t u := by
  obtain ⟨u, hu⟩ := exists_mem_of_ne_nil B hb
  have ho : u ∉ A := fun h => hd.disjoint h hu
  obtain ⟨t, ht, v, hv, hv', e⟩ := mesh_dual_cut hm ha
    (fun _ h => mem_append.mpr (Or.inl h))
    ⟨u, mem_append.mpr (Or.inr hu), ho⟩
  exact ⟨t, ht, v, (mem_append.mp hv).resolve_left hv', e⟩

theorem two_blocks {V : Cell} {A B : List Cell}
    (hm : IsTetrahedralization V (A ++ B)) (hd : (A ++ B).Nodup)
    (ha : A ≠ []) (hb : B ≠ [])
    (hs : ∀ t ∈ A, ∀ u ∈ B, ShareTriangle t u →
      (∃ l, (t :: l).Perm A ∧ (t :: l).IsChain ShareTriangle) ∧
      (∃ l, (u :: l).Perm B ∧ (u :: l).IsChain ShareTriangle)) :
    ∃ L : List Cell, L.Perm (A ++ B) ∧ L.IsChain ShareTriangle := by
  obtain ⟨t, ht, u, hu, h⟩ := split_edge hm hd ha hb
  obtain ⟨ht', hu'⟩ := hs t ht u hu h
  exact join_ends ht' hu' h

/-! ### Replacing a vertex in a tetrahedron -/

lemma some_tet {V : Cell} (hv : IsVertexSet V) : ∃ t, IsTet V t := by
  obtain ⟨s, hs, b, hb⟩ := AffineBasis.exists_affine_subbasis hv.1
  have hf : s.Finite := V.finite_toSet.subset hs
  let t := hf.toFinset
  have he : (t : Set Point) = s := hf.coe_toFinset
  have ha : AffineIndependent ℝ (fun i : t => i.val) := by
    change AffineIndependent ℝ (fun i : (t : Set Point) => i.val)
    rw [he]
    exact hb ▸ b.ind
  have ht : affineSpan ℝ (range (fun i : t => i.val)) = ⊤ := by
    rw [vertex_range, he, ← show range b = s by rw [hb]; exact Subtype.range_val]
    exact b.tot
  have hc := ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp ht
  rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hc
  exact ⟨t, coe_subset.mp (he ▸ hs), hc, ha⟩

lemma replace_tet_of_ne {V t : Cell} (ht : IsTet V t) {q : Point} (hq : q ∉ t)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {i : t} (hi : b.coord i q ≠ 0) :
    IsTet (insert q t) (insert q (t.erase i.val)) := by
  have hx : q ∉ affineSpan ℝ (b '' {x | x ≠ i}) := by
    intro h
    have hn : EqOn (b.coord i) (0 : Point →ᵃ[ℝ] ℝ) (b '' {x | x ≠ i}) := by
      rintro y ⟨j, hj, rfl⟩
      exact b.coord_apply_ne (Ne.symm hj)
    exact hi (AffineMap.eqOn_affineSpan hn h)
  have ha := (b.ind.affineIndependent_update_of_notMem_affineSpan hx).range
  have he : range (Function.update b i q) = (↑(insert q (t.erase i.val)) : Set Point) := by
    ext x
    rw [Finset.mem_coe, mem_insert, mem_erase]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases h : j = i
      · exact Or.inl (by rw [h, Function.update_self])
      · rw [Function.update_of_ne h, hb]
        exact Or.inr ⟨fun e => h (Subtype.ext e), j.property⟩
    · rintro (rfl | ⟨hx, hx'⟩)
      · exact ⟨i, Function.update_self _ _ _⟩
      · let j : t := ⟨x, hx'⟩
        have hji : j ≠ i := fun e => hx (congrArg Subtype.val e)
        exact ⟨j, by rw [Function.update_of_ne hji, hb]⟩
  rw [he] at ha
  refine ⟨Finset.insert_subset_insert q (erase_subset _ _), ?_, ha⟩
  rw [Finset.card_insert_of_notMem (fun h => hq ((mem_erase.mp h).2)),
    card_erase_of_mem i.property, ht.2.1]

lemma replace_tet {V t : Cell} (ht : IsTet V t) {q : Point} (hq : q ∉ t)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {i : t} (hi : 0 < b.coord i q) :
    IsTet (insert q t) (insert q (t.erase i.val)) :=
  replace_tet_of_ne ht hq hb hi.ne'

lemma replace_share {V t : Cell} (ht : IsTet V t) {q : Point} (hq : q ∉ t)
    {i j : t} (hij : i ≠ j) :
    ShareTriangle (insert q (t.erase i.val)) (insert q (t.erase j.val)) := by
  have hn : i.val ≠ j.val := fun e => hij (Subtype.ext e)
  have he : insert q (t.erase i.val) ∩ insert q (t.erase j.val) =
      insert q ((t.erase i.val).erase j.val) := by
    ext p
    simp only [mem_inter, mem_insert, mem_erase]
    tauto
  unfold ShareTriangle
  rw [he, Finset.card_insert_of_notMem (fun h =>
    hq ((mem_erase.mp (mem_erase.mp h).2).2)),
    card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hn, j.property⟩),
    card_erase_of_mem i.property, ht.2.1]

/- The form separates the two exchanged cells when both coordinates
   are positive. If the second is nonpositive it supports the hull. -/
lemma circuit_form {t : Cell} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (q : Point) {i j : t} (hij : i ≠ j) :
    ∃ f : Point →ᵃ[ℝ] ℝ, f q = 0 ∧ f i.val = -b.coord j q ∧
      f j.val = b.coord i q ∧ ∀ p ∈ t, p ≠ i.val → p ≠ j.val → f p = 0 := by
  let f := b.coord i q • b.coord j - b.coord j q • b.coord i
  have hf (x : Point) : f x = b.coord i q * b.coord j x - b.coord j q * b.coord i x := rfl
  refine ⟨f, by rw [hf, mul_comm, sub_self], ?_, ?_, ?_⟩
  · rw [hf, ← hb i, b.coord_apply_ne (Ne.symm hij), b.coord_apply_eq, mul_zero, mul_one, zero_sub]
  · rw [hf, ← hb j, b.coord_apply_eq, b.coord_apply_ne hij, mul_one, mul_zero, sub_zero]
  · intro p hp hpi hpj
    let k : t := ⟨p, hp⟩
    have hik : i ≠ k := fun h => hpi (congrArg Subtype.val h.symm)
    have hjk : j ≠ k := fun h => hpj (congrArg Subtype.val h.symm)
    have hk : b k = p := hb k
    rw [hf, ← hk, b.coord_apply_ne hjk, b.coord_apply_ne hik, mul_zero, mul_zero, sub_zero]

lemma circuit_sep {t : Cell} {q : Point} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {i j : t} (hi : 0 < b.coord i q) (hj : 0 < b.coord j q) (hij : i ≠ j) :
    ∃ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ insert q (t.erase i.val),
      0 ≤ f p ∧ (f p = 0 → p ∈ insert q (t.erase j.val))) ∧
    ∀ p ∈ insert q (t.erase j.val), f p ≤ 0 ∧ (f p = 0 → p ∈ insert q (t.erase i.val)) := by
  obtain ⟨f, hq, hfi, hfj, hf⟩ := circuit_form hb q hij
  refine ⟨f, ?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact ⟨hq.ge, fun _ => mem_insert_self _ _⟩
    obtain ⟨hpi, hpt⟩ := mem_erase.mp h
    by_cases h : p = j.val
    · rw [h, hfj]
      exact ⟨hi.le, fun e => (hi.ne' e).elim⟩
    exact ⟨(hf p hpt hpi h).ge, fun _ =>
      mem_insert_of_mem (mem_erase.mpr ⟨h, hpt⟩)⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact ⟨hq.le, fun _ => mem_insert_self _ _⟩
    obtain ⟨hpj, hpt⟩ := mem_erase.mp h
    by_cases h : p = i.val
    · rw [h, hfi]
      exact ⟨(neg_neg_of_pos hj).le, fun e => ((neg_neg_of_pos hj).ne e).elim⟩
    exact ⟨(hf p hpt h hpj).le, fun _ =>
      mem_insert_of_mem (mem_erase.mpr ⟨h, hpt⟩)⟩

lemma circuit_walls {t : Cell} {q : Point} (hq : q ∉ t)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {i : t} (hi : 0 < b.coord i q) {a : Point} (ha : a ∈ insert q (t.erase i.val)) :
    (∃ f : Point →ᵃ[ℝ] ℝ, 0 < f a ∧ (∀ p ∈ insert q (t.erase i.val), p ≠ a → f p = 0) ∧
      ∀ v ∈ insert q t, 0 ≤ f v) ∨
    ∃ j : t, 0 < b.coord j q ∧ a ∉ insert q (t.erase j.val) ∧
      ∀ p ∈ insert q (t.erase i.val), p ≠ a → p ∈ insert q (t.erase j.val) := by
  rcases mem_insert.mp ha with rfl | ha'
  · left
    refine ⟨b.coord i, hi, ?_, ?_⟩
    · intro p hp hpq
      obtain ⟨hpi, hpt⟩ := mem_erase.mp ((mem_insert.mp hp).resolve_left hpq)
      let k : t := ⟨p, hpt⟩
      have hik : i ≠ k := fun h => hpi (congrArg Subtype.val h.symm)
      exact (congrArg (b.coord i) (hb k).symm).trans (b.coord_apply_ne hik)
    · intro p hp
      rcases mem_insert.mp hp with rfl | h
      · exact hi.le
      exact (cell_coords hb).mp (subset_convexHull ℝ _ h) i
  obtain ⟨hai, hat⟩ := mem_erase.mp ha'
  let j : t := ⟨a, hat⟩
  have haj : a = j.val := rfl
  by_cases hj : 0 < b.coord j q
  · right
    refine ⟨j, hj, ?_, ?_⟩
    · intro h
      rcases mem_insert.mp h with h | h
      · exact hq (h ▸ hat)
      exact (mem_erase.mp h).1 haj
    · intro p hp hpa
      rcases mem_insert.mp hp with rfl | h
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_erase.mpr ⟨hpa, (mem_erase.mp h).2⟩)
  left
  have hij : i ≠ j := fun e => hai (congrArg Subtype.val e.symm)
  obtain ⟨f, hfq, hfi, hfj, hf⟩ := circuit_form hb q hij
  refine ⟨f, hfj.symm ▸ hi, ?_, ?_⟩
  · intro p hp hpa
    rcases mem_insert.mp hp with rfl | h
    · exact hfq
    exact hf p (mem_erase.mp h).2 (mem_erase.mp h).1 hpa
  · intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact hfq.ge
    by_cases hpi : p = i.val
    · rw [hpi, hfi]
      exact neg_nonneg.mpr (not_lt.mp hj)
    by_cases hpj : p = j.val
    · rw [hpj, hfj]
      exact hi.le
    exact (hf p h hpi hpj).ge

lemma clique_path {L : List Cell} (hd : L.Nodup)
    (h : ∀ t ∈ L, ∀ u ∈ L, t ≠ u → ShareTriangle t u) : L.IsChain ShareTriangle := by
  apply List.Pairwise.isChain
  exact List.Pairwise.imp_of_mem (fun ht hu => h _ ht _ hu) hd

/- A five-point move valid with zero coordinates too. Only *positive*
   coordinates generate output cells. Every permutation is a path. -/
lemma circuit_mesh {V t : Cell} (ht : IsTet V t) {q : Point} (hq : q ∉ t)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val) :
    ∃ L : List Cell, IsTetrahedralization (insert q t) L ∧ L ≠ [] ∧ L.Nodup ∧
      (∀ u, u ∈ L ↔ ∃ i : t, 0 < b.coord i q ∧ insert q (t.erase i.val) = u) ∧
      ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ShareTriangle u v := by
  let I := Finset.univ.filter fun i : t => 0 < b.coord i q
  let T := I.image fun i => insert q (t.erase i.val)
  let L := T.toList
  have hm (u : Cell) : u ∈ L ↔ ∃ i : t, 0 < b.coord i q ∧ insert q (t.erase i.val) = u := by
    simp [L, T, I]
  have hn : L ≠ [] := by
    obtain ⟨i, hi⟩ : ∃ i : t, 0 < b.coord i q := by
      by_contra! h
      have hz := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      rw [b.sum_coord_apply_eq_one q] at hz
      exact one_pos.not_ge hz
    have hx := (hm _).mpr ⟨i, hi, rfl⟩
    intro e
    rw [e] at hx
    simp at hx
  refine ⟨L, ?_, hn, T.nodup_toList, hm, ?_⟩
  · refine mesh_of_walls hn ?_ ?_ ?_
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := (hm _).mp hu
      exact replace_tet ht hq hb hi
    · intro u hu v hv hne
      obtain ⟨i, hi, rfl⟩ := (hm _).mp hu
      obtain ⟨j, hj, rfl⟩ := (hm _).mp hv
      exact circuit_sep hb hi hj (by rintro rfl; exact hne rfl)
    · intro u hu a ha
      obtain ⟨i, hi, rfl⟩ := (hm _).mp hu
      rcases circuit_walls hq hb hi ha with h | ⟨j, hj, hn', hf⟩
      · exact Or.inl h
      exact Or.inr ⟨_, (hm _).mpr ⟨j, hj, rfl⟩, hn', hf⟩
  · intro u hu v hv hne
    obtain ⟨i, _, rfl⟩ := (hm _).mp hu
    obtain ⟨j, _, rfl⟩ := (hm _).mp hv
    exact replace_share ht hq (by rintro rfl; exact hne rfl)

/-! ### Removal and restoration of triangular caps, including coplanar inputs -/

lemma vertex_in_face {V F : Cell} (hv : IsVertexSet V) (hf : F ⊆ V)
    {y : Point} (hy : y ∈ V) (hyf : y ∈ region F) : y ∈ F := by
  by_contra hn
  apply hv.2 y hy
  refine convexHull_mono ?_ hyf
  intro z hz
  exact ⟨hf hz, by rintro (rfl : z = y); exact hn hz⟩

lemma vertex_subset {V W : Cell} (hv : IsVertexSet V) (hw : W ⊆ V)
    (h : affineSpan ℝ (W : Set Point) = ⊤) : IsVertexSet W := by
  refine ⟨h, ?_⟩
  intro y hy hy'
  apply hv.2 y (hw hy)
  refine convexHull_mono ?_ hy'
  exact fun _ hp => ⟨hw hp.1, hp.2⟩

lemma extend_ray {Q : AffineSubspace ℝ Point} {x y : Point}
    (hx : x ∈ Q) {s : ℝ} (hs : 0 < s) (hz : AffineMap.lineMap x y s ∈ Q) :
    y ∈ Q := by
  have h : AffineMap.lineMap x (AffineMap.lineMap x y s) s⁻¹ ∈ Q := by
    rw [AffineMap.lineMap_apply]
    exact Q.smul_vsub_vadd_mem _ hz hx hx
  rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ hs.ne'] at h
  simpa using h

/- A triangular cap is detected by rays to the old sites, with no
   assumptions on which of them are coplanar. -/
lemma cap_vertices {W F : Cell} {q : Point} (hv : IsVertexSet (insert q W))
    (hW : 4 ≤ W.card) (hf : F ⊆ W) (h3 : F.card ≤ 3)
    (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F) :
    IsTet (insert q W) (insert q F) ∧ IsVertexSet W := by
  have hs : insert q F ⊆ insert q W := Finset.insert_subset_insert _ hf
  have hspan : affineSpan ℝ (↑(insert q F) : Set Point) = ⊤ := by
    apply top_unique
    rw [← hv.1]
    apply affineSpan_le.mpr
    intro y hy
    have hq := subset_affineSpan ℝ (↑(insert q F) : Set Point)
      (show q ∈ (↑(insert q F) : Set Point) from mem_insert_self _ _)
    rcases mem_insert.mp hy with rfl | h
    · exact hq
    obtain ⟨r, hr', hz⟩ := hr _ h
    exact extend_ray hq hr'.1 (convexHull_subset_affineSpan _
      (convexHull_mono (coe_subset.mpr (Finset.subset_insert q F)) hz))
  have ht := vertex_subset hv hs hspan
  have hc : (insert q F).card = 4 := by
    have h := vertex_count ht
    have h' := Finset.card_insert_le q F
    omega
  have hh := (base_case _ ht hc).1 _ (List.mem_singleton.mpr rfl)
  refine ⟨⟨hs, hh.2⟩, vertex_subset hv (Finset.subset_insert _ _) ?_⟩
  obtain ⟨y, hy, hny⟩ : ∃ y ∈ W, y ∉ F := by
    by_contra! h
    have hle := card_le_card (show W ⊆ F from h)
    omega
  obtain ⟨r, hr', hz⟩ := hr _ hy
  have hlt : r < 1 := lt_of_le_of_ne hr'.2 (by
    intro e
    rw [e] at hz
    exact hny (vertex_in_face hv (hf.trans (Finset.subset_insert _ _))
      (mem_insert_of_mem hy) (by simpa using hz)))
  have hq : q ∈ affineSpan ℝ (W : Set Point) := by
    refine extend_ray (subset_affineSpan ℝ (W : Set Point) hy) (sub_pos.mpr hlt) ?_
    have he : AffineMap.lineMap y q (1 - r) = AffineMap.lineMap q y r := by
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, sub_sub_cancel, add_comm]
    rw [he]
    exact convexHull_subset_affineSpan _ (convexHull_mono (coe_subset.mpr hf) hz)
  apply top_unique
  rw [← hv.1, affineSpan_le, Finset.coe_insert]
  exact Set.insert_subset_iff.mpr ⟨hq, subset_affineSpan ℝ _⟩

lemma ray_guard {W F : Cell} {q : Point} (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    (f : Point →ᵃ[ℝ] ℝ) (hn : f q ≤ 0) (hf : ∀ v ∈ F, 0 ≤ f v)
    {y : Point} (hy : y ∈ W) :
    0 ≤ f y ∧ (f q < 0 → f y = 0 → y ∈ region F) := by
  obtain ⟨r, ⟨hpos, hle⟩, hz⟩ := hr y hy
  have h := affine_nonneg_hull (F := (F : Set Point)) f hf hz
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at h
  refine ⟨?_, ?_⟩
  · by_contra! h'
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hn)
      (mul_neg_of_pos_of_neg hpos h')).not_ge h
  · intro hq hy'
    have e : r = 1 := by
      by_contra he
      rw [hy', mul_zero, add_zero] at h
      exact (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne hle he)) hq).not_ge h
    simpa [e] using hz

lemma on_zero_face {t : Cell} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {x : Point} (hx : x ∈ region t) (f : Point →ᵃ[ℝ] ℝ) (ht : ∀ p ∈ t, 0 ≤ f p)
    (hfx : f x = 0) {i : t} (hi : b.coord i x ≠ 0) : f (b i) = 0 := by
  have hn : 0 ≤ f (b i) := ht _ (by rw [hb]; exact i.property)
  let g := f - f (b i) • b.coord i
  have hg (p : Point) : g p = f p - f (b i) * b.coord i p := rfl
  have h : 0 ≤ g x := by
    refine affine_nonneg_hull g ?_ hx
    intro p hp
    let j : t := ⟨p, hp⟩
    have hj : b j = p := hb j
    rw [hg, ← hj]
    by_cases e : i = j
    · rw [e, b.coord_apply_eq, mul_one, sub_self]
    rw [b.coord_apply_ne e, mul_zero, sub_zero, hj]
    exact ht p hp
  rw [hg, hfx, sub_nonneg] at h
  exact le_antisymm (nonpos_of_mul_nonpos_left h
    (lt_of_le_of_ne ((cell_coords hb).mp hx i) (Ne.symm hi))) hn

lemma cap_owner {W F : Cell} {q : Point} {ts : List Cell}
    (hv : IsVertexSet (insert q W)) (hq : q ∉ W) (hf : F ⊆ W)
    (ht : IsTet (insert q W) (insert q F)) (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    (hm : IsTetrahedralization W ts) :
    ∃ t ∈ ts, F ⊆ t := by
  obtain ⟨b, hb⟩ := cell_basis ht
  let i : ↥(insert q F) := ⟨q, mem_insert_self _ _⟩
  let f := - b.coord i
  have hfi : f q = -1 := by
    change - b.coord i i.val = -1
    rw [← hb i, b.coord_apply_eq]
  have hn : f q < 0 := hfi.trans_lt (by norm_num)
  have hf0 (p : Point) (hp : p ∈ F) : f p = 0 := by
    let j : ↥(insert q F) := ⟨p, mem_insert_of_mem hp⟩
    have hij : i ≠ j := by
      intro h
      have e : q = p := congrArg Subtype.val h
      exact hq (e ▸ hf hp)
    change - b.coord i j.val = 0
    rw [← hb j, b.coord_apply_ne hij, neg_zero]
  let I := Finset.univ.erase i
  have hI : I.Nonempty := by
    apply card_pos.mp
    change 0 < (Finset.univ.erase i).card
    rw [card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_coe, ht.2.1]
    decide
  obtain ⟨z, hz, hp, hz0⟩ := center_of_face hb I hI
  have hzi := hz0 i (Finset.notMem_erase _ _)
  have hzf : z ∈ region F := by
    apply face_of_zero hb hz
    intro j hj
    rw [hb]
    rcases mem_insert.mp j.property with e | h
    · exact (hj ((show j = i from Subtype.ext e) ▸ hzi)).elim
    exact h
  have hzw : z ∈ region W := convexHull_mono (coe_subset.mpr hf) hzf
  obtain ⟨t, hts, hzt⟩ := (hm.2.1 z).mp hzw
  have htw := (hm.1 t hts).1
  obtain ⟨c, hc⟩ := cell_basis (hm.1 t hts)
  have hr' (y : Point) (hy : y ∈ t) :=
    ray_guard hr f hn.le (fun p hp' => (hf0 p hp').ge) (htw hy)
  have hzt' : z ∈ convexHull ℝ ((↑(insert q F) : Set Point) ∩ (t : Set Point)) := by
    apply face_of_zero hc hzt
    intro j hj
    have htj : c j ∈ t := by rw [hc]; exact j.property
    have hz' : f z = 0 := by change - b.coord i z = 0; rw [hzi, neg_zero]
    have hj0 := on_zero_face hc hzt f (fun p h => (hr' p h).1) hz' hj
    have hfj := vertex_in_face hv (hf.trans (Finset.subset_insert _ _))
      (mem_insert_of_mem (htw htj)) ((hr' _ htj).2 hn hj0)
    exact ⟨mem_insert_of_mem hfj, htj⟩
  refine ⟨t, hts, ?_⟩
  intro p hpf
  let j : ↥(insert q F) := ⟨p, mem_insert_of_mem hpf⟩
  have hji : j ≠ i := by
    intro h
    have e : p = q := congrArg Subtype.val h
    exact hq (e ▸ hf hpf)
  have hpos := hp j (mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
  by_contra hn'
  exact hpos.ne' (zero_off_face hb inter_subset_left hzt' (by rw [hb]; exact fun h => hn' h.2))

lemma rays_closed {W F : Cell} {q : Point}
    (htq : q ∉ F) (ht : IsTet (insert q W) (insert q F)) (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    {y : Point} (hy : y ∈ region W) :
    ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F := by
  obtain ⟨b, hb⟩ := cell_basis ht
  let i : ↥(insert q F) := ⟨q, mem_insert_self _ _⟩
  have hi : b.coord i q = 1 := by
    change b.coord i i.val = 1
    rw [← hb i, b.coord_apply_eq]
  have hfin : F ⊆ insert q F := Finset.subset_insert _ _
  have hle : b.coord i y ≤ 0 := by
    have hff (p : Point) (hp : p ∈ F) : 0 ≤ (-b.coord i : Point →ᵃ[ℝ] ℝ) p := by
      have h0 := zero_off_face hb (coe_subset.mpr hfin) (i := i)
        (subset_convexHull ℝ (F : Set Point) hp) (by rw [hb]; exact htq)
      change 0 ≤ -b.coord i p
      rw [h0, neg_zero]
    have hn : (-b.coord i : Point →ᵃ[ℝ] ℝ) q ≤ 0 := by
      change -b.coord i q ≤ 0
      rw [hi]
      norm_num
    have hz := affine_nonneg_hull (-b.coord i) (fun _ h => (ray_guard hr _ hn hff h).1) hy
    exact neg_nonneg.mp hz
  let r := 1 / (1 - b.coord i y)
  have hd : 0 < 1 - b.coord i y := by linarith
  have hp : 0 < r := div_pos one_pos hd
  let z := AffineMap.lineMap q y r
  have hz : b.coord i z = 0 := by
    dsimp only [z, r]
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hi]
    field_simp
    ring
  have hz' : z ∈ region (insert q F) := by
    apply (cell_coords hb).mpr
    intro j
    by_cases hij : j = i
    · rw [hij, hz]
    have hj : b.coord j q = 0 := by
      change b.coord j i.val = 0
      rw [← hb i, b.coord_apply_ne hij]
    have hff (p : Point) (h : p ∈ F) : 0 ≤ b.coord j p :=
      (cell_coords hb).mp (subset_convexHull ℝ _ (hfin h)) j
    have hy' := affine_nonneg_hull (b.coord j)
      (fun _ h => (ray_guard hr _ hj.le hff h).1) hy
    dsimp only [z]
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hj, mul_zero, zero_add]
    exact mul_nonneg hp.le hy'
  refine ⟨r, ⟨hp, (div_le_iff₀ hd).mpr (by linarith)⟩, face_of_zero hb hz' ?_⟩
  intro j hj
  rw [hb]
  rcases mem_insert.mp j.property with e | h
  · exact (hj ((show j = i from Subtype.ext e) ▸ hz)).elim
  exact h

lemma cap_split {W F t : Cell} {q : Point} (htq : q ∉ F) (hf : F ⊆ W)
    (ht : IsTet (insert q W) (insert q F)) (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    (ht' : IsTet W t) (hft : F ⊆ t)
    {x : Point} (hx : x ∈ region (insert q W)) :
    x ∈ region W ∨ x ∈ region (insert q t) := by
  have hn : (W : Set Point).Nonempty := by
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < t.card by rw [ht'.2.1]; decide)
    exact ⟨p, ht'.1 hp⟩
  rw [region, Finset.coe_insert, convexHull_insert hn, convexJoin_singleton_left] at hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  rw [segment_eq_image_lineMap] at hxy
  obtain ⟨s, ⟨hs, hs'⟩, rfl⟩ := hxy
  obtain ⟨r, ⟨hr0, _⟩, hz⟩ := rays_closed htq ht hr hy
  rcases le_or_gt s r with h | h
  · right
    have hq : q ∈ region (insert q t) := subset_convexHull ℝ _ (mem_insert_self _ _)
    have hz' : AffineMap.lineMap q y r ∈ region (insert q t) :=
      convexHull_mono (coe_subset.mpr (hft.trans (Finset.subset_insert _ _))) hz
    have hmem := (convex_convexHull ℝ _).lineMap_mem hq hz'
      (show s / r ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg hs hr0.le, (div_le_one hr0).mpr h⟩)
    rwa [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ hr0.ne'] at hmem
  · left
    have hd : 0 < 1 - r := sub_pos.mpr (h.trans_le hs')
    have hk : (s - r) / (1 - r) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr h.le) hd.le, (div_le_one hd).mpr (by linarith)⟩
    have hz' : AffineMap.lineMap q y r ∈ region W :=
      convexHull_mono (coe_subset.mpr hf) hz
    have hmem := (convex_convexHull ℝ _).lineMap_mem hz' hy hk
    rw [AffineMap.lineMap_lineMap_left, sub_mul, div_mul_cancel₀ _ hd.ne'] at hmem
    rwa [show 1 - (1 * (1 - r) - (s - r)) = s by ring] at hmem

lemma outside_tip {W t u : Cell} (ht : IsTet W t) (hu : IsTet W u) (hne : t ≠ u)
    (he : region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point)))
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val) :
    ∃ y ∈ u, y ∉ t ∧ ∃ i : t, i.val ∉ u ∧ b.coord i y < 0 := by
  obtain ⟨y, hyu, hyt⟩ : ∃ y ∈ u, y ∉ t := by
    by_contra! h
    exact hne (eq_of_subset_of_card_le h (by rw [ht.2.1, hu.2.1])).symm
  obtain ⟨c, hc⟩ := cell_basis hu
  refine ⟨y, hyu, hyt, ?_⟩
  by_contra! h
  apply Set.disjoint_left.mp (cone_disjoint hb hc he)
    (subset_convexHull ℝ _ (show y ∈ (u : Set Point) \ (t : Set Point) from ⟨hyu, hyt⟩))
  exact fun i hi => h i (by rwa [hb] at hi)

lemma guard_old {W F t : Cell} {q : Point} {b : AffineBasis t ℝ Point}
    (hb : ∀ i, b i = i.val) (hft : F ⊆ t) (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    {i : t} (hi : b.coord i q ≤ 0) {y : Point} (hy : y ∈ W) : 0 ≤ b.coord i y :=
  (ray_guard hr _ hi (fun _ hp => (cell_coords hb).mp (subset_convexHull ℝ _ (hft hp)) i) hy).1

lemma positive_gap {W F t u : Cell} {q : Point}
    (ht : IsTet W t) (hu : IsTet W u) (hne : t ≠ u)
    (he : region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point)))
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (hft : F ⊆ t) (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F) :
    ∃ i : t, i.val ∉ u ∧ 0 < b.coord i q := by
  obtain ⟨y, hy, _, i, hi, hi'⟩ := outside_tip ht hu hne he hb
  refine ⟨i, hi, ?_⟩
  by_contra! h
  exact hi'.not_ge (guard_old hb hft hr h (hu.1 hy))

lemma cap_compatible {W F t u v : Cell} {q : Point}
    (ht : IsTet W t) (hu : IsTet W u) (hne : t ≠ u)
    (he : region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point)))
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (hft : F ⊆ t) (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    (hv : IsTet (insert q t) v) :
    region v ∩ region u = convexHull ℝ ((v : Set Point) ∩ (u : Set Point)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro z ⟨hzv, hzu⟩
  have hzt : z ∈ region t := by
    apply (cell_coords hb).mpr
    intro j
    rcases le_total (b.coord j q) 0 with h | h
    · exact affine_nonneg_hull (b.coord j) (fun _ hp => guard_old hb hft hr h (hu.1 hp)) hzu
    refine affine_nonneg_hull (b.coord j) ?_ hzv
    intro p hp
    rcases mem_insert.mp (hv.1 hp) with rfl | hp'
    · exact h
    exact (cell_coords hb).mp (subset_convexHull ℝ _ hp') j
  have htu : z ∈ region (t ∩ u) := by
    rw [region, Finset.coe_inter, ← he]
    exact ⟨hzt, hzu⟩
  obtain ⟨i, hi, hp⟩ := positive_gap ht hu hne he hb hft hr
  have hzi : b.coord i z = 0 :=
    zero_off_face hb (coe_subset.mpr Finset.inter_subset_left) htu (by
      rw [hb]; exact fun h => hi (mem_inter.mp h).2)
  have hnn (p : Point) (h : p ∈ v) : 0 ≤ b.coord i p := by
    rcases mem_insert.mp (hv.1 h) with rfl | h'
    · exact hp.le
    exact (cell_coords hb).mp (subset_convexHull ℝ _ h') i
  have hvt : z ∈ region (v ∩ t) := by
    obtain ⟨d, hd⟩ := cell_basis hv
    apply face_of_zero hd hzv
    intro j hj
    have hjv : d j ∈ v := by rw [hd]; exact j.property
    refine mem_inter.mpr ⟨hjv, (mem_insert.mp (hv.1 hjv)).resolve_left ?_⟩
    intro hjq
    have h0 := on_zero_face hd hzv _ hnn hzi hj
    rw [hjq] at h0
    exact hp.ne' h0
  have he' := ht.2.2.convexHull_inter (t₁ := v ∩ t) (t₂ := t ∩ u)
    Finset.inter_subset_right Finset.inter_subset_left
  have hz : z ∈ convexHull ℝ ((↑(v ∩ t) : Set Point) ∩ ↑(t ∩ u)) := by
    rw [he']
    exact ⟨hvt, htu⟩
  refine convexHull_mono ?_ hz
  rintro p ⟨hpv, hpu⟩
  exact ⟨(mem_inter.mp hpv).1, (mem_inter.mp hpu).2⟩

lemma shared_face {W t u : Cell} (ht : IsTet W t) (h : ShareTriangle t u)
    {a : Point} (ha : a ∈ t) (hn : a ∉ u) : t.erase a ⊆ u := by
  have he : t ∩ u = t.erase a := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨hpt, hpu⟩ := mem_inter.mp hp
      exact mem_erase.mpr ⟨by rintro rfl; exact hn hpu, hpt⟩
    unfold ShareTriangle at h
    rw [card_erase_of_mem ha, ht.2.1, h]
  rw [← he]
  exact Finset.inter_subset_right

lemma unique_port {V : Cell} {ts : List Cell} {t u v : Cell}
    (hm : IsTetrahedralization V ts) (ht : t ∈ ts) (hu : u ∈ ts) (hv : v ∈ ts)
    (hu' : t ≠ u) (hv' : t ≠ v)
    {a : Point} (ha : a ∈ t) (hs : t.erase a ⊆ u) (hs' : t.erase a ⊆ v) : u = v := by
  obtain ⟨b, hb⟩ := cell_basis (hm.1 t ht)
  let i : t := ⟨a, ha⟩
  have tip {w : Cell} (hw : w ∈ ts) (hne : t ≠ w) (hf : t.erase a ⊆ w) :
      ∃ y ∈ w, b.coord i y < 0 := by
    obtain ⟨y, hy, _, j, hj, hj'⟩ := outside_tip (hm.1 _ ht) (hm.1 _ hw) hne
      (hm.2.2 _ ht _ hw hne) hb
    have hji : j = i := by
      apply Subtype.ext
      by_contra he
      exact hj (hf (mem_erase.mpr ⟨he, j.property⟩))
    exact ⟨y, hy, hji ▸ hj'⟩
  obtain ⟨x, hx, hx'⟩ := tip hu hu' hs
  obtain ⟨y, hy, hy'⟩ := tip hv hv' hs'
  by_contra hne
  obtain ⟨f, hfu, hfv⟩ := exact_separator (hm.1 _ hu) (hm.1 _ hv)
    (hm.2.2 _ hu _ hv hne)
  have hf (j : t) (h : i ≠ j) : f (b j) = 0 := by
    have hj : j.val ∈ t.erase a :=
      mem_erase.mpr ⟨fun e => h (Subtype.ext e.symm), j.property⟩
    rw [hb]
    exact le_antisymm (hfv _ (hs' hj)).1 (hfu _ (hs hj)).1
  have hz : f (b i) = 0 := by
    have hx0 := (hfu _ hx).1
    have hy0 := (hfv _ hy).1
    rw [scalar_coord b f i hf] at hx0 hy0
    rcases lt_trichotomy (f (b i)) 0 with h | h | h
    · exact ((mul_pos_of_neg_of_neg h hy').not_ge hy0).elim
    · exact h
    · exact ((mul_neg_of_pos_of_neg h hx').not_ge hx0).elim
  apply hne
  refine eq_of_subset_of_card_le ?_ (by rw [(hm.1 u hu).2.1, (hm.1 v hv).2.1])
  intro p hp
  apply (hfu _ hp).2
  rw [scalar_coord b f i hf, hz, zero_mul]

lemma cap_port {W F t u : Cell} {q : Point} (hq : q ∉ W)
    (ht : IsTet W t) (hu : IsTet W u) (hne : t ≠ u)
    (he : region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point)))
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (hft : F ⊆ t) (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    (h : ShareTriangle t u) :
    ∃ i : t, 0 < b.coord i q ∧ t.erase i.val ⊆ u ∧
      ShareTriangle (insert q (t.erase i.val)) u := by
  obtain ⟨i, hi, hp⟩ := positive_gap ht hu hne he hb hft hr
  have hs := shared_face ht h i.property hi
  refine ⟨i, hp, hs, ?_⟩
  refine triangle_of_switch (replace_tet ht (fun h => hq (ht.1 h)) hb hp)
    (mem_insert_self _ _) (fun h => hq (hu.1 h)) ?_
  exact fun p h hne' => hs ((mem_insert.mp h).resolve_left hne')

lemma mesh_expand {W F t : Cell} {q : Point} {L M : List Cell}
    (hq : q ∉ W) (hcap : IsTet (insert q W) (insert q F)) (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    (hft : F ⊆ t) (hm : IsTetrahedralization W (t :: M)) (hd : (t :: M).Nodup)
    (hl : IsTetrahedralization (insert q t) L) :
    IsTetrahedralization (insert q W) (L ++ M) := by
  have ht := hm.1 t mem_cons_self
  obtain ⟨b, hb⟩ := cell_basis ht
  have hsub : insert q t ⊆ insert q W := Finset.insert_subset_insert _ ht.1
  have htu (u : Cell) (hu : u ∈ M) : IsTet W u := hm.1 _ (List.mem_cons_of_mem _ hu)
  have hmix (v : Cell) (hv : v ∈ L) (u : Cell) (hu : u ∈ M) :
      region v ∩ region u = convexHull ℝ ((v : Set Point) ∩ (u : Set Point)) := by
    have hne : t ≠ u := fun e => hd.notMem (e ▸ hu)
    exact cap_compatible ht (htu u hu) hne
      (hm.2.2 _ mem_cons_self u (List.mem_cons_of_mem _ hu) hne) hb hft hr (hl.1 _ hv)
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rcases mem_append.mp hu with h | h
    · exact ⟨(hl.1 _ h).1.trans hsub, (hl.1 _ h).2⟩
    exact ⟨(htu _ h).1.trans (Finset.subset_insert _ _), (htu _ h).2⟩
  · intro x
    constructor
    · intro hx
      have hin (hx' : x ∈ region (insert q t)) :
          ∃ u ∈ L ++ M, x ∈ region u := by
        obtain ⟨u, hu, hxu⟩ := (hl.2.1 _).mp hx'
        exact ⟨u, mem_append.mpr (Or.inl hu), hxu⟩
      have hf := hft.trans ht.1
      rcases cap_split (fun h => hq (hf h)) hf hcap hr ht hft hx with h | h
      · obtain ⟨u, hu, hxu⟩ := (hm.2.1 _).mp h
        rcases mem_cons.mp hu with rfl | h'
        · exact hin (convexHull_mono (coe_subset.mpr (Finset.subset_insert _ _)) hxu)
        exact ⟨_, mem_append.mpr (Or.inr h'), hxu⟩
      exact hin h
    · rintro ⟨u, hu, hxu⟩
      rcases mem_append.mp hu with h | h
      · exact convexHull_mono (coe_subset.mpr ((hl.1 _ h).1.trans hsub)) hxu
      exact convexHull_mono (coe_subset.mpr
        ((htu _ h).1.trans (Finset.subset_insert _ _))) hxu
  · intro v hv u hu hne
    rcases mem_append.mp hv with hv' | hv' <;> rcases mem_append.mp hu with hu' | hu'
    · exact hl.2.2 v hv' u hu' hne
    · exact hmix v hv' u hu'
    · rw [inter_comm, Set.inter_comm (v : Set Point)]
      exact hmix _ hu' _ hv'
    exact hm.2.2 v (List.mem_cons_of_mem _ hv') u (List.mem_cons_of_mem _ hu') hne

lemma expand_data {W F t : Cell} {q : Point} {L M : List Cell}
    (hq : q ∉ W) (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F) (hft : F ⊆ t)
    (hm : IsTetrahedralization W (t :: M)) (hd : (t :: M).Nodup)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (hld : L.Nodup) (hL : ∀ u, u ∈ L ↔ ∃ i : t, 0 < b.coord i q ∧ insert q (t.erase i.val) = u) :
    (L ++ M).Nodup ∧ (∀ u ∈ M, ShareTriangle t u → ∃ v ∈ L, ShareTriangle v u) := by
  constructor
  · refine List.nodup_append.mpr ⟨hld, (List.nodup_cons.mp hd).2, ?_⟩
    intro v hv u hu e
    obtain ⟨i, _, rfl⟩ := (hL _).mp hv
    apply hq
    apply (hm.1 _ (List.mem_cons_of_mem _ hu)).1
    rw [← e]
    exact mem_insert_self _ _
  · intro u hu hs
    have hne : t ≠ u := fun e => hd.notMem (e ▸ hu)
    obtain ⟨i, hi, _, h⟩ := cap_port hq (hm.1 _ mem_cons_self)
      (hm.1 _ (List.mem_cons_of_mem _ hu)) hne
      (hm.2.2 _ mem_cons_self _ (List.mem_cons_of_mem _ hu) hne) hb hft hr hs
    exact ⟨_, (hL _).mpr ⟨i, hi, rfl⟩, h⟩

lemma clique_reorder {L M : List Cell} (hp : M.Perm L) (hd : L.Nodup)
    (h : ∀ t ∈ L, ∀ u ∈ L, t ≠ u → ShareTriangle t u) : M.IsChain ShareTriangle :=
  clique_path (hp.nodup_iff.mpr hd)
    (fun t ht u hu => h t (hp.mem_iff.mp ht) u (hp.mem_iff.mp hu))

lemma put_ends {L : List Cell} {v w : Cell} (hv : v ∈ L) (hw : w ∈ L) (hne : v ≠ w) :
    ∃ M : List Cell, (v :: M ++ [w]).Perm L := by
  have h : w ∈ L.erase v := (List.mem_erase_of_ne (Ne.symm hne)).mpr hw
  let M := (L.erase v).erase w
  have hp : (M ++ [w]).Perm (w :: M) := List.perm_append_comm
  exact ⟨M, (List.Perm.cons _ (hp.trans (perm_cons_erase h).symm)).trans
    (perm_cons_erase hv).symm⟩

lemma splice_clique {L A B : List Cell} {t : Cell} (hd : (L ++ (A ++ B)).Nodup)
    (h : ∀ v ∈ L, ∀ w ∈ L, v ≠ w → ShareTriangle v w)
    (hc : (A ++ t :: B).IsChain ShareTriangle)
    (hport : ∀ u ∈ A ++ B, ShareTriangle t u → ∃ v ∈ L, ShareTriangle v u)
    (huni : ∀ v ∈ L, ∀ x ∈ A ++ B, ∀ y ∈ A ++ B,
      ShareTriangle v x → ShareTriangle v y → x = y) :
    ∃ M : List Cell, M.Perm L ∧ (A ++ M ++ B).IsChain ShareTriangle := by
  have hd' := hd.of_append_left
  cases A using List.reverseRecOn with
  | nil =>
    cases B with
    | nil => exact ⟨L, List.Perm.refl _, by simpa using clique_path hd' h⟩
    | cons b B =>
      rw [List.nil_append, isChain_cons_cons] at hc
      obtain ⟨w, hw, hw'⟩ := hport b (by simp) hc.1
      have hp : (L.erase w ++ [w]).Perm L :=
        List.perm_append_comm.trans (perm_cons_erase hw).symm
      refine ⟨_, hp, ?_⟩
      rw [List.nil_append, List.append_assoc, List.singleton_append]
      exact path_splice _ _ _ _ (clique_reorder hp hd' h) hc.2 hw'
  | append_singleton A a =>
    rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at hc
    have ha : a ∈ (A ++ [a]) ++ B := by simp
    obtain ⟨v, hv, hv'⟩ := hport a ha (share_symm hc.2.1)
    cases B with
    | nil =>
      have hp := (perm_cons_erase hv).symm
      refine ⟨_, hp, ?_⟩
      rw [List.append_nil, List.append_assoc, List.singleton_append]
      exact path_splice _ _ _ _ hc.1 (clique_reorder hp hd' h) (share_symm hv')
    | cons b B =>
      have hb : b ∈ (A ++ [a]) ++ b :: B := by simp
      obtain ⟨htb, hb'⟩ := isChain_cons_cons.mp hc.2.2
      obtain ⟨w, hw, hw'⟩ := hport b hb htb
      have hab : a ≠ b := (List.nodup_append.mp (List.nodup_append.mp hd).2.1).2.2
        _ (by simp) _ mem_cons_self
      have hne : v ≠ w := by
        rintro rfl
        exact hab (huni v hv _ ha _ hb hv' hw')
      obtain ⟨M, hp⟩ := put_ends hv hw hne
      have htail := path_splice (v :: M) B w b (clique_reorder hp hd' h) hb' hw'
      refine ⟨_, hp, ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact path_splice A _ a v hc.1 htail (share_symm hv')

/- Replace only the owner of the cap. The old order on all its
   exterior cells, including its two possible contacts, is preserved. -/
lemma cap_insert {W F : Cell} {q : Point} (hv : IsVertexSet (insert q W))
    (hq : q ∉ W) (hf : F ⊆ W) (hcap : IsTet (insert q W) (insert q F))
    (hr : ∀ y ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    {ts : List Cell} (hm : IsTetrahedralization W ts) (hd : ts.Nodup)
    (hc : ts.IsChain ShareTriangle) :
    ∃ U : List Cell, IsTetrahedralization (insert q W) U ∧ U ≠ [] ∧ U.Nodup ∧ U.IsChain ShareTriangle := by
  obtain ⟨t, ht, hft⟩ := cap_owner hv hq hf hcap hr hm
  have htet := hm.1 _ ht
  obtain ⟨b, hb⟩ := cell_basis htet
  obtain ⟨L, hl, hl', hld, hL, hcl⟩ := circuit_mesh htet (fun h => hq (htet.1 h)) hb
  obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp ht
  have hp : (A ++ t :: B).Perm (t :: (A ++ B)) := List.perm_middle
  have hm' := mesh_perm hp hm
  have hd' := hp.nodup_iff.mp hd
  have hnew := mesh_expand hq hcap hr hft hm' hd' hl
  obtain ⟨hnewd, hport⟩ := expand_data hq hr hft hm' hd' hb hld hL
  have huni (v : Cell) (hv' : v ∈ L) (x : Cell) (hx : x ∈ A ++ B)
      (y : Cell) (hy : y ∈ A ++ B) (hex : ShareTriangle v x) (hey : ShareTriangle v y) :
      x = y := by
    have hqv : q ∈ v := by
      obtain ⟨i, _, rfl⟩ := (hL _).mp hv'
      exact mem_insert_self _ _
    have hvs := mem_append_left (A ++ B) hv'
    have hqx : q ∉ x := fun h => hq ((hm'.1 x (List.mem_cons_of_mem _ hx)).1 h)
    have hqy : q ∉ y := fun h => hq ((hm'.1 y (List.mem_cons_of_mem _ hy)).1 h)
    exact unique_port hnew hvs (mem_append_right L hx) (mem_append_right L hy)
      (by rintro rfl; exact hqx hqv) (by rintro rfl; exact hqy hqv) hqv
      (shared_face (hnew.1 _ hvs) hex hqv hqx) (shared_face (hnew.1 _ hvs) hey hqv hqy)
  obtain ⟨M, hp', hchain⟩ := splice_clique hnewd hcl hc hport huni
  have hperm : (A ++ M ++ B).Perm (L ++ (A ++ B)) :=
    (List.perm_append_comm.append_right B).trans (by
      rw [List.append_assoc]
      exact hp'.append_right _)
  refine ⟨_, mesh_perm hperm.symm hnew, ?_, hperm.nodup_iff.mpr hnewd, hchain⟩
  intro e
  have he := hperm.length_eq
  rw [e, List.length_nil, List.length_append] at he
  exact hl' (List.length_eq_zero_iff.mp (by omega))

theorem remove_triangular_cap {V F : Cell} {q : Point}
    (hv : IsVertexSet V) (hcard : 5 ≤ V.card)
    (hq : q ∈ V) (hf : F ⊆ V.erase q) (h3 : F.card ≤ 3)
    (hr : ∀ y ∈ V.erase q, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F) :
    IsVertexSet (V.erase q) ∧
      ((∃ L : List Cell, IsTetrahedralization (V.erase q) L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle) →
       ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle) := by
  have hw : 4 ≤ (V.erase q).card := by rw [card_erase_of_mem hq]; omega
  have hv' : IsVertexSet (insert q (V.erase q)) := by rw [Finset.insert_erase hq]; exact hv
  obtain ⟨ht, ht'⟩ := cap_vertices hv' hw hf h3 hr
  refine ⟨ht', ?_⟩
  rintro ⟨ts, hm, _, hd, hc⟩
  have h := cap_insert hv' (Finset.notMem_erase q V) hf ht hr hm hd hc
  rwa [Finset.insert_erase hq] at h

/-! ### Visible faces, coning and existence of a mesh -/

lemma face_restrict {V t u F : Cell} (ht : IsTet V t) (hf : F ⊆ t)
    (he : region t ∩ region u = convexHull ℝ ((t : Set Point) ∩ (u : Set Point))) :
    region F ∩ region u = convexHull ℝ ((F : Set Point) ∩ (u : Set Point)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro x ⟨hx, hx'⟩
  have hx'' : x ∈ region (t ∩ u) := by
    rw [region, Finset.coe_inter, ← he]
    exact ⟨convexHull_mono (coe_subset.mpr hf) hx, hx'⟩
  have hh : x ∈ convexHull ℝ ((F : Set Point) ∩ ↑(t ∩ u)) := by
    rw [ht.2.2.convexHull_inter hf Finset.inter_subset_left]
    exact ⟨hx, hx''⟩
  refine convexHull_mono ?_ hh
  exact fun _ h => ⟨h.1, (mem_inter.mp h.2).2⟩

lemma faces_meet {W t u F G : Cell} {ts : List Cell} (hm : IsTetrahedralization W ts)
    (ht : t ∈ ts) (hu : u ∈ ts) (hf : F ⊆ t) (hg : G ⊆ u) :
    region F ∩ region G = convexHull ℝ ((F : Set Point) ∩ (G : Set Point)) := by
  have he : region u ∩ region t = convexHull ℝ ((u : Set Point) ∩ (t : Set Point)) := by
    by_cases h : u = t
    · rw [h, Set.inter_self, Set.inter_self]; rfl
    exact hm.2.2 _ hu _ ht h
  have h := face_restrict (hm.1 _ hu) hg he
  rw [Set.inter_comm, Set.inter_comm (G : Set Point)] at h
  exact face_restrict (hm.1 _ ht) hf h

lemma radial_segment {F : Cell} {q x : Point} (h : IsTet (insert q F) (insert q F))
    (hx : x ∈ region (insert q F)) :
    ∃ y ∈ region F, ∃ r ∈ Icc (0 : ℝ) 1, AffineMap.lineMap q y r = x := by
  have hn : (F : Set Point).Nonempty := by
    have hh := h.2.1
    have hc := Finset.card_insert_le q F
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < F.card by omega)
    exact ⟨p, hp⟩
  rw [region, Finset.coe_insert, convexHull_insert hn, convexJoin_singleton_left] at hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  rw [segment_eq_image_lineMap] at hxy
  exact ⟨y, hy, hxy⟩

lemma old_new {W t u F : Cell} {ts : List Cell} {q : Point} (hm : IsTetrahedralization W ts)
    (ht : t ∈ ts) (hu : u ∈ ts) (hf : F ⊆ t)
    (hv : IsTet (insert q W) (insert q F)) (f : Point →ᵃ[ℝ] ℝ)
    (hq : f q < 0) (hn : ∀ y ∈ W, 0 ≤ f y) (hf0 : ∀ p ∈ F, f p = 0) :
    region (insert q F) ∩ region u =
      convexHull ℝ ((↑(insert q F) : Set Point) ∩ (u : Set Point)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro x ⟨hx, hxu⟩
  obtain ⟨y, hy, r, ⟨hr0, hr⟩, rfl⟩ :=
    radial_segment ⟨Finset.Subset.refl _, hv.2⟩ hx
  have hle : f y ≤ 0 := convexHull_min (t := f ⁻¹' Iic 0) (fun p hp => (hf0 p hp).le)
    ((convex_Iic (0 : ℝ)).affine_preimage f) hy
  have hr1 : r = 1 := by
    by_contra he
    have hx0 := affine_nonneg_hull f (fun _ hp => hn _ ((hm.1 _ hu).1 hp)) hxu
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at hx0
    exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne hr he)) hq)
      (mul_nonpos_of_nonneg_of_nonpos hr0 hle)).not_ge hx0
  rw [hr1] at hxu ⊢
  simp at hxu ⊢
  have hx' : y ∈ convexHull ℝ ((F : Set Point) ∩ (u : Set Point)) := by
    rw [← faces_meet hm ht hu hf (Finset.Subset.refl _)]
    exact ⟨hy, hxu⟩
  refine convexHull_mono ?_ hx'
  exact fun _ h => ⟨Set.mem_insert_of_mem _ h.1, h.2⟩

lemma affine_zero_hull {F : Cell} {x : Point} (f : Point →ᵃ[ℝ] ℝ)
    (h : ∀ p ∈ F, f p = 0) (hx : x ∈ region F) : f x = 0 :=
  le_antisymm (convexHull_min (t := f ⁻¹' Iic 0) (fun p hp => (h p hp).le)
    ((convex_Iic (0 : ℝ)).affine_preimage f) hx)
    (affine_nonneg_hull f (fun p hp => (h p hp).ge) hx)

lemma radial_unique {q y z : Point} {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (he : AffineMap.lineMap q y r = AffineMap.lineMap q z s)
    (f g : Point →ᵃ[ℝ] ℝ) (hf : f y = 0) (hg : g z = 0)
    (hfz : 0 ≤ f z) (hgy : 0 ≤ g y)
    (hp : (f q < 0 ∧ g q < 0) ∨ (0 < f q ∧ 0 < g q)) : y = z := by
  have hf' := congrArg f he
  have hg' := congrArg g he
  rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    AffineMap.lineMap_apply_ring, hf, mul_zero] at hf'
  rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    AffineMap.lineMap_apply_ring, hg, mul_zero] at hg'
  have h1 : 0 ≤ (s - r) * f q := by linarith only [hf', mul_nonneg hs hfz]
  have h2 : 0 ≤ (r - s) * g q := by linarith only [hg', mul_nonneg hr.le hgy]
  have hrs : r = s := by
    rcases hp with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonneg_left h2 h'))
        (sub_nonpos.mp (nonpos_of_mul_nonneg_left h1 h))
    exact le_antisymm (sub_nonneg.mp (nonneg_of_mul_nonneg_left h1 h))
      (sub_nonneg.mp (nonneg_of_mul_nonneg_left h2 h'))
  subst s
  have e := congrArg (fun p => AffineMap.lineMap q p r⁻¹) he
  simpa [AffineMap.lineMap_lineMap_right, hr.ne'] using e

lemma new_new {W t u F G : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization W ts)
    (ht : t ∈ ts) (hu : u ∈ ts) (hf : F ⊆ t) (hg : G ⊆ u)
    (hv : IsTet (insert q W) (insert q F)) (hw : IsTet (insert q W) (insert q G))
    (f g : Point →ᵃ[ℝ] ℝ) (hn : ∀ y ∈ W, 0 ≤ f y) (hn' : ∀ y ∈ W, 0 ≤ g y)
    (hf0 : ∀ p ∈ F, f p = 0) (hg0 : ∀ p ∈ G, g p = 0)
    (hp : (f q < 0 ∧ g q < 0) ∨ (0 < f q ∧ 0 < g q)) :
    region (insert q F) ∩ region (insert q G) =
      convexHull ℝ ((↑(insert q F) : Set Point) ∩ ↑(insert q G)) := by
  let D := (↑(insert q F) : Set Point) ∩ ↑(insert q G)
  have hq : q ∈ convexHull ℝ D :=
    subset_convexHull ℝ D ⟨mem_insert_self _ _, mem_insert_self _ _⟩
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro x ⟨hxf, hxg⟩
  obtain ⟨y, hy, r, hr, rfl⟩ := radial_segment ⟨Finset.Subset.refl _, hv.2⟩ hxf
  obtain ⟨z, hz, s, hs, he⟩ := radial_segment ⟨Finset.Subset.refl _, hw.2⟩ hxg
  rcases hr.1.eq_or_lt with e | e
  · rw [← e]; simpa [D] using hq
  have hyz := radial_unique e hs.1 he.symm f g (affine_zero_hull f hf0 hy)
    (affine_zero_hull g hg0 hz)
    (affine_nonneg_hull f (fun _ h => hn _ ((hm.1 _ hu).1 (hg h))) hz)
    (affine_nonneg_hull g (fun _ h => hn' _ ((hm.1 _ ht).1 (hf h))) hy) hp
  subst z
  have hy' : y ∈ convexHull ℝ ((F : Set Point) ∩ (G : Set Point)) := by
    rw [← faces_meet hm ht hu hf hg]
    exact ⟨hy, hz⟩
  refine (convex_convexHull ℝ D).lineMap_mem hq (convexHull_mono ?_ hy') hr
  exact fun _ h => ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2⟩

lemma choose_cones {W : Cell} {ts : List Cell} (hm : IsTetrahedralization W ts)
    (q : Point) (P : ℝ → Prop)
    (hp : ∀ x y, P x → P y → (x < 0 ∧ y < 0) ∨ (0 < x ∧ 0 < y)) :
    ∃ L : List Cell, L.Nodup ∧
      (∀ v, v ∈ L ↔ ∃ t ∈ ts, ∃ F ⊆ t, v = insert q F ∧ IsTet (insert q W) v ∧
        ∃ f : Point →ᵃ[ℝ] ℝ, (∀ y ∈ W, 0 ≤ f y) ∧ (∀ y ∈ F, f y = 0) ∧ P (f q)) ∧
      (∀ v ∈ L, q ∈ v ∧ IsTet (insert q W) v) ∧
      (∀ v ∈ L, ∀ w ∈ L, region v ∩ region w =
        convexHull ℝ ((v : Set Point) ∩ (w : Set Point))) := by
  let C := fun v : Cell => ∃ t ∈ ts, ∃ F ⊆ t, v = insert q F ∧ IsTet (insert q W) v ∧
        ∃ f : Point →ᵃ[ℝ] ℝ, (∀ y ∈ W, 0 ≤ f y) ∧ (∀ y ∈ F, f y = 0) ∧ P (f q)
  let S := (insert q W).powerset.filter C
  let L := S.toList
  have hL (v : Cell) : v ∈ L ↔ C v := by
    rw [show L = S.toList from rfl, Finset.mem_toList]
    change v ∈ (insert q W).powerset.filter C ↔ C v
    rw [mem_filter, Finset.mem_powerset]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨_, _, _, _, _, h', _⟩ := h
    exact h'.1
  refine ⟨L, S.nodup_toList, hL, ?_, ?_⟩
  · intro v h
    obtain ⟨_, _, F, _, rfl, hv, _⟩ := (hL _).mp h
    exact ⟨mem_insert_self _ _, hv⟩
  · intro v h w h'
    obtain ⟨t, ht, F, hf, rfl, hv, f, hn, hf0, hx⟩ := (hL _).mp h
    obtain ⟨u, hu, G, hg, rfl, hw, g, hn', hg0, hy⟩ := (hL _).mp h'
    exact new_new hm ht hu hf hg hv hw f g hn hn' hf0 hg0 (hp _ _ hx hy)

lemma place_pairs {W : Cell} {ts L : List Cell} {q : Point}
    (hm : IsTetrahedralization W ts) (hd : ts.Nodup) (hq : q ∉ W)
    (hn : L.Nodup)
    (hL : ∀ v, v ∈ L ↔ ∃ t ∈ ts, ∃ F ⊆ t, v = insert q F ∧ IsTet (insert q W) v ∧
        ∃ f : Point →ᵃ[ℝ] ℝ, (∀ y ∈ W, 0 ≤ f y) ∧ (∀ y ∈ F, f y = 0) ∧ f q < 0)
    (ht : ∀ v ∈ L, q ∈ v ∧ IsTet (insert q W) v)
    (he : ∀ v ∈ L, ∀ w ∈ L, region v ∩ region w =
      convexHull ℝ ((v : Set Point) ∩ (w : Set Point))) :
    (ts ++ L).Nodup ∧ (∀ v ∈ ts ++ L, IsTet (insert q W) v) ∧
      (∀ v ∈ ts ++ L, ∀ w ∈ ts ++ L, v ≠ w → region v ∩ region w =
        convexHull ℝ ((v : Set Point) ∩ (w : Set Point))) := by
  have hmix (v : Cell) (hv : v ∈ L) (w : Cell) (hw : w ∈ ts) :
      region v ∩ region w = convexHull ℝ ((v : Set Point) ∩ (w : Set Point)) := by
    obtain ⟨t, ht', F, hf, rfl, hv', f, hf', hf0, hneg⟩ := (hL _).mp hv
    exact old_new hm ht' hw hf hv' f hneg hf' hf0
  refine ⟨?_, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hd, hn, ?_⟩
    intro v hv w hw e
    apply hq
    apply (hm.1 _ hv).1
    rw [e]
    exact (ht w hw).1
  · intro v hv
    rcases mem_append.mp hv with h | h
    · exact ⟨(hm.1 v h).1.trans (Finset.subset_insert _ _), (hm.1 v h).2⟩
    exact (ht v h).2
  · intro v hv w hw hne
    rcases mem_append.mp hv with h | h <;> rcases mem_append.mp hw with h' | h'
    · exact hm.2.2 _ h _ h' hne
    · rw [Set.inter_comm, Set.inter_comm (v : Set Point)]
      exact hmix _ h' _ h
    · exact hmix _ h _ h'
    exact he _ h _ h'

lemma hit_face {W : Cell} {ts : List Cell} (hm : IsTetrahedralization W ts)
    (B : ∀ k : {t // t ∈ ts}, AffineBasis k.val ℝ Point)
    (hB : ∀ k i, B k i = i.val)
    {x y : Point} {s : ℝ} (hs : 0 < s) (hz : AffineMap.lineMap x y s ∈ region W)
    (hmiss : ∀ r : ℝ, 0 ≤ r → r < s → AffineMap.lineMap x y r ∉ region W)
    (hg : ∀ k i j, (B k).coord i x < 0 →
      (B k).coord i (AffineMap.lineMap x y s) = 0 →
      (B k).coord j (AffineMap.lineMap x y s) = 0 → i = j) :
    ∃ k i, (B k).coord i x < 0 ∧ (∀ p ∈ W, 0 ≤ (B k).coord i p) ∧
      AffineMap.lineMap x y s ∈ region (k.val.erase i.val) := by
  let I := {t // t ∈ ts}
  let z := AffineMap.lineMap x y s
  have hfront (k : I) (hk : z ∈ region k.val) :
      ∃ i, (B k).coord i x < 0 ∧ (B k).coord i z = 0 := by
    apply first_face (hB k) hs hk
    exact fun r h hr h' => hmiss _ h hr ((hm.2.1 _).mpr ⟨_, k.property, h'⟩)
  obtain ⟨t, ht, hzt⟩ := (hm.2.1 _).mp hz
  let k : I := ⟨t, ht⟩
  obtain ⟨i, hix, hiz⟩ := hfront k hzt
  refine ⟨k, i, hix, ?_, ?_⟩
  · rcases wall_of_mesh hm _ k.property i.val i.property with
      ⟨f, hi, hf, hw⟩ | ⟨u, hus, hni, hf⟩
    · intro p hp
      have h0 (j : k.val) (hne : i ≠ j) : f (B k j) = 0 := by
        rw [hB]
        exact hf _ j.property (fun e => hne (Subtype.ext e.symm))
      have he := hw p hp
      rw [scalar_coord (B k) f i h0, hB] at he
      exact nonneg_of_mul_nonneg_right he hi
    · let l : I := ⟨u, hus⟩
      have hne : k.val ≠ u := fun e => hni (e ▸ i.property)
      have hcard : k.val.card = l.val.card :=
        (hm.1 _ k.property).2.1.trans (hm.1 _ l.property).2.1.symm
      obtain ⟨hl, j, hjx, hjz⟩ := across_wall (hB k) (hB l) hcard i hni hf
        (exact_separator (hm.1 _ k.property) (hm.1 u hus) (hm.2.2 _ k.property u hus hne))
        hzt hiz hix
      obtain ⟨m, hmx, hmz⟩ := hfront l hl
      have he := hg l m j hmx hmz hjz
      exact (hjx.not_ge (he ▸ hmx.le)).elim
  · apply face_of_zero (hB k) hzt
    intro j hj
    rw [hB]
    exact mem_erase.mpr ⟨fun h => hj ((show j = i from Subtype.ext h) ▸ hiz), j.property⟩

lemma hit_cone {W : Cell} {ts L : List Cell} {q : Point} {P : ℝ → Prop}
    (hm : IsTetrahedralization W ts) (hq : q ∉ W)
    (hL : ∀ v, v ∈ L ↔ ∃ t ∈ ts, ∃ F ⊆ t, v = insert q F ∧ IsTet (insert q W) v ∧
        ∃ f : Point →ᵃ[ℝ] ℝ, (∀ y ∈ W, 0 ≤ f y) ∧ (∀ y ∈ F, f y = 0) ∧ P (f q))
    {t : Cell} (ht : t ∈ ts) {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {i : t} (hi : b.coord i q ≠ 0) (hp : P (b.coord i q)) (hn : ∀ v ∈ W, 0 ≤ b.coord i v) :
    insert q (t.erase i.val) ∈ L := by
  have ht' := hm.1 t ht
  have h := replace_tet_of_ne ht' (fun h => hq (ht'.1 h)) hb hi
  apply (hL _).mpr
  refine ⟨t, ht, _, erase_subset _ _, rfl,
    ⟨h.1.trans (Finset.insert_subset_insert _ ht'.1), h.2⟩, b.coord i, hn, ?_, hp⟩
  intro y hy
  obtain ⟨hy', hyt⟩ := mem_erase.mp hy
  let j : t := ⟨y, hyt⟩
  have hij : i ≠ j := fun e => hy' (congrArg Subtype.val e.symm)
  exact (congrArg (b.coord i) (hb j).symm).trans (b.coord_apply_ne hij)

lemma closed_union_cells (L : List Cell) :
    IsClosed {x | ∃ t ∈ L, x ∈ region t} := by
  simpa only [true_and] using
    (closed_cells (ts := L) (P := fun _ => True) (S := region) (fun t _ => closed_region t))

lemma remaining_segment {W : Cell} {x y : Point} {s r : ℝ}
    (hs : AffineMap.lineMap x y s ∈ region W) (hy : y ∈ region W)
    (h : s < r) (h' : r ≤ 1) : AffineMap.lineMap x y r ∈ region W := by
  have hd : 0 < 1 - s := sub_pos.mpr (h.trans_le h')
  have hk : (r - s) / (1 - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h.le) hd.le, (div_le_one hd).mpr (by linarith)⟩
  have hmem := (convex_convexHull ℝ _).lineMap_mem hs hy hk
  rw [AffineMap.lineMap_lineMap_left, sub_mul, div_mul_cancel₀ _ hd.ne'] at hmem
  rwa [show 1 - (1 * (1 - s) - (r - s)) = r by ring] at hmem

theorem place_vertex {W : Cell} {q : Point} {ts : List Cell} (hv : IsVertexSet (insert q W))
    (hq : q ∉ W) (hm : IsTetrahedralization W ts) (hn : ts ≠ []) (hd : ts.Nodup) :
    ∃ L : List Cell, IsTetrahedralization (insert q W) (ts ++ L) ∧
      (ts ++ L).Nodup ∧ (∀ t ∈ L, q ∈ t) ∧
      (∀ v, v ∈ L ↔ ∃ t ∈ ts, ∃ F ⊆ t, v = insert q F ∧ IsTet (insert q W) v ∧
        ∃ f : Point →ᵃ[ℝ] ℝ, (∀ y ∈ W, 0 ≤ f y) ∧ (∀ y ∈ F, f y = 0) ∧ f q < 0) := by
  let I := {t // t ∈ ts}
  have : Finite I := ts.finite_toSet
  choose B hB using fun k : I => cell_basis (hm.1 _ k.property)
  obtain ⟨L, hld, hL, ht, he⟩ := choose_cones hm q (fun x => x < 0)
    (fun _ _ a b => Or.inl ⟨a, b⟩)
  obtain ⟨hd', ht', he'⟩ := place_pairs hm hd hq hld hL ht he
  refine ⟨L, ⟨ht', ?_, he'⟩, hd', (fun t h => (ht _ h).1), hL⟩
  intro x
  constructor
  · intro hx
    have hq' : q ∉ region W := fun h =>
      hq (vertex_in_face hv (Finset.subset_insert _ _) (mem_insert_self _ _) h)
    obtain ⟨u, hu⟩ := exists_mem_of_ne_nil _ hn
    have hn' : (W : Set Point).Nonempty := by
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < u.card by rw [(hm.1 u hu).2.1]; decide)
      exact ⟨p, (hm.1 _ hu).1 hp⟩
    rw [Finset.coe_insert, convexHull_insert hn', convexJoin_singleton_left] at hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨r, hr, rfl⟩ := hxy
    by_contra hmiss
    let S := {z | ∃ t ∈ ts ++ L, z ∈ region t}
    let O := (fun z : Point => AffineMap.lineMap q z r) ⁻¹' Sᶜ
    have ho : IsOpen O := by
      apply (closed_union_cells _).isOpen_compl.preimage
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    obtain ⟨t, ht0, hyt⟩ := (hm.2.1 _).mp hy
    obtain ⟨z, ⟨hzo, hzt⟩, hg⟩ := generic_point (fun k : I => k.val) B q
      (ho.inter isOpen_interior) (inner_dense (hm.1 _ ht0) hyt ho hmiss)
    have hzw := (hm.2.1 z).mpr ⟨t, ht0, interior_subset hzt⟩
    obtain ⟨s, hs, _, hs', hn''⟩ := first_parameter (closed_region W) hq' hzw
    rcases le_or_gt r s with h | h
    · obtain ⟨k, i, hix, hfin, hck⟩ :=
        hit_face hm B hB hs hs' hn'' (fun k i j => hg k i j s hs)
      have hcone := hit_cone (P := fun x => x < 0) hm hq hL k.property (hB k)
        hix.ne hix hfin
      let v := insert q (k.val.erase i.val)
      have hqv : q ∈ region v := subset_convexHull ℝ _ (mem_insert_self _ _)
      have hzv : AffineMap.lineMap q z s ∈ region v :=
        convexHull_mono (coe_subset.mpr (Finset.subset_insert _ _)) hck
      have hv' := (convex_convexHull ℝ _).lineMap_mem hqv hzv
        (show r / s ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg hr.1 hs.le, (div_le_one hs).mpr h⟩)
      rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ hs.ne'] at hv'
      exact hzo ⟨_, mem_append_right ts hcone, hv'⟩
    · obtain ⟨v, hvt, hzv⟩ := (hm.2.1 _).mp (remaining_segment hs' hzw h hr.2)
      exact hzo ⟨_, mem_append_left L hvt, hzv⟩
  · rintro ⟨t, h, hx⟩
    exact convexHull_mono (coe_subset.mpr (ht' t h).1) hx

lemma span_from_tet {W t : Cell} (ht : IsTet W t) : affineSpan ℝ (W : Set Point) = ⊤ := by
  obtain ⟨b, hb⟩ := cell_basis ht
  apply top_unique
  rw [← b.tot, cell_range hb]
  exact affineSpan_mono ℝ (coe_subset.mpr ht.1)

/- An arbitrary existing mesh on a subset of the hull sites extends,
   leaving its cells intact. -/
theorem extend_mesh {W V : Cell} {ts : List Cell} (hv : IsVertexSet V) (hs : W ⊆ V)
    (hm : IsTetrahedralization W ts) (hn : ts ≠ []) (hd : ts.Nodup) :
    ∃ L : List Cell, IsTetrahedralization V (ts ++ L) ∧ (ts ++ L).Nodup := by
  induction V using Finset.strongInductionOn
  · rename_i V ih
    by_cases he : W = V
    · subst W
      exact ⟨[], by simpa using hm, by simpa using hd⟩
    obtain ⟨q, hq, hnq⟩ : ∃ q ∈ V, q ∉ W := by
      by_contra! h
      exact he (Finset.Subset.antisymm hs h)
    have hs' : W ⊆ V.erase q := fun p hp =>
      mem_erase.mpr ⟨by rintro rfl; exact hnq hp, hs hp⟩
    obtain ⟨t, ht⟩ := exists_mem_of_ne_nil ts hn
    have hspan := span_from_tet (hm.1 t ht)
    have hv' : IsVertexSet (V.erase q) := vertex_subset hv (erase_subset _ _)
      (top_unique (hspan ▸ affineSpan_mono ℝ (coe_subset.mpr hs')))
    obtain ⟨L, hL, hd'⟩ := ih _ (Finset.erase_ssubset hq) hv' hs'
    have hv'' : IsVertexSet (insert q (V.erase q)) := by rwa [Finset.insert_erase hq]
    obtain ⟨R, hR, hd'', _⟩ := place_vertex hv'' (Finset.notMem_erase _ _) hL
      (by simp [hn]) hd'
    rw [Finset.insert_erase hq, List.append_assoc] at hR
    exact ⟨L ++ R, hR, by rwa [List.append_assoc] at hd''⟩

theorem mesh_exists {V : Cell} (hv : IsVertexSet V) :
    ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup := by
  obtain ⟨t, ht⟩ := some_tet hv
  have hv' := vertex_subset hv ht.1 (span_from_tet (show IsTet t t from
    ⟨Finset.Subset.refl _, ht.2⟩))
  obtain ⟨L, hm, hd⟩ :=
    extend_mesh hv ht.1 (base_case t hv' ht.2.1) (by simp) (by simp)
  exact ⟨_, hm, by simp, hd⟩

/-! ### Length bounds and longest paths -/

lemma size_bound {α : Type} {W : Finset α} {K : List α} (hs : ∀ x ∈ K, x ∈ W)
    (hd : K.Nodup) : K.length ≤ W.card := by
  rw [← List.toFinset_card_of_nodup hd]
  exact card_le_card (fun _ h => hs _ (mem_toFinset.mp h))

lemma longest {α : Type} (W : Finset α) (A : α → α → Prop) :
    ∃ P : List α, (∀ x ∈ P, x ∈ W) ∧ P.Nodup ∧ P.IsChain A ∧
      ∀ K : List α, (∀ x ∈ K, x ∈ W) → K.Nodup → K.IsChain A → K.length ≤ P.length := by
  let R := fun n : ℕ => ∃ K : List α, K.length = n ∧ (∀ x ∈ K, x ∈ W) ∧ K.Nodup ∧ K.IsChain A
  have h0 : R 0 := ⟨[], rfl, by simp⟩
  obtain ⟨P, hl, hs, hd, hp⟩ := Nat.findGreatest_spec (Nat.zero_le W.card) h0
  refine ⟨P, hs, hd, hp, ?_⟩
  intro K hs' hd' hp'
  rw [hl]
  exact Nat.le_findGreatest (size_bound hs' hd') ⟨K, rfl, hs', hd', hp'⟩

/-! ### Consequences of the absence of a triangular cap -/

lemma solo_site {V t : Cell} {ts : List Cell}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (ht : t ∈ ts)
    {p : Point} (hp : p ∈ t) (hu : ∀ u ∈ ts, p ∈ u → u = t) :
    ∀ y ∈ V.erase p, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap p y r ∈ region (t.erase p) := by
  intro y hy
  obtain ⟨hyp, hyv⟩ := mem_erase.mp hy
  by_cases hyt : y ∈ t
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    rw [AffineMap.lineMap_apply_one]
    exact subset_convexHull ℝ _ (mem_erase.mpr ⟨hyp, hyt⟩)
  have hpv := (hm.1 _ ht).1 hp
  let S := {z | ∃ u ∈ ts, u ≠ t ∧ z ∈ region u}
  have hS : IsClosed S := closed_cells (fun w _ => closed_region w)
  have hpy : segment ℝ p y ⊆ convexHull ℝ (V : Set Point) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hpv)
      (subset_convexHull ℝ _ hyv)
  have hsub : segment ℝ p y ⊆ region t ∪ S := by
    intro z hz
    obtain ⟨u, hu', hzu⟩ := (hm.2.1 _).mp (hpy hz)
    by_cases he : u = t
    · exact Or.inl (he ▸ hzu)
    exact Or.inr ⟨u, hu', he, hzu⟩
  have hys : y ∈ S := by
    obtain ⟨u, hu', hyu⟩ := (hm.2.1 _).mp (subset_convexHull ℝ _ hyv)
    refine ⟨_, hu', ?_, hyu⟩
    intro e
    exact hyt (vertex_in_face hv (hm.1 _ ht).1 hyv (e ▸ hyu))
  obtain ⟨z, hz, hzt, u, hus, hne, hzu⟩ :=
    isPreconnected_closed_iff.mp (convex_segment (𝕜 := ℝ) p y).isPreconnected
      (region t) S (closed_region _) hS hsub
      ⟨p, left_mem_segment _ _ _, subset_convexHull ℝ _ hp⟩ ⟨y, right_mem_segment _ _ _, hys⟩
  have hnp : p ∉ u := fun h => hne (hu _ hus h)
  have hzf : z ∈ region (t.erase p) := by
    have hzz : z ∈ convexHull ℝ ((t : Set Point) ∩ (u : Set Point)) := by
      rw [← hm.2.2 _ ht _ hus (Ne.symm hne)]
      exact ⟨hzt, hzu⟩
    refine convexHull_mono ?_ hzz
    rintro w ⟨hwt, hwu⟩
    exact mem_erase.mpr ⟨fun e => hnp (e ▸ hwu), hwt⟩
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, hr.2⟩, hzf⟩
  rintro rfl
  exact hnp (vertex_in_face hv (hm.1 _ hus).1 hpv (by simpa using hzu))

theorem contact_at_each_site {V : Cell} {ts : List Cell} (hv : IsVertexSet V)
    (hm : IsTetrahedralization V ts) (hn : ∀ q ∈ V, ∀ F ⊆ V.erase q, F.card ≤ 3 →
      ∃ y ∈ V.erase q, ∀ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∉ region F) :
    ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u := by
  intro t ht p hp
  have hpv := (hm.1 _ ht).1 hp
  obtain ⟨u, hus, hpu, hne⟩ : ∃ u ∈ ts, p ∈ u ∧ u ≠ t := by
    by_contra! h
    have he : t.erase p ⊆ V.erase p := Finset.erase_subset_erase _ (hm.1 _ ht).1
    have hc : (t.erase p).card ≤ 3 := by
      rw [card_erase_of_mem hp, (hm.1 _ ht).2.1]
    obtain ⟨y, hy, h'⟩ := hn p hpv (t.erase p) he hc
    obtain ⟨r, hr, hz⟩ := solo_site hv hm ht hp h y hy
    exact h' _ hr hz
  obtain ⟨v, _, w, hw, e, _, hsh, _, hpw⟩ :=
    star_cut hm (fun x => x = t) ht hus rfl hne
      (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hpu)
  exact ⟨w, hw, e ▸ hsh, vertex_in_face hv (hm.1 _ hw).1 hpv hpw⟩

lemma two_contacts {V : Cell} {ts : List Cell} (hm : IsTetrahedralization V ts)
    (hp : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {t : Cell} (ht : t ∈ ts) :
    ∃ u ∈ ts, ∃ w ∈ ts, u ≠ w ∧ ShareTriangle t u ∧ ShareTriangle t w := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < t.card by rw [(hm.1 _ ht).2.1]; decide)
  obtain ⟨u, hu, he, _⟩ := hp t ht x hx
  obtain ⟨a, ha, hna⟩ : ∃ a ∈ t, a ∉ u := by
    by_contra! h
    change (t ∩ u).card = 3 at he
    rw [Finset.inter_eq_left.mpr h, (hm.1 _ ht).2.1] at he
    contradiction
  obtain ⟨w, hw, he', haw⟩ := hp t ht a ha
  exact ⟨u, hu, w, hw, fun e => hna (e ▸ haw), he, he'⟩

/-! ### Pulling at an arbitrary vertex -/

lemma beyond {W : Cell} {q y : Point} (hy : y ∈ region W) (h : q ∉ region W) :
    ∃ r : ℝ, 1 < r ∧ AffineMap.lineMap q y r ∉ region W := by
  obtain ⟨d, hd⟩ := (W.finite_toSet.isCompact_convexHull ℝ).isBounded.subset_closedBall q
  have hyq : y ≠ q := by rintro rfl; exact h hy
  have he := dist_pos.mpr hyq
  have hle := Metric.mem_closedBall.mp (hd hy)
  have hd' : 0 < d := he.trans_le hle
  let r := d / dist y q + 1
  have hr : 1 < r := lt_add_of_pos_left _ (div_pos hd' he)
  refine ⟨r, hr, ?_⟩
  intro hmem
  have hdist := Metric.mem_closedBall.mp (hd hmem)
  rw [dist_eq_norm, AffineMap.lineMap_apply, vadd_eq_add, add_sub_cancel_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (one_pos.trans hr), vsub_eq_sub, ← dist_eq_norm] at hdist
  dsimp only [r] at hdist
  rw [add_mul, div_mul_cancel₀ _ he.ne', one_mul] at hdist
  exact (lt_add_of_pos_right d he).not_ge hdist

lemma far_sign {x y : Point} (f : Point →ᵃ[ℝ] ℝ) {d r : ℝ} (hd : 0 < d) (hle : d ≤ r)
    (h : f (AffineMap.lineMap x y r) < 0) (hz : f (AffineMap.lineMap x y d) = 0) :
    0 < f x := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at h hz
  have hm := mul_neg_of_pos_of_neg hd h
  have he : (d - r) * f x < 0 := by
    linarith only [hm, congrArg (fun a : ℝ => r * a) hz]
  by_contra! hfx
  exact he.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) hfx)

lemma far_cover {W : Cell} {ts L : List Cell} {q : Point}
    (hv : IsVertexSet (insert q W)) (hq : q ∉ W)
    (hm : IsTetrahedralization W ts) (hn : ts ≠ [])
    (hL : ∀ v, v ∈ L ↔ ∃ t ∈ ts, ∃ F ⊆ t, v = insert q F ∧ IsTet (insert q W) v ∧
        ∃ f : Point →ᵃ[ℝ] ℝ, (∀ y ∈ W, 0 ≤ f y) ∧ (∀ y ∈ F, f y = 0) ∧ 0 < f q)
    {x : Point} (hx : x ∈ region (insert q W)) : ∃ v ∈ L, x ∈ region v := by
  let I := {t // t ∈ ts}
  have : Finite I := ts.finite_toSet
  choose B hB using fun k : I => cell_basis (hm.1 _ k.property)
  have hq' : q ∉ region W := fun h =>
    hq (vertex_in_face hv (Finset.subset_insert _ _) (mem_insert_self _ _) h)
  obtain ⟨u, hu⟩ := exists_mem_of_ne_nil _ hn
  have hn' : (W : Set Point).Nonempty := by
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < u.card by rw [(hm.1 u hu).2.1]; decide)
    exact ⟨p, (hm.1 _ hu).1 hp⟩
  rw [region, Finset.coe_insert, convexHull_insert hn', convexJoin_singleton_left] at hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  rw [segment_eq_image_lineMap] at hxy
  obtain ⟨r, hr, rfl⟩ := hxy
  by_contra hno
  let S := {z | ∃ t ∈ L, z ∈ region t}
  let O := (fun z : Point => AffineMap.lineMap q z r) ⁻¹' Sᶜ
  have ho : IsOpen O := by
    apply (closed_union_cells _).isOpen_compl.preimage
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  obtain ⟨t, ht0, hyt⟩ := (hm.2.1 _).mp hy
  obtain ⟨z, ⟨hzo, hzt⟩, hg⟩ := regular_ray (fun k : I => k.val) B q
    (ho.inter isOpen_interior) (inner_dense (hm.1 _ ht0) hyt ho hno)
  have hzw := (hm.2.1 z).mpr ⟨t, ht0, interior_subset hzt⟩
  obtain ⟨R, hR, hout⟩ := beyond hzw hq'
  obtain ⟨s, hs, hs', hz, hmiss⟩ := first_parameter (closed_region W) hout hzw
  let d := 1 - (1 - s) * (1 - R)
  have hd1 : 1 ≤ d := by
    dsimp only [d]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs') (sub_nonpos.mpr hR.le)]
  have hd := one_pos.trans_le hd1
  have hle : d ≤ R := by
    dsimp only [d]
    linarith only [mul_nonneg hs.le (sub_nonneg.mpr hR.le)]
  have hreg (k : I) (i j : k.val) (h : (B k).coord i (AffineMap.lineMap q z R) < 0)
      (hi : (B k).coord i (AffineMap.lineMap (AffineMap.lineMap q z R) z s) = 0)
      (hj : (B k).coord j (AffineMap.lineMap (AffineMap.lineMap q z R) z s) = 0) : i = j := by
    rw [AffineMap.lineMap_lineMap_left] at hi hj
    exact hg k i j d hd (far_sign _ hd hle h hi).ne' hi hj
  obtain ⟨k, i, hix, hfin, hck⟩ := hit_face hm B hB hs hz hmiss hreg
  rw [AffineMap.lineMap_lineMap_left] at hck
  have hiz : (B k).coord i (AffineMap.lineMap q z d) = 0 :=
    zero_off_face (hB k) (coe_subset.mpr (erase_subset i.val k.val)) hck
      (by rw [hB]; simp)
  have hpos := far_sign _ hd hle hix hiz
  have hcone := hit_cone (P := fun x => 0 < x) hm hq hL k.property (hB k) hpos.ne' hpos hfin
  let v := insert q (k.val.erase i.val)
  have hqv : q ∈ region v := subset_convexHull ℝ _ (mem_insert_self _ _)
  have hzv : AffineMap.lineMap q z d ∈ region v :=
    convexHull_mono (coe_subset.mpr (Finset.subset_insert _ _)) hck
  have hv' := (convex_convexHull ℝ _).lineMap_mem hqv hzv
    (show r / d ∈ Icc (0 : ℝ) 1 from
      ⟨div_nonneg hr.1 hd.le, (div_le_one hd).mpr (hr.2.trans hd1)⟩)
  rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ hd.ne'] at hv'
  exact hzo ⟨_, hcone, hv'⟩

/- Pulling works at any vertex, even if the other sites are coplanar. -/
theorem pull_mesh {V : Cell} (hv : IsVertexSet V) {q : Point} (hq : q ∈ V) :
    ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ ∀ t ∈ L, q ∈ t := by
  let W := V.erase q
  by_cases h : affineSpan ℝ (W : Set Point) = ⊤
  · have hw := vertex_subset hv (erase_subset q V) h
    obtain ⟨ts, hm, hn, _⟩ := mesh_exists hw
    obtain ⟨L, hd, hL, ht, he⟩ := choose_cones hm q (fun x => 0 < x)
      (fun _ _ a b => Or.inr ⟨a, b⟩)
    have heq : insert q W = V := Finset.insert_erase hq
    have hv' : IsVertexSet (insert q W) := heq ▸ hv
    have hh : IsTetrahedralization (insert q W) L := by
      refine ⟨fun t h' => (ht _ h').2, ?_, fun t h' u h'' _ => he _ h' _ h''⟩
      intro x
      constructor
      · exact far_cover hv' (Finset.notMem_erase q V) hm hn hL
      · rintro ⟨t, ht', hx⟩
        exact convexHull_mono (coe_subset.mpr (ht _ ht').2.1) hx
    refine ⟨L, heq ▸ hh, ?_, hd, fun t h' => (ht _ h').1⟩
    obtain ⟨t, h', _⟩ := (hh.2.1 q).mp (subset_convexHull ℝ _ (mem_insert_self _ _))
    intro e
    rw [e] at h'
    contradiction
  obtain ⟨L, hm, hn, hd⟩ := mesh_exists hv
  refine ⟨L, hm, hn, hd, ?_⟩
  intro t ht
  by_contra hq'
  have ht' := hm.1 t ht
  apply h
  apply span_from_tet (t := t)
  refine ⟨?_, ht'.2⟩
  exact fun p hp => mem_erase.mpr ⟨fun e => hq' (e ▸ hp), ht'.1 hp⟩

lemma no_shared_pair_twice {V : Cell} {ts : List Cell} (hm : IsTetrahedralization V ts)
    {F : Cell} (hF : F.card = 3) {t u v : Cell}
    (ht : t ∈ ts) (hu : u ∈ ts) (hv : v ∈ ts) (htf : F ⊆ t)
    (huf : F ⊆ u) (hvf : F ⊆ v) (htu : t ≠ u) (htv : t ≠ v) : u = v := by
  obtain ⟨a, ha, hna⟩ : ∃ a ∈ t, a ∉ F := by
    by_contra! h
    have hl := card_le_card (show t ⊆ F from h)
    rw [hF, (hm.1 _ ht).2.1] at hl
    contradiction
  have e : F = t.erase a := by
    apply eq_of_subset_of_card_le
    · exact fun p hp => mem_erase.mpr ⟨fun e => hna (e ▸ hp), htf hp⟩
    rw [card_erase_of_mem ha, (hm.1 _ ht).2.1, hF]
  exact unique_port hm ht hu hv htu htv ha (e ▸ huf) (e ▸ hvf)

/-! ### Ordering projected sites and bounding the number of cells in a pulling -/

lemma expose_site {V : Cell} (hv : IsVertexSet V) {q : Point} (hq : q ∈ V) :
    ∃ g : Point →ᵃ[ℝ] ℝ, g q = 0 ∧ ∀ p ∈ V.erase q, 0 < g p := by
  have he : q ∉ region (V.erase q) := by
    rw [region, Finset.coe_erase]
    exact hv.2 _ hq
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (closed_region _) he
  let g := f.toLinearMap.toAffineMap - AffineMap.const ℝ Point (f q)
  exact ⟨g, sub_self _, fun p hp =>
    sub_pos.mpr (hu.trans (hf _ (subset_convexHull ℝ _ hp)))⟩

lemma simultaneous_nonzero {ι E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Finset ι) (F : ι → E → ℝ)
    (ha : ∀ i x c y, F i (x + c • y) = F i x + c * F i y)
    (hn : ∀ i ∈ S, ∃ x, F i x ≠ 0) :
    ∃ x, ∀ i ∈ S, F i x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x, hx⟩ := ih fun j hj => hn _ (mem_insert_of_mem hj)
    obtain ⟨y, hy⟩ := hn _ (mem_insert_self i s)
    let B := (insert i s).image (fun j => -F j x / F j y)
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset B
    refine ⟨x + c • y, ?_⟩
    intro j hj h
    rw [ha] at h
    by_cases he : F j y = 0
    · have hj' : j ∈ s := (mem_insert.mp hj).resolve_left (by rintro rfl; exact hy he)
      exact hx _ hj' (by simpa [he] using h)
    · exact hc (Finset.mem_image.mpr ⟨j, hj, (div_eq_iff he).mpr (by linarith)⟩)

/- Give the rays from the apex a strict linear order on a separating
   plane. No three-site collinearity test is needed. -/
lemma sweep_order {V : Cell} (hv : IsVertexSet V) {q : Point} (hq : q ∈ V)
    {g : Point →ᵃ[ℝ] ℝ} (hg : ∀ p ∈ V.erase q, 0 < g p) :
    ∃ h : Point →ᵃ[ℝ] ℝ, h q = 0 ∧
      Set.InjOn (fun p => h p / g p) (↑(V.erase q) : Set Point) := by
  let W := V.erase q
  let S := (W ×ˢ W).filter fun p => p.1 ≠ p.2 ∧ g p.1 ≤ g p.2
  let F := fun (p : Point × Point) (f : Point →ᵃ[ℝ] ℝ) =>
    (f p.1 - f q) * g p.2 - (f p.2 - f q) * g p.1
  have ha (i : Point × Point) (x : Point →ᵃ[ℝ] ℝ) (c : ℝ) (y : Point →ᵃ[ℝ] ℝ) :
      F i (x + c • y) = F i x + c * F i y := by
    have he (p : Point) : (x + c • y) p = x p + c * y p := rfl
    simp only [F, he]
    ring
  have hn (i : Point × Point) (hi : i ∈ S) : ∃ f, F i f ≠ 0 := by
    rcases i with ⟨x, y⟩
    obtain ⟨h, hne, hle⟩ := mem_filter.mp hi
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h
    obtain ⟨f, hfx, hf⟩ := expose_site hv (mem_erase.mp hx).2
    have hfq := hf q (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hx).1, hq⟩)
    have hfy := hf y (mem_erase.mpr ⟨Ne.symm hne, (mem_erase.mp hy).2⟩)
    refine ⟨f, ne_of_lt ?_⟩
    change (f x - f q) * g y - (f y - f q) * g x < 0
    change g x ≤ g y at hle
    rw [hfx]
    linarith only [mul_nonneg hfq.le (sub_nonneg.mpr hle), mul_pos hfy (hg x hx)]
  obtain ⟨f, hf⟩ := simultaneous_nonzero S F ha hn
  let h := f - AffineMap.const ℝ Point (f q)
  have hh (p : Point) : h p = f p - f q := rfl
  refine ⟨h, sub_self _, ?_⟩
  intro x hx y hy e
  by_contra hne
  have he : h x * g y = h y * g x :=
    (div_eq_div_iff (hg _ hx).ne' (hg _ hy).ne').mp e
  rw [hh, hh] at he
  rcases le_total (g x) (g y) with hle | hle
  · exact hf (x,y) (mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hne, hle⟩)
      (sub_eq_zero.mpr he)
  · exact hf (y,x) (mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩, Ne.symm hne, hle⟩)
      (sub_eq_zero.mpr he.symm)

lemma inner_pos {V t : Cell} (ht : IsTet V t) (f : Point →ᵃ[ℝ] ℝ)
    (hn : ∀ v ∈ t, 0 ≤ f v) (hf : f ≠ 0)
    {z : Point} (hz : z ∈ interior (region t)) : 0 < f z := by
  have hzt := interior_subset hz
  refine lt_of_le_of_ne (affine_nonneg_hull f hn hzt) ?_
  intro he
  apply hf
  obtain ⟨b, hb⟩ := cell_basis ht
  rw [region, ← cell_range hb, b.interior_convexHull] at hz
  apply AffineMap.ext_on b.tot
  rintro _ ⟨i, rfl⟩
  exact on_zero_face hb hzt f hn he.symm (show 0 < b.coord i z from hz i).ne'

lemma inner_slice {V t : Cell} (ht : IsTet V t) (f : Point →ᵃ[ℝ] ℝ)
    {x y : Point} (hx : x ∈ t) (hy : y ∈ t) (hfx : f x < 0) (hfy : 0 < f y) :
    ∃ z ∈ interior (region t), f z = 0 := by
  have hco := f.continuous_of_finiteDimensional
  obtain ⟨u, hu, hut⟩ := inner_dense ht (subset_convexHull ℝ _ hx)
    (isOpen_lt hco (continuous_const (y := (0 : ℝ)))) hfx
  obtain ⟨v, hv, hvt⟩ := inner_dense ht (subset_convexHull ℝ _ hy)
    (isOpen_lt (continuous_const (y := (0 : ℝ))) hco) hfy
  change f u < 0 at hu
  change 0 < f v at hv
  let s := -f u / (f v - f u)
  have hd : 0 < f v - f u := by linarith
  have hs : s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (neg_nonneg.mpr hu.le) hd.le, (div_le_one hd).mpr (by linarith)⟩
  refine ⟨AffineMap.lineMap u v s, (convex_convexHull ℝ _).interior.lineMap_mem hut hvt hs, ?_⟩
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  dsimp only [s]
  field_simp
  ring

lemma list_four {V t : Cell} (ht : IsTet V t)
    {q p x y : Point} (hq : q ∈ t) (hp : p ∈ t) (hne : p ≠ q)
    (f : Point →ᵃ[ℝ] ℝ) (hfq : f q = 0) (hfp : f p = 0)
    (hx : x ∈ t) (hy : y ∈ t) (hfx : f x < 0) (hfy : 0 < f y) :
    t = {q,p,x,y} := by
  have hxq : q ≠ x := fun h => hfx.ne (h ▸ hfq)
  have hxp : p ≠ x := fun h => hfx.ne (h ▸ hfp)
  have hyq : q ≠ y := fun h => hfy.ne' (h ▸ hfq)
  have hyp : p ≠ y := fun h => hfy.ne' (h ▸ hfp)
  have hxy : x ≠ y := fun h => hfy.not_ge (h ▸ hfx.le)
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · simp [Finset.insert_subset_iff, hq, hp, hx, hy]
  · have he : ({q,p,x,y} : Cell).card = 4 :=
      Finset.card_eq_four.mpr ⟨q,p,x,y, Ne.symm hne, hxq, hyq, hxp, hyp, hxy, rfl⟩
    rw [he, ht.2.1]

lemma slice_rank {V t : Cell} (ht : IsTet V t)
    {q p x y : Point} (hq : q ∈ t) (hp : p ∈ t) (hne : p ≠ q)
    (f : Point →ᵃ[ℝ] ℝ) (hfq : f q = 0) (hfp : f p = 0)
    (hx : x ∈ t) (hy : y ∈ t) (hfx : f x < 0) (hfy : 0 < f y) :
    ∃ L : Point → ℝ, ∀ g : Point →ᵃ[ℝ] ℝ, g q = 0 → g p = 0 →
      ∃ a : ℝ, ∀ z, f z = 0 → g z = a * L z := by
  obtain ⟨b, hb⟩ := cell_basis ht
  let i : t := ⟨x, hx⟩
  refine ⟨b.coord i, ?_⟩
  intro g gq gp
  let k := g - (g y / f y) • f
  have hk (z : Point) : k z = g z - g y / f y * f z := rfl
  have he := list_four ht hq hp hne f hfq hfp hx hy hfx hfy
  have h0 (j : t) (h : i ≠ j) : k (b j) = 0 := by
    rw [hk, hb]
    have hj : j.val ∈ ({q,p,x,y} : Cell) := (show t ⊆ {q,p,x,y} by rw [he]) j.property
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with hj | hj | hj | hj
    · rw [hj, hfq, gq, mul_zero, sub_zero]
    · rw [hj, hfp, gp, mul_zero, sub_zero]
    · exact (h (Subtype.ext hj.symm)).elim
    · rw [hj, div_mul_cancel₀ _ hfy.ne', sub_self]
  refine ⟨k (b i), ?_⟩
  intro z hz
  have h := scalar_coord b k i h0 z
  rwa [hk, hz, mul_zero, sub_zero] at h

lemma opposite_half {V t u : Cell} {ts : List Cell} {q p x y : Point}
    (hm : IsTetrahedralization V ts) (ht : t ∈ ts) (hu : u ∈ ts) (hne : t ≠ u)
    (hqt : q ∈ t) (hqu : q ∈ u) (hpt : p ∈ t) (hpu : p ∈ u)
    {f : Point →ᵃ[ℝ] ℝ} {L : Point → ℝ} (hL : ∀ g : Point →ᵃ[ℝ] ℝ, g q = 0 → g p = 0 →
      ∃ a : ℝ, ∀ z, f z = 0 → g z = a * L z)
    (hx : x ∈ interior (region t)) (hy : y ∈ interior (region u))
    (hfx : f x = 0) (hfy : f y = 0) :
    (0 < L x ↔ ¬0 < L y) := by
  obtain ⟨g, hg, hg'⟩ := exact_separator (hm.1 _ ht) (hm.1 _ hu) (hm.2.2 _ ht _ hu hne)
  have hg0 : g ≠ 0 := by
    intro e
    apply hne
    refine eq_of_subset_of_card_le ?_ (by rw [(hm.1 _ ht).2.1, (hm.1 _ hu).2.1])
    exact fun p hp => (hg p hp).2 (by rw [e]; rfl)
  have gx := inner_pos (hm.1 _ ht) g (fun _ h => (hg _ h).1) hg0 hx
  have gy : g y < 0 := neg_pos.mp
    (inner_pos (hm.1 _ hu) (-g) (fun _ h => neg_nonneg.mpr (hg' _ h).1)
      (neg_ne_zero.mpr hg0) hy)
  obtain ⟨a, ha⟩ := hL g (le_antisymm (hg' _ hqu).1 (hg _ hqt).1)
    (le_antisymm (hg' _ hpu).1 (hg _ hpt).1)
  rw [ha _ hfx] at gx
  rw [ha _ hfy] at gy
  rcases mul_pos_iff.mp gx with h | h <;> rcases mul_neg_iff.mp gy with k | k <;>
    constructor <;> intro <;> linarith

lemma same_half {q p x y : Point} {f : Point →ᵃ[ℝ] ℝ} {L : Point → ℝ}
    (hL : ∀ g : Point →ᵃ[ℝ] ℝ, g q = 0 → g p = 0 →
      ∃ a : ℝ, ∀ z, f z = 0 → g z = a * L z)
    (g : Point →ᵃ[ℝ] ℝ) (hgq : g q = 0) (hgp : g p = 0)
    (hfx : f x = 0) (hfy : f y = 0) (gx : 0 < g x) (gy : 0 < g y) :
    (0 < L x ↔ 0 < L y) := by
  obtain ⟨a, ha⟩ := hL g hgq hgp
  rw [ha _ hfx] at gx
  rw [ha _ hfy] at gy
  rcases mul_pos_iff.mp gx with h | h <;> rcases mul_pos_iff.mp gy with k | k <;>
    constructor <;> intro <;> linarith

/- A plane through an edge cuts at most two incident tetrahedra in
   their interiors. A supporting plane at that edge reduces this to one. -/
theorem slice_bound {V : Cell} {ts : List Cell} {q p : Point} {S : Finset Cell}
    (hm : IsTetrahedralization V ts) (hne : p ≠ q)
    (f : Point →ᵃ[ℝ] ℝ) (hfq : f q = 0) (hfp : f p = 0)
    (hS : ∀ t ∈ S, t ∈ ts ∧ q ∈ t ∧ p ∈ t ∧ (∃ x ∈ t, ∃ y ∈ t, f x < 0 ∧ 0 < f y)) :
    S.card ≤ 2 ∧ ((∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y) → S.card ≤ 1) := by
  rcases S.eq_empty_or_nonempty with e | ⟨t, ht⟩
  · simp [e]
  obtain ⟨hts, hq, hp, x, hx, y, hy, hfx, hfy⟩ := hS _ ht
  obtain ⟨L, hL⟩ := slice_rank (hm.1 _ hts) hq hp hne f hfq hfp hx hy hfx hfy
  have h (u : S) : ∃ z ∈ interior (region u.val), f z = 0 := by
    obtain ⟨hu, _, _, r, hr, s, hs, hr', hs'⟩ := hS _ u.property
    exact inner_slice (hm.1 _ hu) f hr hs hr' hs'
  choose z hz hz' using h
  have hop (u v : S) (huv : u.val ≠ v.val) : 0 < L (z u) ↔ ¬0 < L (z v) := by
    obtain ⟨hu, hqu, hpu, _⟩ := hS _ u.property
    obtain ⟨hv, hqv, hpv, _⟩ := hS _ v.property
    exact opposite_half hm hu hv huv hqu hqv hpu hpv hL (hz u) (hz v) (hz' u) (hz' v)
  constructor
  · have hle : (S.erase t).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      obtain ⟨hut, hu'⟩ := mem_erase.mp hu
      obtain ⟨hvt, hv'⟩ := mem_erase.mp hv
      by_contra huv
      have h1 := hop ⟨u, hu'⟩ ⟨t, ht⟩ hut
      have h2 := hop ⟨v, hv'⟩ ⟨t, ht⟩ hvt
      have h3 := hop ⟨u, hu'⟩ ⟨v, hv'⟩ huv
      tauto
    rw [card_erase_of_mem ht] at hle
    omega
  · rintro ⟨g, hg, hgq, hgp, hnn⟩
    have hp' (u : S) : 0 < g (z u) := by
      have htu := hm.1 _ (hS _ u.property).1
      exact inner_pos htu g (fun _ h => hnn _ (htu.1 h)) hg (hz u)
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra huv
    have h1 := hop ⟨u, hu⟩ ⟨v, hv⟩ huv
    have h2 := same_half hL g hgq hgp (hz' ⟨u,hu⟩) (hz' ⟨v,hv⟩)
      (hp' ⟨u,hu⟩) (hp' ⟨v,hv⟩)
    tauto

lemma slope_form {V : Cell} {q : Point} {g : Point →ᵃ[ℝ] ℝ}
    (hgq : g q = 0) (hg : ∀ p ∈ V.erase q, 0 < g p)
    {h : Point →ᵃ[ℝ] ℝ} (hh : h q = 0) {p : Point} (hp : p ∈ V.erase q) :
    ∃ f : Point →ᵃ[ℝ] ℝ, f q = 0 ∧ f p = 0 ∧
      ∀ x ∈ V.erase q, (f x < 0 ↔ h x / g x < h p / g p) ∧
        (0 < f x ↔ h p / g p < h x / g x) := by
  let f := h - (h p / g p) • g
  have hf (y : Point) : f y = h y - h p / g p * g y := rfl
  refine ⟨f, by rw [hf, hh, hgq, mul_zero, sub_zero],
    by rw [hf, div_mul_cancel₀ _ (hg _ hp).ne', sub_self], ?_⟩
  intro x hx
  rw [hf, sub_neg, sub_pos, div_lt_iff₀ (hg _ hx), lt_div_iff₀ (hg _ hx)]
  exact ⟨Iff.rfl, Iff.rfl⟩

lemma middle_exists {W : Cell} {l : Point → ℝ}
    (hinj : Set.InjOn l (W : Set Point)) (hc : 3 ≤ W.card) :
    ∃ a ∈ W, ∃ p ∈ W, ∃ b ∈ W, l a < l p ∧ l p < l b ∧
      ∀ x ∈ W, l a ≤ l x ∧ l x ≤ l b := by
  have hn := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image W l hn
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image W l hn
  obtain ⟨p, hp, hne⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({a,b} : Cell)) (t := W) (by
      have h := Finset.card_insert_le a ({b} : Cell)
      rw [Finset.card_singleton] at h
      omega)
  refine ⟨a, ha, p, hp, b, hb, lt_of_le_of_ne (hmin p hp) ?_,
    lt_of_le_of_ne (hmax p hp) ?_, fun x h => ⟨hmin x h, hmax x h⟩⟩
  · intro e
    exact hne (mem_insert.mpr (Or.inl (hinj ha hp e).symm))
  · intro e
    exact hne (mem_insert_of_mem (mem_singleton.mpr (hinj hp hb e)))

lemma sum_slices {W F : Cell} {a b : Point} (S : Point → Finset Cell)
    (hf : F ⊆ W) (ha : a ∈ W) (hb : b ∈ W) (hne : a ≠ b) (hsa : S a = ∅)
    (hsb : S b = ∅) (hs : ∀ p ∈ W, (S p).card ≤ 2 ∧ (p ∈ F → (S p).card ≤ 1)) :
    (W.biUnion S).card + F.card + 2 ≤ W.card * 2 := by
  have h (p : Point) (hp : p ∈ W) :
      (S p).card + (if p ∈ F then 1 else 0) +
        (if p = a then 1 else 0) + (if p = b then 1 else 0) ≤ 2 := by
    obtain ⟨h1, h2⟩ := hs p hp
    by_cases he : p = a
    · subst p
      simp only [hsa, Finset.card_empty, if_neg hne]
      split <;> decide
    by_cases he' : p = b
    · subst p
      simp only [hsb, Finset.card_empty, if_neg (Ne.symm hne)]
      split <;> decide
    rw [if_neg he, if_neg he', add_zero, add_zero]
    split
    · next h' => exact Nat.add_le_add_right (h2 h') 1
    exact h1
  have he := sum_le_sum h
  have hF : W.filter (fun x => x ∈ F) = F := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hf]
  simp only [Finset.sum_add_distrib] at he
  rw [Finset.sum_boole (fun p => p ∈ F), hF, Nat.cast_id] at he
  simp [ha, hb] at he
  have hle : (W.biUnion S).card ≤ ∑ p ∈ W, (S p).card := Finset.card_biUnion_le
  omega

/- In a pulling, charge each cell to the median of its three outer slopes.
   The extreme slopes collect nothing. All other slopes collect at most two,
   and at most one if the corresponding line is a supporting line. -/
theorem pull_charges {V : Cell} {q : Point} {ts : List Cell}
    (hv : IsVertexSet V) (hq : q ∈ V)
    (hm : IsTetrahedralization V ts) (hd : ts.Nodup) (hpull : ∀ t ∈ ts, q ∈ t) :
    let F := (V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    F.Nonempty ∧ ts.length + F.card + 4 ≤ V.card * 2 := by
  intro F
  let W := V.erase q
  have hc : W.card = V.card - 1 := card_erase_of_mem hq
  have hv4 := vertex_count hv
  obtain ⟨g, hgq, hg⟩ := expose_site hv hq
  obtain ⟨h, hh, hi⟩ := sweep_order hv hq hg
  let l := fun p => h p / g p
  obtain ⟨a, ha, p, hp, b, hb, hap, hpb, hbounds⟩ :=
    middle_exists (l := l) hi (by change 3 ≤ W.card; omega)
  have hab : a ≠ b := fun e => (hap.trans hpb).ne (congrArg l e)
  constructor
  · obtain ⟨f, hfq, hfa, hform⟩ := slope_form hgq hg hh ha
    refine ⟨a, mem_filter.mpr ⟨ha, f, ?_, hfq, hfa, ?_⟩⟩
    · exact fun e => ((hform p hp).2.mpr hap).ne' (by rw [e]; rfl)
    intro x hx
    by_cases he : x = q
    · rw [he, hfq]
    have hx' := mem_erase.mpr ⟨he,hx⟩
    exact not_lt.mp fun e => (hbounds x hx').1.not_gt ((hform x hx').1.mp e)
  let S := fun z => ts.toFinset.filter fun t =>
    z ∈ t ∧ ∃ x ∈ t.erase q, ∃ y ∈ t.erase q, l x < l z ∧ l z < l y
  have sub (t : Cell) (ht : t ∈ ts.toFinset) : t.erase q ⊆ W :=
    Finset.erase_subset_erase _ (hm.1 _ (mem_toFinset.mp ht)).1
  have hs (z : Point) (hz : z ∈ W) : (S z).card ≤ 2 ∧ (z ∈ F → (S z).card ≤ 1) := by
    obtain ⟨f, hfq, hfz, hform⟩ := slope_form hgq hg hh hz
    have h' := slice_bound (S := S z) hm (mem_erase.mp hz).1 f hfq hfz (by
      intro t ht
      obtain ⟨ht', hzt, x, hx, y, hy, hl, hr⟩ := mem_filter.mp ht
      have hts := mem_toFinset.mp ht'
      exact ⟨hts, hpull t hts, hzt, x, (mem_erase.mp hx).2, y,
        (mem_erase.mp hy).2, (hform x (sub _ ht' hx)).1.mpr hl,
        (hform y (sub _ ht' hy)).2.mpr hr⟩)
    exact ⟨h'.1, fun hF => h'.2 (mem_filter.mp hF).2⟩
  have hsa : S a = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨hts, _, x, hx, _, _, hl, _⟩ := mem_filter.mp ht
    exact (hbounds x (sub t hts hx)).1.not_gt hl
  have hsb : S b = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨hts, _, _, _, y, hy, _, hr⟩ := mem_filter.mp ht
    exact (hbounds y (sub t hts hy)).2.not_gt hr
  have hsum := sum_slices (W := W) (F := F) S (filter_subset _ _) ha hb hab hsa hsb hs
  have hsub : ts.toFinset ⊆ W.biUnion S := by
    intro t ht
    have hts := mem_toFinset.mp ht
    have hc3 : 3 ≤ (t.erase q).card := by
      rw [card_erase_of_mem (hpull t hts), (hm.1 _ hts).2.1]
    obtain ⟨x, hx, z, hz, y, hy, hl, hr, _⟩ :=
      middle_exists (l := l) (hi.mono (coe_subset.mpr (sub t ht))) hc3
    exact Finset.mem_biUnion.mpr ⟨z, sub _ ht hz, mem_filter.mpr
      ⟨ht, (mem_erase.mp hz).2, x, hx, y, hy, hl, hr⟩⟩
  have he := card_le_card hsub
  rw [List.toFinset_card_of_nodup hd] at he
  omega

lemma not_self {t V : Cell} (ht : IsTet V t) : ¬ShareTriangle t t := by
  unfold ShareTriangle
  rw [Finset.inter_self, ht.2.1]
  decide

theorem pull_degree {V : Cell} {q : Point} {ts : List Cell}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t) {t : Cell} (ht : t ∈ ts)
    (K : List Cell) (hd : K.Nodup) (hK : ∀ u ∈ K, u ∈ ts ∧ ShareTriangle t u) :
    K.length ≤ 3 := by
  have ht' := hm.1 _ ht
  have h (u : K.toFinset) : ∃ a ∈ t.erase q, a ∉ u.val ∧ t.erase a ⊆ u.val := by
    obtain ⟨hu, he⟩ := hK _ (mem_toFinset.mp u.property)
    obtain ⟨a, ha, hn⟩ : ∃ a ∈ t, a ∉ u.val := by
      by_contra! hs
      have eq := eq_of_subset_of_card_le (show t ⊆ u.val from fun _ h' => hs _ h')
        (by rw [ht'.2.1, (hm.1 _ hu).2.1])
      exact not_self ht' (eq.symm ▸ he)
    exact ⟨a, mem_erase.mpr ⟨by rintro rfl; exact hn (hpull _ hu), ha⟩, hn,
      shared_face ht' he ha hn⟩
  choose a ha hn hf using h
  have hinj : Function.Injective a := by
    intro u v he
    apply Subtype.ext
    have hu := (hK _ (mem_toFinset.mp u.property)).1
    have hv := (hK _ (mem_toFinset.mp v.property)).1
    have hut : t ≠ u.val := fun e => hn u (e ▸ (mem_erase.mp (ha u)).2)
    have hvt : t ≠ v.val := fun e => hn v (e ▸ (mem_erase.mp (ha v)).2)
    exact unique_port hm ht hu hv hut hvt (mem_erase.mp (ha u)).2 (hf u) (he.symm ▸ hf v)
  have hle := Fintype.card_le_of_injective (fun u => (⟨a u, ha u⟩ : t.erase q))
    (fun _ _ he => hinj (congrArg Subtype.val he))
  rw [Fintype.card_coe, Fintype.card_coe, List.toFinset_card_of_nodup hd,
    card_erase_of_mem (hpull _ ht), ht'.2.1] at hle
  exact hle

/-! ### Shared and exposed faces of a pulling -/

lemma shared_omit {V t u : Cell} (ht : IsTet V t) (h : ShareTriangle t u) :
    ∃ a ∈ t, a ∉ u := by
  by_contra! h'
  change (t ∩ u).card = 3 at h
  rw [Finset.inter_eq_left.mpr h', ht.2.1] at h
  contradiction

lemma outside_form {V : Cell} {q : Point} {ts : List Cell}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    {t : Cell} (ht : t ∈ ts) :
    ∃ f : Point →ᵃ[ℝ] ℝ, 0 < f q ∧ (∀ p ∈ t, p ≠ q → f p = 0) ∧ ∀ v ∈ V, 0 ≤ f v := by
  refine (wall_of_mesh hm _ ht _ (hpull _ ht)).resolve_right ?_
  rintro ⟨u, hu, h, _⟩
  exact h (hpull _ hu)

lemma wall_ratio {V t : Cell} (ht : IsTet V t) {q p a b : Point}
    (hq : q ∈ t) (he : t = {q,p,a,b})
    (f g : Point →ᵃ[ℝ] ℝ) (fp : f p = 0) (fa : f a = 0) (fb : f b = 0)
    (gp : g p = 0) (ga : g a = 0) (gb : g b = 0) (x y : Point) :
    f x * g y = f y * g x := by
  obtain ⟨B, hB⟩ := cell_basis ht
  let i : t := ⟨q,hq⟩
  have h (l : Point →ᵃ[ℝ] ℝ) (lp : l p = 0) (la : l a = 0) (lb : l b = 0)
      (j : t) (hne : i ≠ j) : l (B j) = 0 := by
    rw [hB]
    have hj : j.val ∈ ({q,p,a,b} : Cell) := (show t ⊆ {q,p,a,b} by rw [he]) j.property
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with e | e | e | e
    · exact (hne (Subtype.ext e.symm)).elim
    · rwa [e]
    · rwa [e]
    · rwa [e]
  rw [scalar_coord B f i (h f fp fa fb) x, scalar_coord B f i (h f fp fa fb) y,
    scalar_coord B g i (h g gp ga gb) x, scalar_coord B g i (h g gp ga gb) y]
  ring

/-! ### Endpoint and internal constraints on a longest path -/

lemma cycle_terminal {α : Type} {A : α → α → Prop} {P : List α} (hc : P.IsChain A)
    (he : ∀ x ∈ P.getLast?, ∀ y ∈ P.head?, A x y) {t : α} (ht : t ∈ P) :
    ∃ K, (t :: K).Perm P ∧ (t :: K).IsChain A := by
  obtain ⟨U,T,rfl⟩ := List.mem_iff_append.mp ht
  obtain ⟨hu, ht, _⟩ := List.isChain_append.mp hc
  refine ⟨T ++ U, List.perm_append_comm (l₁ := t :: T), ht.append hu ?_⟩
  intro x hx y hy
  apply he
  · change (U ++ t :: T).getLast? = some x
    rw [List.getLast?_append, hx]
    rfl
  · change (U ++ t :: T).head? = some y
    rw [List.head?_append, hy]
    rfl

lemma ends_closed {α : Type} {W : Finset α} {A : α → α → Prop}
    {P : List α} (hs : ∀ x ∈ P, x ∈ W) (hd : P.Nodup) (hc : P.IsChain A)
    (hm : ∀ K : List α, (∀ x ∈ K, x ∈ W) → K.Nodup → K.IsChain A → K.length ≤ P.length)
    {x y : α} (hx : x ∈ W) (hy : y ∈ P.head?) (hxy : A x y) : x ∈ P := by
  obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp hy
  by_contra hn
  have h := hm (x :: y :: T) (fun z hz => (mem_cons.mp hz).elim
    (fun e => e.symm ▸ hx) (hs _)) (List.nodup_cons.mpr ⟨hn,hd⟩)
    (isChain_cons_cons.mpr ⟨hxy,hc⟩)
  exact Nat.not_succ_le_self _ h

lemma ends_open {α : Type} {W : Finset α} {A : α → α → Prop}
    {P : List α} (hs : ∀ x ∈ P, x ∈ W) (hd : P.Nodup) (hc : P.IsChain A)
    (hm : ∀ K : List α, (∀ x ∈ K, x ∈ W) → K.Nodup → K.IsChain A → K.length ≤ P.length)
    {x p : α} (hx : x ∈ W) (hxp : x ∉ P) (hp : p ∈ P) (ha : A x p)
    (he : ∀ u ∈ P.getLast?, ∀ v ∈ P.head?, A u v) : False := by
  obtain ⟨L, hL, hch⟩ := cycle_terminal hc he hp
  apply hxp
  exact hL.mem_iff.mp (ends_closed (P := p :: L) (fun z hz => hs z (hL.mem_iff.mp hz))
    (hL.nodup_iff.mpr hd) hch (fun K s d c => (hm K s d c).trans_eq hL.length_eq.symm)
    hx (by simp) ha)

lemma ends_inside {α : Type} {W : Finset α} {A : α → α → Prop} (sym : ∀ {x y}, A x y → A y x)
    {P : List α} (hs : ∀ x ∈ P, x ∈ W) (hd : P.Nodup) (hc : P.IsChain A)
    (hm : ∀ K : List α, (∀ x ∈ K, x ∈ W) → K.Nodup → K.IsChain A → K.length ≤ P.length) :
    (∀ x ∈ W, ∀ y ∈ P.head?, A y x → x ∈ P) ∧
    (∀ x ∈ W, ∀ y ∈ P.getLast?, A y x → x ∈ P) := by
  constructor
  · exact fun _ h _ e r => ends_closed hs hd hc hm h e (sym r)
  intro x hx y hy he
  apply List.mem_reverse.mp
  exact ends_closed (P := P.reverse) (fun _ h => hs _ (List.mem_reverse.mp h))
    ((List.reverse_perm P).nodup_iff.mpr hd)
    (List.isChain_reverse.mpr (hc.imp (fun _ _ e => sym e)))
    (by rw [List.length_reverse]; exact hm) hx
    (by rwa [List.head?_reverse]) (sym he)

/- Use indices 1,...,k for a longest path. Give the first external
   neighbor index zero. Its second contact can either be on the path
   or be one extra vertex with index k+1. -/
lemma label_extension {α : Type} {W : Finset α} {A : α → α → Prop} {P : List α} (hs : ∀ z ∈ P, z ∈ W)
    (hd : P.Nodup) (h0 : ∀ x ∈ W, ¬A x x) (h2 : ∀ z ∈ W, ∀ p, ∃ y ∈ W, y ≠ p ∧ A z y)
    {x p : α} (hx : x ∈ W) (hxP : x ∉ P) (hp : p ∈ P) (hxp : A x p) :
    ∃ (t : ℕ → α) (i j : ℕ), t 0 = x ∧ (∀ m (h : m < P.length), t (m+1) = P[m]) ∧
      (∀ z, z ≤ P.length ∨ z = j → t z ∈ W) ∧
      (∀ z w, (z ≤ P.length ∨ z = j) → (w ≤ P.length ∨ w = j) → t z = t w → z = w) ∧
      0 < i ∧ i < j ∧ j ≤ P.length + 1 ∧ j < W.card ∧ P.length < W.card ∧
      A x (t i) ∧ A x (t j) := by
  obtain ⟨y,hy,hyp,hxy⟩ := h2 x hx p
  have hny : y ≠ x := fun e => h0 x hx (e ▸ hxy)
  let T := if y ∈ P then [] else [y]
  let L := (x :: P) ++ T
  have hmem : ∀ z ∈ L, z ∈ W := by
    intro z hz
    rcases mem_append.mp hz with h | h
    · exact (mem_cons.mp h).elim (fun e => e.symm ▸ hx) (hs z)
    by_cases e : y ∈ P
    · simp [T,e] at h
    have e' : z = y := by simpa [T,e] using h
    exact e'.symm ▸ hy
  have hd' : L.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨hxP,hd⟩, ?_, ?_⟩
    · unfold T
      split <;> simp
    intro z hz w hw e
    subst w
    by_cases hh : y ∈ P
    · simp [T,hh] at hw
    have e' : z = y := by simpa [T,hh] using hw
    subst z
    exact hh ((mem_cons.mp hz).resolve_left hny)
  have hsize := size_bound hmem hd'
  have hlow : P.length < L.length := by simp [L]
  have hhigh : L.length ≤ P.length + 2 := by
    unfold L T
    split <;> simp
  let t := fun i : ℕ => L[i]?.getD x
  have ht (i : ℕ) (hi : i < L.length) : t i = L[i] := by
    simp [t,List.getElem?_eq_getElem hi]
  have he0 : t 0 = x := by
    rw [ht _ (by omega), List.getElem_append_left (by simp)]
    rfl
  have iny : y ∈ L := by
    by_cases hh : y ∈ P <;> simp [L,T,hh]
  obtain ⟨l,hl,hpl⟩ := List.mem_iff_getElem.mp
    (show p ∈ L by simp [L,hp])
  obtain ⟨r,hr,hyr⟩ := List.mem_iff_getElem.mp iny
  have hpl' := (ht l hl).trans hpl
  have hyr' := (ht r hr).trans hyr
  have hl0 : l ≠ 0 := by rintro rfl; exact hxP ((hpl'.symm.trans he0) ▸ hp)
  have hr0 : r ≠ 0 := by rintro rfl; exact hny (hyr'.symm.trans he0)
  have hrl : r ≠ l := by rintro rfl; exact hyp (hyr'.symm.trans hpl')
  have hmax : max l r < L.length := max_lt hl hr
  have hsub (z : ℕ) (hz : z ≤ P.length ∨ z = max l r) : z < L.length := by omega
  refine ⟨t,min l r,max l r,he0,?_,?_,?_,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro m hm
    rw [ht _ (by omega),List.getElem_append_left (by simp [hm]), List.getElem_cons_succ]
  · intro z hz
    rw [ht z (hsub _ hz)]
    exact hmem _ (List.getElem_mem _)
  · intro z w hz hw e
    rw [ht z (hsub _ hz), ht w (hsub _ hw)] at e
    exact hd'.getElem_inj_iff.mp e
  · rcases le_total l r with h | h
    · rwa [min_eq_left h, hpl']
    rwa [min_eq_right h, hyr']
  · rcases le_total l r with h | h
    · rwa [max_eq_right h, hyr']
    rwa [max_eq_left h, hpl']

lemma labelled_path {α : Type} {W : Finset α} {A : α → α → Prop}
    {P : List α} {t : ℕ → α} {j : ℕ}
    (ht : ∀ z, z ≤ P.length ∨ z = j → t z ∈ W)
    (hinj : ∀ z w, (z ≤ P.length ∨ z = j) → (w ≤ P.length ∨ w = j) → t z = t w → z = w)
    (hc : P.IsChain A)
    (hm : ∀ K : List α, (∀ x ∈ K, x ∈ W) → K.Nodup → K.IsChain A → K.length ≤ P.length)
    (he : ∀ m (h : m < P.length), t (m+1) = P[m]) :
    (∀ m, 1 ≤ m → m < P.length → A (t m) (t (m+1))) ∧
    (∀ L : List ℕ, L.length = P.length + 1 → L.Nodup → (∀ x ∈ L, x ≤ P.length ∨ x = j) →
      L.IsChain (fun z w => A (t z) (t w)) → False) := by
  constructor
  · intro m hm' h
    obtain _ | m := m
    · omega
    rw [he m (by omega), he (m+1) h]
    exact hc.getElem m h
  intro L hL hd hsub hl
  have h := hm (L.map t) (by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact ht i (hsub _ hi)) (hd.map_on (fun i hi k hk => hinj _ _ (hsub _ hi) (hsub _ hk)))
    ((List.isChain_map t).mpr hl)
  rw [List.length_map,hL] at h
  exact Nat.not_succ_le_self _ h

lemma endpoint_data {α : Type} {W : Finset α} {A : α → α → Prop} (sym : ∀ {x y}, A x y → A y x)
    (h0 : ∀ x ∈ W, ¬A x x) (h2 : ∀ z ∈ W, ∀ p, ∃ y ∈ W, y ≠ p ∧ A z y)
    {P : List α} (hs : ∀ x ∈ P, x ∈ W) (hd : P.Nodup) (hc : P.IsChain A)
    (hm : ∀ K : List α, (∀ x ∈ K, x ∈ W) → K.Nodup → K.IsChain A → K.length ≤ P.length)
    {x p : α} (hx : x ∈ W) (hxP : x ∉ P) (hp : p ∈ P) (hxp : A x p)
    {t : ℕ → α} (he : ∀ m (h : m < P.length), t (m+1) = P[m]) :
    (∀ z ∈ W, z ∉ P → ¬A z (t 1) ∧ ¬A z (t P.length)) ∧
    ∃ a b : ℕ, 3 ≤ a ∧ a < P.length ∧ 2 ≤ b ∧ b+1 < P.length ∧
      A (t 1) (t a) ∧ A (t P.length) (t b) := by
  have hp' : P ≠ [] := by rintro rfl; contradiction
  have hk := List.length_pos_iff.mpr hp'
  have hstart : P.head? = some (t 1) := by
    rw [List.head?_eq_some_head hp', he 0 hk, List.getElem_zero]
  have hend : P.getLast? = some (t P.length) := by
    have h := he (P.length - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h
    rw [List.getLast?_eq_some_getLast hp', List.getLast_eq_getElem, h]
  have hn : ¬A (t 1) (t P.length) := by
    intro e
    apply ends_open hs hd hc hm hx hxP hp hxp
    simp [hstart,hend,sym e]
  obtain ⟨hL,hR⟩ := ends_inside sym hs hd hc hm
  have hnw (z : ℕ) (hz : 0 < z) (hz' : z ≤ P.length) : t z ∈ W := by
    obtain _ | z := z
    · omega
    rw [he z (by omega)]
    exact hs _ (List.getElem_mem _)
  have hix (y : α) (hy : y ∈ P) : ∃ m : ℕ, 1 ≤ m ∧ m ≤ P.length ∧ y = t m := by
    obtain ⟨m, hm', rfl⟩ := List.mem_iff_getElem.mp hy
    exact ⟨m+1, by omega, by omega, (he m hm').symm⟩
  constructor
  · intro z hz he'
    exact ⟨fun e => he' (hL z hz _ hstart (sym e)), fun e => he' (hR z hz _ hend (sym e))⟩
  have hl := hnw 1 Nat.one_pos hk
  have hr := hnw _ hk le_rfl
  obtain ⟨u,hu,hnu,eu⟩ := h2 (t 1) hl (t 2)
  obtain ⟨v,hv,hnv,ev⟩ := h2 (t P.length) hr (t (P.length-1))
  obtain ⟨a,ha,ha',rfl⟩ := hix u (hL u hu _ hstart eu)
  obtain ⟨b,hb,hb',rfl⟩ := hix v (hR v hv _ hend ev)
  have ha1 : a ≠ 1 := fun e => h0 _ hl (e ▸ eu)
  have ha2 : a ≠ 2 := fun e => hnu (congrArg t e)
  have hak : a ≠ P.length := fun e => hn (e ▸ eu)
  have hbk : b ≠ P.length := fun e => h0 _ hr (e ▸ ev)
  have hb1 : b ≠ 1 := fun e => hn (sym (e ▸ ev))
  have hb2 : b ≠ P.length-1 := fun e => hnv (congrArg t e)
  exact ⟨a,b,by omega, by omega, by omega, by omega, eu, ev⟩

lemma internal_capacity {α : Type} {W : Finset α} {A : α → α → Prop} (sym : ∀ {x y}, A x y → A y x)
    (h3 : ∀ z ∈ W, ∀ L : List α, L.Nodup → (∀ y ∈ L, y ∈ W ∧ A z y) → L.length ≤ 3) {t : ℕ → α} {k : ℕ}
    (ht : ∀ z, z ≤ k → t z ∈ W)
    (hi : ∀ z w, z ≤ k → w ≤ k → t z = t w → z = w)
    (hpath : ∀ z, 1 ≤ z → z < k → A (t z) (t (z+1)))
    {r s v w : ℕ} (ev : A (t v) (t r)) (ew : A (t w) (t s))
    (hm : 2 ≤ r ∧ r < k ∧ v ≤ k ∧ w ≤ k ∧ v ≠ w ∧
      v ≠ r-1 ∧ v ≠ r+1 ∧ w ≠ s-1 ∧ w ≠ s+1) : r ≠ s := by
  rintro rfl
  let L := [r-1,r+1,v,w]
  have hd : L.Nodup := by
    simp only [L, List.nodup_cons, mem_cons,
      not_mem_nil, List.nodup_nil, not_false_eq_true, and_true, not_or]
    omega
  have hsub : ∀ z ∈ L, z ≤ k := by
    intro z hz
    simp only [L,mem_cons,not_mem_nil,or_false] at hz
    omega
  have hchain (z : ℕ) (hz : z ∈ L) : A (t r) (t z) := by
    simp only [L,mem_cons,not_mem_nil,or_false] at hz
    rcases hz with e | e | e | e
    · rw [e]
      have h := hpath (r-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
      exact sym h
    · rw [e]
      exact hpath r (by omega) (by omega)
    · rw [e]
      exact sym ev
    rw [e]
    exact sym ew
  have hle := h3 (t r) (ht _ (by omega)) (L.map t)
    (hd.map_on fun z hz y hy => hi _ _ (hsub _ hz) (hsub _ hy)) (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact ⟨ht _ (hsub _ hz), hchain z hz⟩)
  exact (by decide : ¬4 ≤ 3) hle

/-! ### Cofacial pairs and incidence bounds -/

lemma double_count {α β : Type} (S : Finset α) (T : Finset β) (R : α → β → Prop)
    [∀ x y, Decidable (R x y)] :
    (∑ x ∈ S, (T.filter (fun y => R x y)).card) =
      ∑ y ∈ T, (S.filter (fun x => R x y)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

lemma two_tips {V : Cell} {ts : List Cell} (hm : IsTetrahedralization V ts)
    {S : Finset Cell} {q p r : Point} (hpq : p ≠ q) (hrq : r ≠ q) (hrp : r ≠ p)
    (hS : ∀ t ∈ S, t ∈ ts ∧ q ∈ t ∧ p ∈ t ∧ r ∈ t) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨t, ht, u, hu, v, hv, htu, htv, huv⟩ := Finset.two_lt_card.mp h
  have hf : ({q,p,r} : Cell).card = 3 :=
    Finset.card_eq_three.mpr ⟨q,p,r,Ne.symm hpq,Ne.symm hrq,Ne.symm hrp,rfl⟩
  have hl (w : Cell) (hw : w ∈ S) : ({q,p,r} : Cell) ⊆ w := by
    obtain ⟨_, a,b,c⟩ := hS _ hw
    simp [Finset.insert_subset_iff,a,b,c]
  exact huv (no_shared_pair_twice hm hf (hS _ ht).1 (hS _ hu).1 (hS _ hv).1
    (hl _ ht) (hl _ hu) (hl _ hv) htu htv)

lemma pull_incidence {V : Cell} {ts : List Cell} {q p : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t) (hpq : p ≠ q) :
    (ts.toFinset.filter fun t => p ∈ t).card ≤
      (((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).erase q).card := by
  let S := ts.toFinset.filter fun t => p ∈ t
  let F := ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).erase q
  have hS (t : Cell) (ht : t ∈ S) : t ∈ ts ∧ q ∈ t ∧ p ∈ t := by
    obtain ⟨h,hp⟩ := mem_filter.mp ht
    exact ⟨mem_toFinset.mp h,hpull _ (mem_toFinset.mp h),hp⟩
  have hle (r : Point) (hr : r ∈ F) : (S.filter (fun t => r ∈ t)).card ≤ 2 := by
    obtain ⟨hrq,hr'⟩ := mem_erase.mp hr
    have hrp := (mem_erase.mp (mem_filter.mp hr').1).1
    apply two_tips hm hpq hrq hrp
    intro t ht
    obtain ⟨ht',hrt⟩ := mem_filter.mp ht
    obtain ⟨hts,hqt,hpt⟩ := hS _ ht'
    exact ⟨hts,hqt,hpt,hrt⟩
  have heq (t : Cell) (ht : t ∈ S) : (F.filter (fun r => r ∈ t)).card = 2 := by
    obtain ⟨hts,hqt,hpt⟩ := hS _ ht
    obtain ⟨f,hfq,hf,hff⟩ := outside_form hm hpull hts
    have hf0 : f ≠ 0 := fun h => hfq.ne' (by rw [h]; rfl)
    have he : F.filter (fun r => r ∈ t) = (t.erase q).erase p := by
      ext r
      constructor
      · intro h
        obtain ⟨h',hrt⟩ := mem_filter.mp h
        obtain ⟨hrq,he⟩ := mem_erase.mp h'
        exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he).1).1,
          mem_erase.mpr ⟨hrq,hrt⟩⟩
      intro h
      obtain ⟨hrp,h'⟩ := mem_erase.mp h
      obtain ⟨hrq,hrt⟩ := mem_erase.mp h'
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hrq,mem_filter.mpr
        ⟨mem_erase.mpr ⟨hrp,(hm.1 _ hts).1 hrt⟩,f,hf0,hf _ hpt hpq,hf _ hrt hrq,hff⟩⟩,hrt⟩
    rw [he, card_erase_of_mem (mem_erase.mpr ⟨hpq,hpt⟩),
      card_erase_of_mem hqt, (hm.1 _ hts).2.1]
  have h := sum_le_sum hle
  rw [double_count F S (fun r t => r ∈ t), sum_const_nat heq,
    sum_const_nat (m := 2) (fun _ _ => rfl)] at h
  change S.card ≤ F.card
  omega

/-! ### Rotating support planes at cofacial pairs -/

/- Rotate the supporting form at qp towards another form d until
   it reaches a third ray of the star. The other orientation of d
   will select a different ray. -/
lemma rotate_support {S : Cell} {q p : Point} (g d : Point →ᵃ[ℝ] ℝ)
    (hg : g ≠ 0) (gq : g q = 0) (gp : g p = 0) (hn : ∀ z ∈ S, 0 ≤ g z)
    (dq : d q = 0) (dp : d p = 0)
    {x y : Point} (hx : x ∈ S) (hy : y ∈ S) (dx : 0 < d x) (dy : d y < 0) :
    ∃ r ∈ S, 0 < d r ∧ ∃ f : Point →ᵃ[ℝ] ℝ, f ≠ 0 ∧ f q = 0 ∧ f p = 0 ∧
      f r = 0 ∧ ∀ z ∈ S, 0 ≤ f z := by
  let T := S.filter fun z => 0 < d z
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image T (fun z => g z / d z)
    ⟨x, mem_filter.mpr ⟨hx,dx⟩⟩
  obtain ⟨hr',dr⟩ := mem_filter.mp hr
  let m := g r / d r
  have m0 : 0 ≤ m := div_nonneg (hn _ hr') dr.le
  let f := g - m • d
  have hf (z : Point) : f z = g z - m * d z := rfl
  refine ⟨r,hr',dr,f,?_,by rw [hf,gq,dq,mul_zero,sub_zero],
    by rw [hf,gp,dp,mul_zero,sub_zero],by rw [hf,show m = g r / d r from rfl,div_mul_cancel₀ _ dr.ne',sub_self],?_⟩
  · rcases m0.eq_or_lt with e | e
    · simpa [f,← e] using hg
    have hfy : 0 < f y := by rw [hf]; exact sub_pos.mpr ((mul_neg_of_pos_of_neg e dy).trans_le (hn y hy))
    exact fun h => hfy.ne' (by rw [h]; rfl)
  intro z hz
  rw [hf,sub_nonneg]
  rcases le_or_gt (d z) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos m0 h).trans (hn z hz)
  exact (le_div_iff₀ h).mp (hmin z (mem_filter.mpr ⟨hz,h⟩))

lemma exposed_wall_unique {V t u : Cell} {ts : List Cell} {q p r : Point}
    (hm : IsTetrahedralization V ts) (ht : t ∈ ts) (hu : u ∈ ts)
    (htf : ({q,p,r} : Cell) ⊆ t) (huf : ({q,p,r} : Cell) ⊆ u)
    (hF : ({q,p,r} : Cell).card = 3)
    (f : Point →ᵃ[ℝ] ℝ) (hf : f ≠ 0) (fq : f q = 0) (fp : f p = 0) (fr : f r = 0)
    (hft : ∀ z ∈ t, 0 ≤ f z) (hfu : ∀ z ∈ u, 0 ≤ f z) : t = u := by
  by_contra hne
  obtain ⟨d,hdt,hdu⟩ := exact_separator (hm.1 _ ht) (hm.1 _ hu) (hm.2.2 _ ht _ hu hne)
  obtain ⟨a,ha,hau⟩ : ∃ a ∈ t, a ∉ u := by
    by_contra! h
    exact hne (eq_of_subset_of_card_le h (by rw [(hm.1 _ ht).2.1,(hm.1 _ hu).2.1]))
  obtain ⟨b,hb,hbt⟩ : ∃ b ∈ u, b ∉ t := by
    by_contra! h
    exact hne (eq_of_subset_of_card_le h (by rw [(hm.1 _ ht).2.1,(hm.1 _ hu).2.1])).symm
  have hna : a ∉ ({q,p,r} : Cell) := fun h => hau (huf h)
  have he : t = {a,q,p,r} := by
    symm
    exact eq_of_subset_of_card_le (Finset.insert_subset ha htf)
      (by rw [Finset.card_insert_of_notMem hna,hF,(hm.1 _ ht).2.1])
  have fa : 0 < f a := by
    refine lt_of_le_of_ne (hft a ha) ?_
    intro e
    apply hf
    obtain ⟨B,hB⟩ := cell_basis (hm.1 _ ht)
    apply AffineMap.ext_on B.tot
    rintro _ ⟨i,rfl⟩
    change f (B i) = 0
    rw [hB]
    have h : i.val ∈ ({a,q,p,r} : Cell) := (show t ⊆ {a,q,p,r} by rw [he]) i.property
    simp only [mem_insert,mem_singleton] at h
    rcases h with h | h | h | h
    · rw [h,← e]
    · rwa [h]
    · rwa [h]
    · rwa [h]
  have dz (z : Point) (hz : z ∈ ({q,p,r} : Cell)) : d z = 0 :=
    le_antisymm (hdu _ (huf hz)).1 (hdt _ (htf hz)).1
  have h := wall_ratio (hm.1 _ ht) ha he f d fq fp fr (dz _ (by simp))
    (dz _ (by simp)) (dz _ (by simp)) a b
  have db := lt_of_le_of_ne (hdu b hb).1 (fun e => hbt ((hdu b hb).2 e))
  exact (mul_neg_of_pos_of_neg fa db).not_ge (h.symm ▸ mul_nonneg (hfu _ hb) (hdt _ ha).1)

/- Label a used triangle of t by the vertex it omits. Different
   neighbors have different labels even without a common apex. -/
lemma degree_labels {V : Cell} {ts : List Cell} (hm : IsTetrahedralization V ts)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {t : Cell} (ht : t ∈ ts) (K : List Cell) (hd : K.Nodup)
    (hK : ∀ u ∈ K, u ∈ ts ∧ ShareTriangle t u) : K.length ≤ (G t).card := by
  have h (u : K.toFinset) : ∃ a ∈ G t, a ∉ u.val ∧ t.erase a ⊆ u.val := by
    obtain ⟨hu,he⟩ := hK _ (mem_toFinset.mp u.property)
    obtain ⟨a,ha,hn⟩ := shared_omit (hm.1 _ ht) he
    exact ⟨a,(hG _ _).mpr ⟨ha,_,hu,he,hn⟩,hn,shared_face (hm.1 _ ht) he ha hn⟩
  choose a ha hn hf using h
  have hinj : Function.Injective a := by
    intro u v he
    apply Subtype.ext
    have hu := (hK _ (mem_toFinset.mp u.property)).1
    have hv := (hK _ (mem_toFinset.mp v.property)).1
    have hat (w : K.toFinset) := ((hG _ _).mp (ha w)).1
    have hut : t ≠ u.val := fun e => hn u (e ▸ hat u)
    have hvt : t ≠ v.val := fun e => hn v (e ▸ hat v)
    exact unique_port hm ht hu hv hut hvt (hat u) (hf u) (he.symm ▸ hf v)
  have hle := Fintype.card_le_of_injective (fun u => (⟨a u, ha u⟩ : G t))
    (fun _ _ he => hinj (congrArg Subtype.val he))
  rw [Fintype.card_coe,Fintype.card_coe,List.toFinset_card_of_nodup hd] at hle
  exact hle

lemma boundary_labels {V : Cell} {ts : List Cell} {p q r : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {S : Cell} (hS : ∀ z, z ∈ S ↔ ∃ t ∈ ts, p ∈ t ∧ z ∈ t)
    (hpq : p ≠ q) (hrq : r ≠ q) (hrp : r ≠ p) (hr : r ∈ S)
    (hf : ∃ f : Point →ᵃ[ℝ] ℝ, f ≠ 0 ∧ f q = 0 ∧ f p = 0 ∧
      f r = 0 ∧ ∀ z ∈ S, 0 ≤ f z) :
    ∃ t ∈ ts, G t = {p,r} := by
  obtain ⟨t,ht,hpt,hrt⟩ := (hS r).mp hr
  obtain ⟨f,hf0,fq,fp,fr,fnn⟩ := hf
  have hF : ({q,p,r} : Cell).card = 3 :=
    Finset.card_eq_three.mpr ⟨q,p,r,Ne.symm hpq,Ne.symm hrq,Ne.symm hrp,rfl⟩
  refine ⟨t,ht,eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    obtain ⟨hat,u,hu,he,han⟩ := (hG _ _).mp ha
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    have hs := shared_face (hm.1 _ ht) he hat han
    have hpu := hs (mem_erase.mpr ⟨Ne.symm h.1,hpt⟩)
    have hru := hs (mem_erase.mpr ⟨Ne.symm h.2,hrt⟩)
    have htu := exposed_wall_unique hm ht hu
      (by simp [Finset.insert_subset_iff,hpull _ ht,hpt,hrt])
      (by simp [Finset.insert_subset_iff,hpull _ hu,hpu,hru]) hF f hf0 fq fp fr
      (fun z hz => fnn z ((hS _).mpr ⟨t,ht,hpt,hz⟩))
      (fun z hz => fnn z ((hS _).mpr ⟨u,hu,hpu,hz⟩))
    exact han (htu ▸ hat)
  obtain ⟨u,hu,w,hw,hne,eu,ew⟩ := two_contacts hm hcontact ht
  have h := degree_labels hm hG ht [u,w] (by simp [hne]) (by simp [hu,hw,eu,ew])
  exact Finset.card_le_two.trans h

/- Each cofacial partner p of q contributes two distinct cells with
   two labels, one of them p. Hence it pays for one such cell in total. -/
theorem boundary_twice {V : Cell} {ts : List Cell} {p q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    (hp : p ∈ V.erase q) (hg : (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)) :
    2 ≤ ((ts.toFinset.filter fun t => (G t).card ≤ 2).filter fun t => p ∈ G t).card := by
  obtain ⟨g,hg0,gq,gp,hn⟩ := hg
  obtain ⟨hpq,hpv⟩ := mem_erase.mp hp
  obtain ⟨t,ht,hpt'⟩ := (hm.2.1 p).mp (subset_convexHull ℝ _ hpv)
  have hpt := vertex_in_face hv (hm.1 _ ht).1 hpv hpt'
  obtain ⟨u,hu,he,hpu⟩ := hcontact t ht p hpt
  have hne : t ≠ u := fun e => not_self (hm.1 _ ht) (e.symm ▸ he)
  obtain ⟨d,dt,du⟩ := exact_separator (hm.1 _ ht) (hm.1 _ hu) (hm.2.2 _ ht _ hu hne)
  have dp := le_antisymm (du _ hpu).1 (dt _ hpt).1
  have dq := le_antisymm (du _ (hpull u hu)).1 (dt _ (hpull t ht)).1
  obtain ⟨x,hx,hxu⟩ := shared_omit (hm.1 _ ht) he
  obtain ⟨y,hy,hyt⟩ := shared_omit (hm.1 _ hu) (share_symm he)
  have dx := lt_of_le_of_ne (dt _ hx).1 (fun h => hxu ((dt _ hx).2 h.symm))
  have dy := lt_of_le_of_ne (du _ hy).1 (fun h => hyt ((du _ hy).2 h))
  let S := V.filter fun z => ∃ w ∈ ts, p ∈ w ∧ z ∈ w
  have hS (z : Point) : z ∈ S ↔ ∃ w ∈ ts, p ∈ w ∧ z ∈ w := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨w,hw,_,hz⟩ := h
    exact (hm.1 _ hw).1 hz
  have gnn : ∀ z ∈ S, 0 ≤ g z := fun _ h => hn _ (mem_filter.mp h).1
  have hxS := (hS _).mpr ⟨t,ht,hpt,hx⟩
  have hyS := (hS _).mpr ⟨u,hu,hpu,hy⟩
  obtain ⟨r,hr,dr,hfr⟩ := rotate_support g d hg0 gq gp gnn dq dp hxS hyS dx dy
  obtain ⟨s,hs,ds,hfs⟩ := rotate_support g (-d) hg0 gq gp gnn
    (neg_eq_zero.mpr dq) (neg_eq_zero.mpr dp) hyS hxS (neg_pos.mpr dy) (neg_neg_of_pos dx)
  have ds' : d s < 0 := neg_pos.mp ds
  have hrq : r ≠ q := fun e => dr.ne' (e.symm ▸ dq)
  have hrp : r ≠ p := fun e => dr.ne' (e.symm ▸ dp)
  have hsq : s ≠ q := fun e => ds'.ne (e.symm ▸ dq)
  have hsp : s ≠ p := fun e => ds'.ne (e.symm ▸ dp)
  obtain ⟨v,hv',hvG⟩ := boundary_labels hm hpull hcontact hG hS hpq hrq hrp hr hfr
  obtain ⟨w,hw,hwG⟩ := boundary_labels hm hpull hcontact hG hS hpq hsq hsp hs hfs
  have hvw : v ≠ w := by
    intro e
    have h : r ∈ ({p,s} : Cell) := by rw [← hwG,← e,hvG]; simp
    have hrs : r = s := by simpa [hrp] using h
    exact ds'.not_ge (hrs ▸ dr.le)
  apply Finset.one_lt_card.mpr
  refine ⟨v,?_,w,?_,hvw⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_toFinset.mpr hv',
      hvG.symm ▸ Finset.card_le_two⟩,by simp [hvG]⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_toFinset.mpr hw,
    hwG.symm ▸ Finset.card_le_two⟩,by simp [hwG]⟩

theorem many_boundary {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u) :
    ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).card ≤
      (ts.toFinset.filter fun t => (G t).card ≤ 2).card := by
  let F := ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
  let B := ts.toFinset.filter fun t => (G t).card ≤ 2
  have hlo (p : Point) (hp : p ∈ F) : 2 ≤ (B.filter fun t => p ∈ G t).card :=
    boundary_twice hv hm hpull hcontact hG (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hhi (t : Cell) (ht : t ∈ B) : (F.filter fun p => p ∈ G t).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (mem_filter.mp ht).2
    exact fun _ h => (mem_filter.mp h).2
  have hl := sum_le_sum hlo
  rw [double_count F B (fun p t => p ∈ G t)] at hl
  have h := hl.trans (sum_le_sum hhi)
  rw [sum_const_nat (s := F) (m := 2) (fun _ _ => rfl),
    sum_const_nat (s := B) (m := 2) (fun _ _ => rfl)] at h
  change F.card ≤ B.card
  omega

/-! ### Counting three-valent cells in an obstructed pulling -/

/- Two end chords and one external attachment must occupy three
   different internal positions of every nonspanning longest path. -/
theorem three_branches {α : Type} {W : Finset α} {A : α → α → Prop}
    (sym : ∀ {x y}, A x y → A y x)
    (h0 : ∀ x ∈ W, ¬A x x) (h2 : ∀ z ∈ W, ∀ p, ∃ y ∈ W, y ≠ p ∧ A z y)
    (h3 : ∀ z ∈ W, ∀ L : List α, L.Nodup → (∀ y ∈ L, y ∈ W ∧ A z y) → L.length ≤ 3)
    (D : α → ℕ)
    (hD : ∀ z ∈ W, ∀ L : List α, L.Nodup → (∀ y ∈ L, y ∈ W ∧ A z y) → L.length ≤ D z)
    {P : List α} (hs : ∀ x ∈ P, x ∈ W) (hd : P.Nodup) (hc : P.IsChain A)
    (hm : ∀ K : List α, (∀ x ∈ K, x ∈ W) → K.Nodup → K.IsChain A → K.length ≤ P.length)
    {x p : α} (hx : x ∈ W) (hxP : x ∉ P) (hp : p ∈ P) (hxp : A x p) :
    3 ≤ (W.filter (fun z => 3 ≤ D z)).card := by
  obtain ⟨t,i,j,hzero,he,ht,hinj,hi,hij,hj,_,_,xi,_⟩ :=
    label_extension hs hd h0 h2 hx hxP hp hxp
  obtain ⟨hpath,_⟩ := labelled_path ht hinj hc hm he
  obtain ⟨hex,a,b,ha,ha',hb,hb',ea,eb⟩ := endpoint_data (A := A) sym h0 h2 hs hd hc hm hx hxP hp hxp he
  have hends := hex _ hx hxP
  have h1 : i ≠ 1 := by rintro rfl; exact hends.1 xi
  have hlast : i ≠ P.length := fun e => hends.2 (e ▸ xi)
  rw [← hzero] at xi
  have hu (z : ℕ) (hz : z ≤ P.length) : t z ∈ W := ht _ (Or.inl hz)
  have inj (z w : ℕ) (hz : z ≤ P.length) (hw : w ≤ P.length) :=
    hinj z w (Or.inl hz) (Or.inl hw)
  have cap := @internal_capacity α W A sym h3 t P.length hu inj hpath
  have branched (r v : ℕ)
      (h : 2 ≤ r ∧ r < P.length ∧ v ≤ P.length ∧ v ≠ r-1 ∧ v ≠ r+1)
      (e : A (t v) (t r)) : t r ∈ W.filter (fun z => 3 ≤ D z) := by
    let L := [r-1,r+1,v]
    have hd' : L.Nodup := by
      simp only [L,List.nodup_cons,mem_cons,not_mem_nil,
        List.nodup_nil,not_false_eq_true,and_true,not_or]
      omega
    have hsub (z : ℕ) (hz : z ∈ L) : z ≤ P.length := by
      simp only [L,mem_cons,not_mem_nil,or_false] at hz
      omega
    have hmem := hu r (by omega)
    refine mem_filter.mpr ⟨hmem,?_⟩
    refine hD (t r) hmem (L.map t) (hd'.map_on (fun z hz w hw =>
      inj _ _ (hsub _ hz) (hsub _ hw))) ?_
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    refine ⟨hu _ (hsub _ hz),?_⟩
    simp only [L,mem_cons,not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · have h' := hpath (r-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h'
      exact sym h'
    · exact hpath _ (by omega) (by omega)
    exact sym e
  apply Finset.two_lt_card.mpr
  refine ⟨t a, branched a 1 (by omega) ea, t b, branched b P.length (by omega) eb,
    t i, branched i 0 (by omega) xi, ?_,?_,?_⟩
  · exact fun e => cap ea eb (by omega) (inj _ _ (by omega) (by omega) e)
  · exact fun e => cap ea xi (by omega) (inj _ _ (by omega) (by omega) e)
  exact fun e => cap eb xi (by omega) (inj _ _ (by omega) (by omega) e)

/- Quantitative necessary conditions on every pulling in a minimal
   counterexample. F counts all cofacial sites, not only edge neighbors. -/
lemma pull_obstruction_count {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hq : q ∈ V)
    (hm : IsTetrahedralization V ts) (hne : ts ≠ []) (hd : ts.Nodup) (hproj : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    (hbad : ¬∃ L : List Cell, L.Perm ts ∧ L.IsChain ShareTriangle) :
    let F := ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
    F.card + 3 ≤ ts.length ∧
      ts.length + F.card + 4 ≤ V.card * 2 ∧ F.card + 4 ≤ V.card := by
  intro F
  let W := ts.toFinset
  have hmem (z : Cell) : z ∈ W ↔ z ∈ ts := mem_toFinset
  obtain ⟨P,hs,hpd,hc,hmax⟩ := longest W ShareTriangle
  have hsub : P ⊆ ts := fun _ h => mem_toFinset.mp (hs _ h)
  have hne' : P ≠ [] := by
    obtain ⟨z,hz⟩ := exists_mem_of_ne_nil _ hne
    have h := hmax [z] (by simpa using (hmem _).mpr hz) (by simp) (by simp)
    intro e
    simp [e] at h
  by_cases h : ∀ z ∈ ts, z ∈ P
  · exact (hbad ⟨P, (List.perm_ext_iff_of_nodup hpd hd).mpr (fun z => ⟨fun hz => hsub hz,h z⟩), hc⟩).elim
  push Not at h
  obtain ⟨p,hp,x,hx,hxp,he⟩ := mesh_dual_cut hm hne' hsub h
  have h2 (z : Cell) (hz : z ∈ W) (u : Cell) : ∃ y ∈ W, y ≠ u ∧ ShareTriangle z y := by
    obtain ⟨b,hb,c,hc',hbc,hzb,hzc⟩ := two_contacts hm hcontact
      ((hmem _).mp hz)
    by_cases hbu : b = u
    · exact ⟨c,(hmem _).mpr hc',hbu ▸ Ne.symm hbc,hzc⟩
    exact ⟨b,(hmem _).mpr hb,hbu,hzb⟩
  let G := fun t : Cell => t.filter fun a => ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u
  have hG (t : Cell) (a : Point) : a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u :=
    mem_filter
  have hD (z : Cell) (hz : z ∈ W) (L : List Cell) (d : L.Nodup)
      (h : ∀ y ∈ L, y ∈ W ∧ ShareTriangle z y) : L.length ≤ (G z).card :=
    degree_labels hm hG ((hmem _).mp hz) L d (fun y hy => ⟨(hmem _).mp (h y hy).1,(h y hy).2⟩)
  have hbr := three_branches (A := ShareTriangle) share_symm
    (fun z hz => not_self (hm.1 z ((hmem _).mp hz))) h2
    (fun z hz L d f => pull_degree hm hproj ((hmem _).mp hz) L d
      (fun y hy => ⟨(hmem _).mp (f y hy).1,(f y hy).2⟩))
    (fun z => (G z).card) hD hs hpd hc hmax ((hmem _).mpr hx) hxp hp (share_symm he)
  have hbound := many_boundary hv hm hproj hcontact hG
  have hpart : (W.filter fun t => (G t).card ≤ 2).card +
      (W.filter fun t => 3 ≤ (G t).card).card = W.card := by
    have heq : (W.filter fun t => 3 ≤ (G t).card) = W.filter fun t => ¬(G t).card ≤ 2 := by
      ext z
      simp only [mem_filter]
      exact and_congr Iff.rfl (by omega)
    rw [heq]
    exact Finset.card_filter_add_card_filter_not _
  rw [show W.card = ts.length from List.toFinset_card_of_nodup hd] at hpart
  change F.card ≤ (W.filter fun t => (G t).card ≤ 2).card at hbound
  have hsum := (pull_charges hv hq hm hd hproj).2
  change ts.length + F.card + 4 ≤ V.card * 2 at hsum
  exact ⟨by omega,hsum,by omega⟩

/-! ### At most two noncofacial partners at one vertex -/

/- Cofaciality with a fixed surviving site is preserved by deletion.
   The new section can only add cofacial partners. -/
lemma erase_coface {V : Cell} {q p : Point} (hp : p ∈ V)
    (hpartners : V.card ≤ ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).card + 3) :
    (V.erase p).card ≤ (((V.erase p).erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ y ∈ (V.erase p), 0 ≤ g y)).card + 3 := by
  let F := ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
  let B := (((V.erase p).erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ y ∈ (V.erase p), 0 ≤ g y))
  have he : F.erase p ⊆ B := by
    intro r hr
    obtain ⟨hrp,hr'⟩ := mem_erase.mp hr
    obtain ⟨hrv,g,hg,hgq,hgr,hn⟩ := mem_filter.mp hr'
    obtain ⟨hrq,hrV⟩ := mem_erase.mp hrv
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hrq,mem_erase.mpr ⟨hrp,hrV⟩⟩,
      g,hg,hgq,hgr,fun _ hz => hn _ (mem_erase.mp hz).2⟩
  have hle := card_le_card he
  change V.card ≤ F.card + 3 at hpartners
  change (V.erase p).card ≤ B.card + 3
  rw [card_erase_of_mem hp]
  by_cases h : p ∈ F
  · rw [card_erase_of_mem h] at hle
    omega
  rw [Finset.erase_eq_of_notMem h] at hle
  omega

/- This family has no bound on the number of sites. A prescribed
   vertex needs at most two partners with no common supporting plane. -/
theorem two_noncofacial {V : Cell} (hv : IsVertexSet V)
    {q : Point} (hq : q ∈ V)
    (hpartners : V.card ≤ ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).card + 3) :
    ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have hcardlo := vertex_count hv
    by_cases hc : V.card = 4
    · exact ⟨[V],base_case _ hv hc,by simp,by simp,by simp⟩
    obtain ⟨ts,hm,he,hd,hp⟩ := pull_mesh hv hq
    by_cases hcon : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u
    · have h : ∃ L : List Cell, L.Perm ts ∧ L.IsChain ShareTriangle := by
        by_contra hbad
        have hf := (pull_obstruction_count hv hq hm he hd hp hcon hbad).2.2
        omega
      obtain ⟨L,hL,hc⟩ := h
      exact ⟨L,mesh_perm hL.symm hm,fun e => he (hL.symm.trans (by rw [e])).eq_nil,
        hL.nodup_iff.mpr hd,hc⟩
    push Not at hcon
    obtain ⟨t,ht,p,hpt,hh⟩ := hcon
    have hpV := (hm.1 _ ht).1 hpt
    have hsolo (u : Cell) (hu : u ∈ ts) (hpu : p ∈ u) : u = t := by
      by_contra hne
      obtain ⟨v, _, w, hw, e, _, hsh, _, hpw⟩ :=
        star_cut hm (fun z => z = t) ht hu rfl hne
          (subset_convexHull ℝ _ hpt) (subset_convexHull ℝ _ hpu)
      exact hh w hw (e ▸ hsh) (vertex_in_face hv (hm.1 _ hw).1 hpV hpw)
    have hqp : q ≠ p := by
      intro e
      have hsub : V ⊆ t := by
        intro x hx
        obtain ⟨u, hu, hxu⟩ := (hm.2.1 x).mp (subset_convexHull ℝ _ hx)
        exact hsolo u hu (e ▸ hp u hu) ▸ vertex_in_face hv (hm.1 _ hu).1 hx hxu
      have hle := card_le_card hsub
      rw [(hm.1 _ ht).2.1] at hle
      omega
    have hF : t.erase p ⊆ V.erase p := Finset.erase_subset_erase _ (hm.1 _ ht).1
    have h3 : (t.erase p).card ≤ 3 := by rw [card_erase_of_mem hpt,(hm.1 _ ht).2.1]
    obtain ⟨hv',hjoin⟩ := remove_triangular_cap hv (by omega) hpV hF h3
      (solo_site hv hm ht hpt hsolo)
    exact hjoin (ih _ (Finset.erase_ssubset hpV) hv' (mem_erase.mpr ⟨hqp,hq⟩)
      (erase_coface hpV hpartners))

/-! ### Counting true polytope edges by their incidence in a pulling -/

/- We use a strict exposing form for an edge. A midpoint argument
   realizes each exposed edge in every vertex tetrahedralization. -/
lemma exposed_in_cell {V : Cell} {ts : List Cell} {p r : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hp : p ∈ V)
    (hr : r ∈ V.erase p) (he : (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ p → z ≠ r → 0 < g z)) :
    ∃ t ∈ ts, p ∈ t ∧ r ∈ t := by
  obtain ⟨g,_,gp,gr,hg⟩ := he
  obtain ⟨hrp,hrv⟩ := mem_erase.mp hr
  let z := AffineMap.lineMap p r (1/2 : ℝ)
  have hz : z ∈ region V := (convex_convexHull ℝ _).lineMap_mem
    (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hrv) ⟨by norm_num, by norm_num⟩
  obtain ⟨t,ht,hzt⟩ := (hm.2.1 z).mp hz
  have ht' := hm.1 _ ht
  obtain ⟨B,hB⟩ := cell_basis ht'
  have gz : g z = 0 := by
    unfold z
    rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,gp,gr]
    ring
  have hnn (x : Point) (hx : x ∈ t) : 0 ≤ g x := by
    by_cases e : x = p
    · rw [e,gp]
    by_cases e' : x = r
    · rw [e',gr]
    exact (hg x (ht'.1 hx) e e').le
  have hy (i : t) (hi : B.coord i z ≠ 0) : B i = p ∨ B i = r := by
    by_contra! h
    have hbi : B i ∈ V := by rw [hB]; exact ht'.1 i.property
    exact (hg _ hbi h.1 h.2).ne' (on_zero_face hB hzt g hnn gz hi)
  obtain ⟨l,lp,hl⟩ := expose_site hv hp
  have lpz : 0 < l z := by
    simp only [z,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,lp,mul_zero,zero_add]
    exact mul_pos (by norm_num) (hl _ hr)
  have lzr : l z < l r := by
    simp only [z,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,lp,mul_zero,zero_add]
    linarith only [hl _ hr]
  refine ⟨t,ht,?_,?_⟩
  · by_contra h
    have hz' : z ∈ convexHull ℝ ({r} : Set Point) := by
      apply face_of_zero hB hzt
      intro i hi
      exact (hy i hi).resolve_left (fun e => h (e ▸ (show B i ∈ t by rw [hB]; exact i.property)))
    have he : z = r := by simpa using hz'
    exact lzr.ne (congrArg l he)
  by_contra h
  have hz' : z ∈ convexHull ℝ ({p} : Set Point) := by
    apply face_of_zero hB hzt
    intro i hi
    exact (hy i hi).resolve_right (fun e => h (e ▸ (show B i ∈ t by rw [hB]; exact i.property)))
  have he : z = p := by simpa using hz'
  exact lpz.ne' ((congrArg l he).trans lp)

lemma exposed_pair {V : Cell} {p r : Point} (he : (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ p → z ≠ r → 0 < g z)) :
    (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y) := by
  obtain ⟨f,hf,fp,fr,hn⟩ := he
  refine ⟨f,hf,fp,fr,?_⟩
  intro z hz
  by_cases he : z = p
  · rw [he,fp]
  by_cases he' : z = r
  · rw [he',fr]
  exact (hn _ hz he he').le

lemma linked_pairs {α β : Type} [DecidableEq β] {S : Finset α} (A : α → Finset β)
    (hA : ∀ t ∈ S, (A t).card ≤ 2)
    (hjoin : ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ t ∈ T, ∃ u ∈ S, u ∉ T ∧ (A t ∩ A u).Nonempty) :
    (S.biUnion A).card ≤ S.card + 1 := by
  rcases S.eq_empty_or_nonempty with h | ⟨v,hv⟩
  · simp [h]
  let Q := S.powerset.filter fun T => T.Nonempty ∧ (T.biUnion A).card ≤ T.card + 1
  have hv' : ({v} : Finset α) ∈ Q := by
    exact mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv),
      Finset.singleton_nonempty _,by simpa using hA _ hv⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image Q Finset.card ⟨_,hv'⟩
  obtain ⟨hs,ht,hle⟩ := mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp hs
  by_cases he : T = S
  · exact he ▸ hle
  obtain ⟨t,ht',u,hu,hu',x,hx⟩ := hjoin T hsub ht he
  obtain ⟨hxt,hxu⟩ := mem_inter.mp hx
  have hpos : 0 < (A u ∩ T.biUnion A).card := card_pos.mpr
    ⟨x,mem_inter.mpr ⟨hxu,Finset.mem_biUnion.mpr ⟨t,ht',hxt⟩⟩⟩
  have hnew : insert u T ∈ Q := by
    refine mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hu hsub),
      Finset.insert_nonempty _ _,?_⟩
    rw [Finset.biUnion_insert,Finset.card_insert_of_notMem hu']
    have hc := Finset.card_union_add_card_inter (A u) (T.biUnion A)
    have hu2 := hA u hu
    omega
  have h := hmax _ hnew
  rw [Finset.card_insert_of_notMem hu'] at h
  omega

lemma link_vertices {V : Cell} {ts : List Cell} {q p : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hp : p ∈ V.erase q) :
    let S := ts.toFinset.filter fun t => p ∈ t
    (S.biUnion (fun t => (t.erase q).erase p)).card ≤ S.card + 1 := by
  intro S
  have hS (t : Cell) : t ∈ S ↔ t ∈ ts ∧ p ∈ t := by simp [S]
  have hpq := (mem_erase.mp hp).1
  have hpv := (mem_erase.mp hp).2
  apply linked_pairs
  · intro t ht
    obtain ⟨hts,hpt⟩ := (hS t).mp ht
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq,hpt⟩),
      card_erase_of_mem (hpull t hts),(hm.1 _ hts).2.1]
  intro T hsub hne hproper
  obtain ⟨t,ht⟩ := hne
  obtain ⟨hts,hpt⟩ := (hS t).mp (hsub ht)
  obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hproper⟩))
  obtain ⟨hus,hpu⟩ := (hS u).mp hu
  obtain ⟨v,hv',w,hw,hvt,hwt,he,_,hpw⟩ :=
    star_cut hm (fun z => z ∈ T) hts hus ht hnu (subset_convexHull ℝ _ hpt)
      (subset_convexHull ℝ _ hpu)
  refine ⟨v,hvt,w,(hS w).mpr ⟨hw,vertex_in_face hv (hm.1 _ hw).1 hpv hpw⟩,hwt,?_⟩
  change (v ∩ w).card = 3 at he
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({q,p} : Cell)) (t := v ∩ w) (by rw [he]; exact Finset.card_le_two.trans_lt (by decide))
  obtain ⟨hzv,hzw⟩ := mem_inter.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨hn.1,hzv⟩⟩,
    mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨hn.1,hzw⟩⟩⟩⟩

lemma inner_link_vertices {V : Cell} {ts : List Cell} {q p : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hpq : p ≠ q) (hn : ¬(∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)) :
    let S := ts.toFinset.filter fun t => p ∈ t
    (S.biUnion (fun t => (t.erase q).erase p)).card ≤ S.card := by
  intro S
  let A := fun t : Cell => (t.erase q).erase p
  let W := S.biUnion A
  have hS (t : Cell) : t ∈ S ↔ t ∈ ts ∧ p ∈ t := by simp [S]
  have h2 (r : Point) (hr : r ∈ W) : 2 ≤ (S.filter fun t => r ∈ A t).card := by
    obtain ⟨t,hts,hrt⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨ht,hpt⟩ := (hS _).mp hts
    obtain ⟨hrp,h'⟩ := mem_erase.mp hrt
    obtain ⟨hrq,hr'⟩ := mem_erase.mp h'
    have hqt := hpull _ ht
    have hc : ({q,p,r} : Cell).card = 3 := Finset.card_eq_three.mpr
      ⟨q,p,r,Ne.symm hpq,Ne.symm hrq,Ne.symm hrp,rfl⟩
    obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card (s := ({q,p,r} : Cell))
      (t := t) (by rw [hc,(hm.1 _ ht).2.1]; decide)
    simp only [mem_insert,mem_singleton,not_or] at ha'
    rcases wall_of_mesh hm t ht a ha with ⟨f,fa,hf,hf'⟩ | ⟨u,hu,hau,hu'⟩
    · exact (hn ⟨f,fun e => fa.ne' (by rw [e]; rfl), hf q hqt (Ne.symm ha'.1),
        hf p hpt (Ne.symm ha'.2.1),hf'⟩).elim
    have hpu := hu' p hpt (Ne.symm ha'.2.1)
    have hru := hu' r hr' (Ne.symm ha'.2.2)
    exact Finset.one_lt_card.mpr ⟨t,mem_filter.mpr ⟨hts,hrt⟩,
      u,mem_filter.mpr ⟨(hS _).mpr ⟨hu,hpu⟩,
        mem_erase.mpr ⟨hrp,mem_erase.mpr ⟨hrq,hru⟩⟩⟩,fun e => hau (e ▸ ha)⟩
  have ht2 (t : Cell) (ht : t ∈ S) : (W.filter fun r => r ∈ A t).card ≤ 2 := by
    obtain ⟨hts,hpt⟩ := (hS _).mp ht
    refine (card_le_card (show (W.filter fun r => r ∈ A t) ⊆ A t from
      fun _ h => (mem_filter.mp h).2)).trans ?_
    unfold A
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq,hpt⟩),
      card_erase_of_mem (hpull _ hts),(hm.1 _ hts).2.1]
  have h := sum_le_sum h2
  rw [double_count W S (fun r t => r ∈ A t)] at h
  have he := h.trans (sum_le_sum ht2)
  rw [sum_const_nat (s := W) (m := 2) (fun _ _ => rfl),
    sum_const_nat (s := S) (m := 2) (fun _ _ => rfl)] at he
  change W.card ≤ S.card
  omega

lemma one_degree {V : Cell} {ts : List Cell} {q p : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hp : p ∈ V.erase q) :
    ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ p → z ≠ r → 0 < g z)).card ≤
      (ts.toFinset.filter fun t => p ∈ t).card + (if (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y) then 2 else 0) := by
  let E := ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ p → z ≠ r → 0 < g z))
  let S := ts.toFinset.filter fun t => p ∈ t
  let W := S.biUnion fun t => (t.erase q).erase p
  have sub : E.erase q ⊆ W := by
    intro r hr
    obtain ⟨hrq,h⟩ := mem_erase.mp hr
    obtain ⟨hr',he⟩ := mem_filter.mp h
    obtain ⟨t,ht,hpt,hrt⟩ := exposed_in_cell hv hm (mem_erase.mp hp).2 hr' he
    exact Finset.mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_toFinset.mpr ht,hpt⟩,
      mem_erase.mpr ⟨(mem_erase.mp hr').1,mem_erase.mpr ⟨hrq,hrt⟩⟩⟩
  have he := card_le_card sub
  split
  · have h : W.card ≤ S.card + 1 := link_vertices hv hm hpull hp
    change E.card ≤ S.card + 2
    by_cases hq : q ∈ E
    · rw [card_erase_of_mem hq] at he
      omega
    rw [Finset.erase_eq_of_notMem hq] at he
    omega
  next hn =>
    have hq : q ∉ E := by
      intro h
      obtain ⟨f,hf,fp,fq,hh⟩ := exposed_pair (mem_filter.mp h).2
      exact hn ⟨f,hf,fq,fp,hh⟩
    rw [Finset.erase_eq_of_notMem hq] at he
    exact he.trans (inner_link_vertices hm hpull (mem_erase.mp hp).1 hn)

/- A dimension-three degree-sum bound from a single pulling. A site
   not cofacial with the apex has a closed link, the others have
   connected links. The same cofacial sites save one cell each in
   the sweep bound. No separate polyhedral Euler formula is needed. -/
theorem polytope_degree_sum {V : Cell} (hv : IsVertexSet V) :
    (∑ p ∈ V, ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ p → z ≠ r → 0 < g z)).card) + 12 ≤ 6 * V.card := by
  let E := fun p => ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ p → z ≠ r → 0 < g z))
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < V.card from lt_of_lt_of_le (by decide) (vertex_count hv))
  let W := V.erase q
  let F := ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
  have hqf : E q ⊆ F := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,exposed_pair (mem_filter.mp hp).2⟩
  obtain ⟨ts,hm,_,hd,hp⟩ := pull_mesh hv hq
  have hcharge : ts.length + F.card + 4 ≤ V.card * 2 := (pull_charges hv hq hm hd hp).2
  have hcard (t : Cell) (ht : t ∈ ts.toFinset) :
      (W.filter (fun p => p ∈ t)).card = 3 := by
    have ht' := mem_toFinset.mp ht
    have he : W.filter (fun p => p ∈ t) = t.erase q := by
      ext p
      constructor
      · intro h
        obtain ⟨hp',hpt⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨(mem_erase.mp hp').1,hpt⟩
      intro h
      exact mem_filter.mpr ⟨Finset.erase_subset_erase _ (hm.1 _ ht').1 h,
        (mem_erase.mp h).2⟩
    rw [he,card_erase_of_mem (hp _ ht'),(hm.1 _ ht').2.1]
  have h (p : Point) (hp' : p ∈ W) : (E p).card ≤
      (ts.toFinset.filter fun t => p ∈ t).card +
        ((if p ∈ F then 1 else 0) + (if p ∈ F then 1 else 0)) := by
    have h' := one_degree hv hm hp hp'
    have hiff : p ∈ F ↔ (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y) := by
      unfold F
      rw [mem_filter]
      exact and_iff_right hp'
    simp only [hiff]
    split <;> rename_i e <;> simpa [E,e] using h'
  have hs := sum_le_sum h
  have hf : W.filter (fun p => p ∈ F) = F := by
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (filter_subset _ _)]
  simp only [Finset.sum_add_distrib] at hs
  rw [double_count W ts.toFinset (fun p t => p ∈ t),sum_const_nat hcard,
    List.toFinset_card_of_nodup hd, Finset.sum_boole (fun p => p ∈ F),hf,Nat.cast_id] at hs
  have hqe := card_le_card hqf
  change (∑ p ∈ V, (E p).card) + 12 ≤ _
  rw [← Finset.add_sum_erase _ _ hq]
  change (E q).card + (∑ p ∈ W, (E p).card) + 12 ≤ _
  omega

/-! ### Insertion at an arbitrary vertex and an initial deficit bound -/

lemma visible_site {V : Cell} {q p : Point} (hv : IsVertexSet V)
    (hq : q ∈ V) (hp : p ∈ V.erase q)
    (f : Point →ᵃ[ℝ] ℝ) (fq : f q < 0) (fp : f p = 0)
    (hn : ∀ z ∈ V.erase q, 0 ≤ f z) :
    p ∈ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) := by
  obtain ⟨hpq,hpv⟩ := mem_erase.mp hp
  obtain ⟨l,lp,hl⟩ := expose_site hv hpv
  have lq := hl _ (mem_erase.mpr ⟨Ne.symm hpq,hq⟩)
  let g := l q • f - f q • l
  have hg (z : Point) : g z = l q * f z - f q * l z := rfl
  have hpos (z : Point) (hz : z ∈ V) (hzq : z ≠ q) (hzp : z ≠ p) : 0 < g z := by
    rw [hg,sub_pos]
    exact (mul_neg_of_neg_of_pos fq (hl z (mem_erase.mpr ⟨hzp,hz⟩))).trans_le
      (mul_nonneg lq.le (hn _ (mem_erase.mpr ⟨hzq,hz⟩)))
  refine mem_filter.mpr ⟨hp,g,?_,by rw [hg,mul_comm,sub_self],
    by rw [hg,lp,fp,mul_zero,mul_zero,sub_zero],hpos⟩
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (s := ({q,p} : Cell)) (t := V)
    (Finset.card_le_two.trans_lt (lt_of_lt_of_le (by decide) (vertex_count hv)))
  simp only [mem_insert, mem_singleton,not_or] at hz'
  exact fun e => (hpos _ hz hz'.1 hz'.2).ne' (by rw [e]; rfl)

lemma full_deletion {V : Cell} (hv : IsVertexSet V) {q : Point} (hq : q ∈ V)
    (hd : ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)).card + 1 < V.card) :
    IsVertexSet (V.erase q) := by
  apply vertex_subset hv (erase_subset _ _)
  by_contra h
  obtain ⟨t,ht⟩ := some_tet hv
  have hqt : q ∈ t := by
    by_contra hn
    apply h
    exact span_from_tet (t := t) ⟨fun z hz =>
      mem_erase.mpr ⟨fun e => hn (e ▸ hz),ht.1 hz⟩,ht.2⟩
  obtain ⟨B,hB⟩ := cell_basis ht
  let i : t := ⟨q,hqt⟩
  have hz (p : Point) (hp : p ∈ V.erase q) : B.coord i p = 0 := by
    by_cases hpt : p ∈ t
    · let j : t := ⟨p,hpt⟩
      have he : i ≠ j := fun e => (mem_erase.mp hp).1 (congrArg Subtype.val e.symm)
      exact (show B j = p from hB j) ▸ B.coord_apply_ne he
    by_contra hn
    have htet := replace_tet_of_ne ht hpt hB hn
    apply h
    exact span_from_tet (t := insert p (t.erase q))
      ⟨Finset.insert_subset hp (Finset.erase_subset_erase q ht.1),htet.2⟩
  have hqi : B.coord i q = 1 := by
    change B.coord i i.val = 1
    rw [← hB i,B.coord_apply_eq]
  have hsub : V.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) := by
    intro p hp
    refine visible_site hv hq hp (-B.coord i) (neg_neg_of_pos (by rw [hqi]; exact zero_lt_one))
      (neg_eq_zero.mpr (hz _ hp)) (fun z h' => neg_nonneg.mpr (hz _ h').le)
  have hle := card_le_card hsub
  rw [card_erase_of_mem hq] at hle
  omega

/- A partially filled cone whose rays are all true edges. Median
   slopes are different cells' distinct labels in this case. -/
lemma outer_subset {V W : Cell} {q : Point} {ts : List Cell} {T : Finset Cell}
    (hv : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization V ts)
    (hw' : W ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)))
    (hts : ∀ t ∈ T, t ∈ ts) (hne : T.Nonempty) (hpull : ∀ t ∈ T, q ∈ t)
    (hs : ∀ t ∈ T, t.erase q ⊆ W) :
    T.card + 2 ≤ W.card := by
  have hw : W ⊆ V.erase q := hw'.trans (filter_subset _ _)
  have ht (t : Cell) (h : t ∈ T) := hm.1 _ (hts _ h)
  have h3 (t : Cell) (h : t ∈ T) : (t.erase q).card = 3 := by
    rw [card_erase_of_mem (hpull _ h),(ht t h).2.1]
  obtain ⟨t,ht'⟩ := hne
  have hw3 : 3 ≤ W.card := (h3 _ ht').symm.trans_le (card_le_card (hs t ht'))
  obtain ⟨g,hgq,hg⟩ := expose_site hv hq
  obtain ⟨h,hh,hi⟩ := sweep_order hv hq hg
  let l := fun p => h p / g p
  obtain ⟨a,ha,z,_,b,hb,hl,hr,hbounds⟩ := middle_exists (l := l) (hi.mono (coe_subset.mpr hw)) hw3
  have hab : b ≠ a := fun e => (hl.trans hr).ne (congrArg l e.symm)
  let S := fun p => T.filter fun t =>
    p ∈ t ∧ ∃ x ∈ t.erase q, ∃ y ∈ t.erase q, l x < l p ∧ l p < l y
  let B := (W.erase a).erase b
  have hsub : T ⊆ B.biUnion S := by
    intro t htL
    have htl := htL
    have htw : t.erase q ⊆ W := hs _ htl
    obtain ⟨x,hx,p,hp,y,hy,hx',hy',_⟩ := middle_exists (l := l)
      (hi.mono (coe_subset.mpr (htw.trans hw))) (h3 t htl).ge
    have hpa : p ≠ a := fun e => ((hbounds x (htw hx)).1.trans_lt hx').ne (congrArg l e.symm)
    have hpb : p ≠ b := fun e => (hy'.trans_le (hbounds y (htw hy)).2).ne (congrArg l e)
    exact Finset.mem_biUnion.mpr ⟨p,mem_erase.mpr ⟨hpb,mem_erase.mpr ⟨hpa,htw hp⟩⟩,
      mem_filter.mpr ⟨htL,(mem_erase.mp hp).2,x,hx,y,hy,hx',hy'⟩⟩
  have hone (p : Point) (hp : p ∈ B) : (S p).card ≤ 1 := by
    have hpW := (mem_erase.mp (mem_erase.mp hp).2).2
    have hpV := hw hpW
    obtain ⟨f,hfq,hfp,hform⟩ := slope_form hgq hg hh hpV
    have hle := slice_bound (S := S p) hm (mem_erase.mp hpV).1 f hfq hfp (by
      intro u hu
      obtain ⟨hu',hpu,x,hx,y,hy,hx',hy'⟩ := mem_filter.mp hu
      have hul := hu'
      exact ⟨hts _ hul,hpull _ hul,hpu,x,(mem_erase.mp hx).2,
        y,(mem_erase.mp hy).2,(hform x (hw (hs u hul hx))).1.mpr hx',
        (hform y (hw (hs u hul hy))).2.mpr hy'⟩)
    exact hle.2 (exposed_pair (mem_filter.mp (hw' hpW)).2)
  have hle := ((card_le_card hsub).trans Finset.card_biUnion_le).trans (sum_le_sum hone)
  rw [sum_const_nat (m := 1) (fun _ _ => rfl)] at hle
  have hc : B.card = W.card - 1 - 1 := by
    unfold B
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab,hb⟩),card_erase_of_mem ha]
  change T.card + 2 ≤ W.card
  omega

lemma outer_cones {V : Cell} {q : Point} {ts L : List Cell}
    (hv : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization V (ts ++ L))
    (hd : L.Nodup) (hne : L ≠ []) (hpull : ∀ t ∈ L, q ∈ t)
    (hs : ∀ t ∈ L, t.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z))) :
    L.length + 2 ≤ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)).card := by
  rw [← List.toFinset_card_of_nodup hd]
  obtain ⟨t,ht⟩ := exists_mem_of_ne_nil L hne
  exact outer_subset hv hq hm (Finset.Subset.refl _)
    (fun _ h => mem_append_right ts (mem_toFinset.mp h))
    ⟨t,mem_toFinset.mpr ht⟩ (fun _ h => hpull _ (mem_toFinset.mp h))
    (fun _ h => hs _ (mem_toFinset.mp h))

theorem place_few {V : Cell} {q : Point} {ts : List Cell}
    (hv : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization (V.erase q) ts)
    (hne : ts ≠ []) (hd : ts.Nodup) :
    ∃ L : List Cell, IsTetrahedralization V (ts ++ L) ∧ (ts ++ L).Nodup ∧ L ≠ [] ∧
      L.length + 2 ≤ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)).card ∧
      ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        ∃ t ∈ ts, ShareTriangle v t ∧
          ∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p := by
  have hv' : IsVertexSet (insert q (V.erase q)) := by rwa [Finset.insert_erase hq]
  obtain ⟨L,hm',hd',hp,hL⟩ := place_vertex hv' (Finset.notMem_erase q V) hm hne hd
  rw [Finset.insert_erase hq] at hm'
  have hq' (t : Cell) (ht : t ∈ ts) : q ∉ t :=
    fun h => Finset.notMem_erase _ _ ((hm.1 _ ht).1 h)
  have hn : L ≠ [] := by
    intro e
    obtain ⟨t,ht,hqt⟩ := (hm'.2.1 q).mp (subset_convexHull ℝ _ hq)
    have hts : t ∈ ts := by simpa [e] using ht
    exact hq' t hts (vertex_in_face hv (hm'.1 _ ht).1 hq hqt)
  have hinfo : ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        ∃ t ∈ ts, ShareTriangle v t ∧
          ∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p := by
    intro v hvL
    obtain ⟨t,ht,F,hF,rfl,_,f,hnn,hfz,hfq⟩ := (hL v).mp hvL
    have htF : q ∉ F := fun h => hq' t ht (hF h)
    have hqt := hp _ hvL
    have htv := hm'.1 _ (mem_append_right ts hvL)
    refine ⟨hqt,?_,t,ht,?_,f,hfq,?_,hnn⟩
    · rw [Finset.erase_insert htF]
      exact fun p h => visible_site hv hq ((hm.1 _ ht).1 (hF h)) f hfq (hfz p h) hnn
    · apply triangle_of_switch htv hqt (hq' t ht)
      exact fun _ h he => hF ((mem_insert.mp h).resolve_left he)
    rw [Finset.erase_insert htF]
    exact hfz
  exact ⟨L,hm',hd',hn,outer_cones hv hq hm' (List.nodup_append.mp hd').2.1 hn hp
    (fun _ h => (hinfo _ h).2.1),hinfo⟩

/-! ### Circuit coverage and compatibility with the exterior -/

lemma side_formula {t : Cell} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (f : Point →ᵃ[ℝ] ℝ) {i j : t} (hij : i ≠ j)
    (hf : ∀ p ∈ t, p ≠ i.val → p ≠ j.val → f p = 0) (x : Point) :
    f x = f i.val * b.coord i x + f j.val * b.coord j x := by
  have he : f = f i.val • b.coord i + f j.val • b.coord j := by
    apply AffineMap.ext_on b.tot
    rintro _ ⟨k, rfl⟩
    change f (b k) = f i.val * b.coord i (b k) + f j.val * b.coord j (b k)
    by_cases h : i = k
    · subst k
      rw [b.coord_apply_eq, b.coord_apply_ne (Ne.symm hij), hb, mul_one, mul_zero, add_zero]
    by_cases h' : j = k
    · subst k
      rw [b.coord_apply_eq, b.coord_apply_ne hij, hb, mul_one, mul_zero, zero_add]
    rw [b.coord_apply_ne h, b.coord_apply_ne h', hb, mul_zero, mul_zero, add_zero]
    exact hf _ k.property (fun e => h (Subtype.ext e.symm)) (fun e => h' (Subtype.ext e.symm))
  exact DFunLike.congr_fun he x

/- Seen from q, the first point of the old tetrahedron lies on a face
   with strictly negative coordinate at q, even along nongeneric rays. -/
lemma old_circuit_cover {V t : Cell} {q x : Point} (ht : IsTet V t)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (hx : x ∈ region (insert q t)) :
    x ∈ region t ∨ ∃ i : t, b.coord i q < 0 ∧ x ∈ region (insert q (t.erase i.val)) := by
  have hn : (t : Set Point).Nonempty := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < t.card by rw [ht.2.1]; decide)
    exact ⟨p,hp⟩
  rw [region, Finset.coe_insert, convexHull_insert hn, convexJoin_singleton_left] at hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  rw [segment_eq_image_lineMap] at hxy
  obtain ⟨r, hr, rfl⟩ := hxy
  by_cases hq : q ∈ region t
  · exact Or.inl ((convex_convexHull ℝ _).lineMap_mem hq hy hr)
  obtain ⟨s, hs, _, hz, hm⟩ := first_parameter (closed_region t) hq hy
  rcases le_or_gt r s with h | h
  · obtain ⟨i, hi, hi'⟩ := first_face hb hs hz hm
    refine Or.inr ⟨i,hi,?_⟩
    have hz' : AffineMap.lineMap q y s ∈ region (insert q (t.erase i.val)) := by
      apply face_of_zero hb hz
      intro j hj
      rw [hb]
      exact mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => hj ((show j = i from Subtype.ext e) ▸ hi'), j.property⟩)
    have hqt : q ∈ region (insert q (t.erase i.val)) :=
      subset_convexHull ℝ _ (mem_insert_self _ _)
    have hy' := (convex_convexHull ℝ _).lineMap_mem hqt hz'
      (show r / s ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg hr.1 hs.le, (div_le_one hs).mpr h⟩)
    rwa [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ hs.ne'] at hy'
  left
  have hd : 0 < 1 - s := sub_pos.mpr (h.trans_le hr.2)
  have hk : (r - s) / (1 - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h.le) hd.le, (div_le_one hd).mpr (by linarith [hr.2])⟩
  have hmem := (convex_convexHull ℝ _).lineMap_mem hz hy hk
  rw [AffineMap.lineMap_lineMap_left, sub_mul, div_mul_cancel₀ _ hd.ne'] at hmem
  rwa [show 1 - (1 * (1 - s) - (r - s)) = r by ring] at hmem

lemma patch_face {V W o w v : Cell} {x z : Point}
    (ho : IsTet V o) (hv : IsTet W v) (hsub : v ⊆ insert x o)
    (he : region o ∩ region w = convexHull ℝ ((o : Set Point) ∩ (w : Set Point)))
    {d : AffineBasis o ℝ Point} (hd : ∀ i, d i = i.val)
    {i : o} (hi : i.val ∉ w) (hpos : 0 < d.coord i x)
    (hzo : z ∈ region o) (hzv : z ∈ region v) (hzw : z ∈ region w) :
    z ∈ convexHull ℝ ((v : Set Point) ∩ (w : Set Point)) := by
  have hzw' : z ∈ region (o ∩ w) := by
    rw [region, Finset.coe_inter, ← he]
    exact ⟨hzo,hzw⟩
  have hzero : d.coord i z = 0 :=
    zero_off_face hd (coe_subset.mpr Finset.inter_subset_left) hzw' (by
      rw [hd]; exact fun h => hi (mem_inter.mp h).2)
  have hnn (y : Point) (hy : y ∈ v) : 0 ≤ d.coord i y := by
    rcases mem_insert.mp (hsub hy) with rfl | h
    · exact hpos.le
    exact (cell_coords hd).mp (subset_convexHull ℝ _ h) i
  have hvo : z ∈ region (v ∩ o) := by
    obtain ⟨b,hb⟩ := cell_basis hv
    apply face_of_zero hb hzv
    intro j hj
    have hjv : b j ∈ v := by rw [hb]; exact j.property
    refine mem_inter.mpr ⟨hjv,(mem_insert.mp (hsub hjv)).resolve_left ?_⟩
    intro e
    have h := on_zero_face hb hzv _ hnn hzero hj
    rw [e] at h
    exact hpos.ne' h
  have hh : z ∈ convexHull ℝ ((↑(v ∩ o) : Set Point) ∩ ↑(o ∩ w)) := by
    rw [ho.2.2.convexHull_inter Finset.inter_subset_right Finset.inter_subset_left]
    exact ⟨hvo,hzw'⟩
  refine convexHull_mono ?_ hh
  exact fun _ h => ⟨(mem_inter.mp h.1).1,(mem_inter.mp h.2).2⟩

/- Every cell outside a closed flip misses a positive label. This
   suffices for all cross-pair face tests of the replacement. -/
lemma patch_compatible {V t w v : Cell} {q : Point} {ts : List Cell}
    (hm : IsTetrahedralization V ts) (ht : t ∈ ts) (hw : w ∈ ts)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (hold : ∀ i : t, b.coord i q < 0 → insert q (t.erase i.val) ∈ ts)
    {j : t} (hj : 0 < b.coord j q) (hmiss : j.val ∉ w) (hv : IsTet (insert q t) v) :
    region v ∩ region w = convexHull ℝ ((v : Set Point) ∩ (w : Set Point)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro z ⟨hzv,hzw⟩
  rcases old_circuit_cover (hm.1 _ ht) hb
      (convexHull_mono (coe_subset.mpr hv.1) hzv) with h | ⟨i,hi,h⟩
  · exact patch_face (hm.1 _ ht) hv hv.1
      (faces_meet hm ht hw (Finset.Subset.refl _) (Finset.Subset.refl _))
      hb hmiss hj h hzv hzw
  have hij : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
  let o := insert q (t.erase i.val)
  have ho := hold i hi
  obtain ⟨d,hd⟩ := cell_basis (hm.1 _ ho)
  have hjo : j.val ∈ o := mem_insert_of_mem (mem_erase.mpr
    ⟨fun e => hij (Subtype.ext e.symm),j.property⟩)
  let k : o := ⟨j.val,hjo⟩
  have hsub : insert q t ⊆ insert i.val o := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hyt
    · exact mem_insert_of_mem (mem_insert_self _ _)
    by_cases e : y = i.val
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨e,hyt⟩))
  have hdj : d.coord k j.val = 1 := by
    change d.coord k k.val = 1
    rw [← hd k,d.coord_apply_eq]
  have hdq : d.coord k q = 0 := by
    let l : o := ⟨q,mem_insert_self _ _⟩
    have hne : k ≠ l := by
      intro e
      have eq : j.val = q := congrArg Subtype.val e
      have htj : b.coord i q = 0 := by rw [← eq, ← hb j, b.coord_apply_ne hij]
      exact hi.ne htj
    change d.coord k l.val = 0
    rw [← hd l, d.coord_apply_ne hne]
  have hf (p : Point) (hp : p ∈ t) (hpi : p ≠ i.val) (hpj : p ≠ j.val) :
      d.coord k p = 0 := by
    let l : o := ⟨p,mem_insert_of_mem (mem_erase.mpr ⟨hpi,hp⟩)⟩
    change d.coord k l.val = 0
    rw [← hd l, d.coord_apply_ne (show k ≠ l from fun e => hpj (congrArg Subtype.val e.symm))]
  have hp : 0 < d.coord k i.val := by
    have e := side_formula hb _ hij hf q
    rw [hdq,hdj,one_mul] at e
    by_contra! hle
    linarith [mul_nonneg_of_nonpos_of_nonpos hle hi.le]
  exact patch_face (hm.1 _ ho) hv (hv.1.trans hsub)
    (faces_meet hm ho hw (Finset.Subset.refl _) (Finset.Subset.refl _))
    hd (i := k) hmiss hp h hzv hzw

/-! ### Expanding a path by several cliques -/

/- A path can be expanded into cliques simultaneously. Only the
   ports used by consecutive blocks must be compatible. -/
lemma expand_blocks {P : List Cell} {R : Cell → Cell → Prop}
    (B : Cell → List Cell) (A : Cell → Cell → Cell → Prop)
    (hd : P.Nodup) (hc : P.IsChain R)
    (hb : ∀ x ∈ P, B x ≠ [] ∧ (B x).Nodup ∧
      ∀ v ∈ B x, ∀ w ∈ B x, v ≠ w → ShareTriangle v w)
    (hp : ∀ x ∈ P, ∀ y ∈ P, R x y →
      ∃ v ∈ B x, ∃ w ∈ B y, A x y v ∧ A y x w ∧ ShareTriangle v w)
    (hu : ∀ x ∈ P, ∀ v ∈ B x, ∀ y ∈ P, ∀ z ∈ P, A x y v → A x z v →
      y = z ∨ B x = [v]) :
    ∃ L : List Cell, L.Perm (P.flatMap B) ∧ L.IsChain ShareTriangle := by
  have aux (x : Cell) (xs : List Cell) (hsub : ∀ t ∈ x :: xs, t ∈ P)
      (hd' : (x :: xs).Nodup) (hc' : (x :: xs).IsChain R) (F : Cell → Prop)
      (hf : ∃ v ∈ B x, F v) (hentry : ∀ y ∈ xs, ∀ w ∈ B x, A x y w →
        ∃ v ∈ B x, F v ∧ (v = w → B x = [w])) :
      ∃ v M, F v ∧ (v :: M).Perm ((x :: xs).flatMap B) ∧ (v :: M).IsChain ShareTriangle := by
    induction xs generalizing x F with
    | nil =>
      obtain ⟨v,hv,hf'⟩ := hf
      obtain ⟨_,hn,hcl⟩ := hb x (hsub x mem_cons_self)
      have he := (perm_cons_erase hv).symm
      exact ⟨v,_,hf',by simpa using he,clique_reorder he hn hcl⟩
    | cons y ys ih =>
      have hx := hsub x mem_cons_self
      have hy := hsub y (by simp)
      obtain ⟨_,hn,hcl⟩ := hb x hx
      obtain ⟨hxy,hc''⟩ := isChain_cons_cons.mp hc'
      obtain ⟨w,hw,u,hu',haw,hau,hwu⟩ := hp x hx y hy hxy
      obtain ⟨v,hv,hfv,hvw⟩ := hentry y mem_cons_self w hw haw
      obtain ⟨u',M,rfl,hm,hcm⟩ := ih y (fun _ h => hsub _ (List.mem_cons_of_mem x h))
        (List.nodup_cons.mp hd').2 hc'' (fun v' => u = v') ⟨u,hu',rfl⟩ (by
          intro z hz s hs hzs
          refine ⟨u,hu',rfl,?_⟩
          rintro rfl
          exact (hu _ hy _ hu' _ hx _ (hsub z (by simp [hz])) hau hzs).resolve_left
            (by rintro rfl; exact hd'.notMem (List.mem_cons_of_mem _ hz)))
      rw [List.flatMap_cons]
      by_cases e : v = w
      · subst w
        have hperm : [v].Perm (B x) := by rw [hvw rfl]
        exact ⟨v,u :: M,hfv,hperm.append hm,isChain_cons_cons.mpr ⟨hwu,hcm⟩⟩
      obtain ⟨K,hK⟩ := put_ends hv hw e
      have hpath := path_splice (v :: K) M w u (clique_reorder hK hn hcl) hcm hwu
      have hperm := hK.append hm
      rw [List.append_assoc,List.singleton_append] at hperm
      exact ⟨v,_,hfv,hperm,hpath⟩
  cases P with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x xs =>
    obtain ⟨v,hv⟩ := exists_mem_of_ne_nil _ (hb x mem_cons_self).1
    obtain ⟨w,M,_,hM,hcM⟩ := aux x xs (fun _ h => h) hd hc (fun _ => True)
      ⟨v,hv,trivial⟩ (by
        intro y hy u hu' _
        by_cases h : ∃ w ∈ B x, w ≠ u
        · obtain ⟨w,hw,hw'⟩ := h
          exact ⟨w,hw,trivial,fun e => (hw' e).elim⟩
        push Not at h
        refine ⟨u,hu',trivial,fun _ => ?_⟩
        have hn := (hb x mem_cons_self).2.1
        have he := perm_cons_erase hu'
        have hem : (B x).erase u = [] := by
          by_contra hne
          obtain ⟨w',hw'⟩ := exists_mem_of_ne_nil _ hne
          have hh := h _ (List.mem_of_mem_erase hw')
          exact (he.nodup_iff.mp hn).notMem (hh ▸ hw')
        rw [hem] at he
        exact List.perm_singleton.mp he)
    exact ⟨_,hM,hcM⟩

/-! ### Simultaneous replacements around a common face -/

lemma affine_weight {t : Cell} (b : AffineBasis t ℝ Point)
    (f : Point →ᵃ[ℝ] ℝ) (q : Point) :
    ∑ j, b.coord j q * f (b j) = f q := by
  have eq := Finset.univ.map_affineCombination b (fun j => b.coord j q)
    (b.sum_coord_apply_eq_one q) f
  rw [b.affineCombination_coord_eq_self, Finset.univ.affineCombination_eq_linear_combination
    _ _ (b.sum_coord_apply_eq_one q)] at eq
  simpa [smul_eq_mul, Function.comp_def] using eq.symm

lemma side_bound {t : Cell} {q : Point} {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (f : Point →ᵃ[ℝ] ℝ) (hn : ∀ p ∈ t, 0 ≤ f p)
    (hz : ∀ i, 0 < b.coord i q → f i.val = 0) :
    f q ≤ 0 ∧ (f q = 0 → ∀ i, b.coord i q < 0 → f i.val = 0) := by
  have hnp (i : t) (_ : i ∈ Finset.univ) : b.coord i q * f (b i) ≤ 0 := by
    rw [hb]
    rcases le_or_gt (b.coord i q) 0 with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg h (hn _ i.property)
    rw [hz i h,mul_zero]
  rw [← affine_weight b f q]
  refine ⟨Finset.sum_nonpos hnp,?_⟩
  intro he i hi
  have h := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp he i (Finset.mem_univ i)
  rw [hb] at h
  exact (mul_eq_zero.mp h).resolve_left hi.ne

/- If the two hosts have the same positive labels, a separating
   plane between them also contains q. -/
lemma axis_sep {V t u J : Cell} {q : Point} {M : List Cell}
    (hm : IsTetrahedralization V M) (ht : t ∈ M) (hu : u ∈ M) (hne : t ≠ u)
    {b : AffineBasis t ℝ Point} {d : AffineBasis u ℝ Point}
    (hb : ∀ i, b i = i.val) (hd : ∀ i, d i = i.val)
    (htJ : ∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p)
    (huJ : ∀ p, p ∈ J ↔ ∃ i : u, 0 < d.coord i q ∧ i.val = p) :
    ∃ f : Point →ᵃ[ℝ] ℝ, f q = 0 ∧ (∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u)) ∧
      (∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t)) := by
  obtain ⟨f,hft,hfu⟩ := exact_separator (hm.1 _ ht) (hm.1 _ hu) (hm.2.2 _ ht _ hu hne)
  refine ⟨f,le_antisymm ?_ ?_,hft,hfu⟩
  · refine (side_bound hb f (fun _ h => (hft _ h).1) ?_).1
    intro i hi
    obtain ⟨k,_,e⟩ := (huJ _).mp ((htJ _).mpr ⟨i,hi,rfl⟩)
    exact le_antisymm (hfu _ (e ▸ k.property)).1 (hft _ i.property).1
  · refine neg_nonpos.mp (side_bound hd (-f) (fun _ h => neg_nonneg.mpr (hfu _ h).1) ?_).1
    intro i hi
    obtain ⟨k,_,e⟩ := (htJ _).mp ((huJ _).mpr ⟨i,hi,rfl⟩)
    exact neg_eq_zero.mpr (le_antisymm (hfu _ i.property).1 (hft _ (e ▸ k.property)).1)

lemma axis_cross {t u : Cell} {q j k : Point}
    {K : List Cell} (hm : IsTetrahedralization (insert q t) K)
    (hj : insert q (t.erase j) ∈ K) (hk : insert q (t.erase k) ∈ K)
    (hw : IsTet (insert q u) (insert q (u.erase k)))
    (f : Point →ᵃ[ℝ] ℝ) (hq : f q = 0)
    (hft : ∀ p ∈ t, 0 ≤ f p ∧ (f p = 0 → p ∈ u))
    (hfu : ∀ p ∈ u, f p ≤ 0 ∧ (f p = 0 → p ∈ t)) :
    region (insert q (t.erase j)) ∩ region (insert q (u.erase k)) =
      convexHull ℝ ((↑(insert q (t.erase j)) : Set Point) ∩ ↑(insert q (u.erase k))) := by
  let v := insert q (t.erase j)
  let w := insert q (u.erase k)
  let s := insert q (t.erase k)
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro z ⟨hzv,hzw⟩
  have hp : 0 ≤ f z := by
    apply affine_nonneg_hull f _ hzv
    intro p h
    rcases mem_insert.mp h with rfl | h'
    · exact hq.ge
    exact (hft _ (mem_erase.mp h').2).1
  have hn (p : Point) (h : p ∈ w) : 0 ≤ (-f : Point →ᵃ[ℝ] ℝ) p := by
    apply neg_nonneg.mpr
    rcases mem_insert.mp h with rfl | h'
    · exact hq.le
    exact (hfu _ (mem_erase.mp h').2).1
  have h0 : (-f : Point →ᵃ[ℝ] ℝ) z = 0 :=
    le_antisymm (neg_nonpos.mpr hp) (affine_nonneg_hull (-f) hn hzw)
  have hz : z ∈ region (s ∩ w) := by
    obtain ⟨b,hb⟩ := cell_basis hw
    apply face_of_zero hb hzw
    intro i hi
    have hw' : b i ∈ w := by rw [hb]; exact i.property
    refine mem_inter.mpr ⟨?_,hw'⟩
    have he : f (b i) = 0 := neg_eq_zero.mp (on_zero_face hb hzw _ hn h0 hi)
    rcases mem_insert.mp hw' with h | h
    · exact mem_insert.mpr (.inl h)
    obtain ⟨hne,hu⟩ := mem_erase.mp h
    exact mem_insert_of_mem (mem_erase.mpr ⟨hne,(hfu _ hu).2 he⟩)
  have hz' : z ∈ convexHull ℝ ((v : Set Point) ∩ ↑(s ∩ w)) := by
    rw [← faces_meet hm hj hk (Finset.Subset.refl _) Finset.inter_subset_left]
    exact ⟨hzv,hz⟩
  refine convexHull_mono ?_ hz'
  exact fun _ h => ⟨h.1,(mem_inter.mp h.2).2⟩

lemma swap_lists {V J : Cell} {P L : List Cell} {q : Point}
    (hm : IsTetrahedralization V (P ++ L))
    (ho : ∀ t ∈ P, J ⊆ t → q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ i, b i = i.val) ∧ (∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p) ∧
      ∀ i : t, b.coord i q < 0 → insert q (t.erase i.val) ∈ L) :
    ∃ B : Cell → List Cell, (∀ x ∈ P, B x ≠ [] ∧ (B x).Nodup ∧
      ∀ v ∈ B x, ∀ w ∈ B x, v ≠ w → ShareTriangle v w) ∧
      ∀ t ∈ P, (¬ J ⊆ t → B t = [t]) ∧
      (J ⊆ t → IsTetrahedralization (insert q t) (B t) ∧
        ∀ v, v ∈ B t ↔ ∃ j ∈ J, insert q (t.erase j) = v) := by
  have aux (t : Cell) : ∃ K : List Cell, (t ∈ P → K ≠ [] ∧ K.Nodup ∧
      ∀ v ∈ K, ∀ w ∈ K, v ≠ w → ShareTriangle v w) ∧
      (t ∈ P → (¬ J ⊆ t → K = [t]) ∧
      (J ⊆ t → IsTetrahedralization (insert q t) K ∧
        ∀ v, v ∈ K ↔ ∃ j ∈ J, insert q (t.erase j) = v)) := by
    by_cases h : t ∈ P ∧ J ⊆ t
    · obtain ⟨hqt,b,hb,hJ,_⟩ := ho t h.1 h.2
      obtain ⟨K,hK,he,hd,hk,hpair⟩ :=
        circuit_mesh (hm.1 _ (mem_append_left L h.1)) hqt hb
      refine ⟨K, fun _ => ⟨he,hd,hpair⟩, fun _ =>
        ⟨fun hn => (hn h.2).elim,fun _ => ⟨hK,?_⟩⟩⟩
      intro v
      rw [hk]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨_,(hJ _).mpr ⟨i,hi,rfl⟩,rfl⟩
      rintro ⟨j,hj,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (hJ _).mp hj
      exact ⟨i,hi,rfl⟩
    exact ⟨[t], by simp, fun ht => ⟨fun _ => rfl,fun hJ => (h ⟨ht,hJ⟩).elim⟩⟩
  choose B hB using aux
  exact ⟨B,fun t => (hB t).1,fun t => (hB t).2⟩

lemma swap_fresh {V J t : Cell} {P L : List Cell} {q j : Point}
    (hm : IsTetrahedralization V (P ++ L))
    (ho : ∀ t ∈ P, J ⊆ t → q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ i, b i = i.val) ∧ (∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p) ∧
      ∀ i : t, b.coord i q < 0 → insert q (t.erase i.val) ∈ L)
    (ht : t ∈ P) (hJ : J ⊆ t) (hj : j ∈ J) :
    insert q (t.erase j) ∉ P ++ L := by
  obtain ⟨hqt,b,hb,hpos,_⟩ := ho t ht hJ
  obtain ⟨i,hi,rfl⟩ := (hpos j).mp hj
  intro hw
  have ht' := mem_append_left L ht
  have hne : t ≠ insert q (t.erase i.val) := fun e =>
    hqt (by rw [e]; exact mem_insert_self _ _)
  obtain ⟨y,hy,hyt,k,hk,hneg⟩ := outside_tip (hm.1 _ ht') (hm.1 _ hw) hne
    (hm.2.2 _ ht' _ hw hne) hb
  have he : y = q := (mem_insert.mp hy).resolve_right
    (fun h => hyt (mem_erase.mp h).2)
  have he' : k = i := by
    apply Subtype.ext
    by_contra hn
    exact hk (mem_insert_of_mem (mem_erase.mpr ⟨hn,k.property⟩))
  rw [he,he'] at hneg
  exact hi.not_ge hneg.le

lemma swap_unique {J t u : Cell} {q i j : Point} (ht : J ⊆ t) (hu : J ⊆ u)
    (hqt : q ∉ t) (hqu : q ∉ u) (hi : i ∈ J) (hj : j ∈ J)
    (he : insert q (t.erase i) = insert q (u.erase j)) :
    t = u ∧ i = j := by
  have hf := congrArg (fun s : Cell => s.erase q) he
  change (insert q (t.erase i)).erase q = (insert q (u.erase j)).erase q at hf
  rw [Finset.erase_insert (fun h => hqt (mem_erase.mp h).2),
      Finset.erase_insert (fun h => hqu (mem_erase.mp h).2)] at hf
  have hij : i = j := by
    by_contra hn
    have h : i ∈ u.erase j := mem_erase.mpr ⟨hn,hu hi⟩
    rw [← hf] at h
    exact Finset.notMem_erase _ _ h
  refine ⟨?_,hij⟩
  subst j
  have h := congrArg (insert i) hf
  rwa [Finset.insert_erase (ht hi),Finset.insert_erase (hu hi)] at h

lemma swap_nodup {V J : Cell} {P L : List Cell} {q : Point} {B : Cell → List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (ho : ∀ t ∈ P, J ⊆ t → q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ i, b i = i.val) ∧ (∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p) ∧
      ∀ i : t, b.coord i q < 0 → insert q (t.erase i.val) ∈ L)
    (hs : ∀ t ∈ P, (¬ J ⊆ t → B t = [t]) ∧
      (J ⊆ t → IsTetrahedralization (insert q t) (B t) ∧
        ∀ v, v ∈ B t ↔ ∃ j ∈ J, insert q (t.erase j) = v))
    (hb : ∀ x ∈ P, B x ≠ [] ∧ (B x).Nodup ∧
      ∀ v ∈ B x, ∀ w ∈ B x, v ≠ w → ShareTriangle v w) :
    (P.flatMap B ++ L.filter fun w => decide (¬ J ⊆ w)).Nodup := by
  have hne (t : Cell) (ht : t ∈ P) (v : Cell) (hv : v ∈ B t) (h : J ⊆ t) :
      v ∉ P ++ L := by
    obtain ⟨j,hj,rfl⟩ := (((hs _ ht).2 h).2 _).mp hv
    exact swap_fresh hm ho ht h hj
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨fun x hx => (hb _ hx).2.1,?_⟩,
    (List.nodup_append.mp hd).2.1.filter _,?_⟩
  · apply List.Pairwise.imp_of_mem _ hd.of_append_left
    intro t u ht hu htu v hv hv'
    change v ∈ B t at hv
    change v ∈ B u at hv'
    by_cases h : J ⊆ t
    · by_cases h' : J ⊆ u
      · obtain ⟨j,hj,e⟩ := (((hs _ ht).2 h).2 _).mp hv
        obtain ⟨k,hk,e'⟩ := (((hs _ hu).2 h').2 _).mp hv'
        exact htu (swap_unique h h' (ho _ ht h).1 (ho _ hu h').1 hj hk (e.trans e'.symm)).1
      rw [(hs _ hu).1 h'] at hv'
      exact hne _ ht _ hv h (List.mem_singleton.mp hv' ▸ mem_append_left L hu)
    rw [(hs _ ht).1 h] at hv
    have he := List.mem_singleton.mp hv
    subst v
    by_cases h' : J ⊆ u
    · exact hne _ hu _ hv' h' (mem_append_left L ht)
    rw [(hs _ hu).1 h'] at hv'
    exact htu (List.mem_singleton.mp hv')
  · intro v hv w hw e
    subst w
    obtain ⟨t,ht,hv⟩ := List.mem_flatMap.mp hv
    have hw' := (List.mem_filter.mp hw).1
    by_cases h : J ⊆ t
    · exact hne _ ht _ hv h (mem_append_right P hw')
    rw [(hs _ ht).1 h] at hv
    exact hd.disjoint ht ((List.mem_singleton.mp hv) ▸ hw')

lemma swap_mem {J : Cell} {P L : List Cell} {q : Point} {B : Cell → List Cell}
    (hs : ∀ t ∈ P, (¬ J ⊆ t → B t = [t]) ∧
      (J ⊆ t → IsTetrahedralization (insert q t) (B t) ∧
        ∀ v, v ∈ B t ↔ ∃ j ∈ J, insert q (t.erase j) = v)) (w : Cell) :
    w ∈ P.flatMap B ++ L.filter (fun u => decide (¬ J ⊆ u)) ↔
      (w ∈ P ++ L ∧ ¬ J ⊆ w) ∨ ∃ t ∈ P, J ⊆ t ∧ w ∈ B t := by
  rw [mem_append,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨t,ht,hw⟩|⟨hw,hn⟩)
    · by_cases h : J ⊆ t
      · exact Or.inr ⟨t,ht,h,hw⟩
      rw [(hs _ ht).1 h] at hw
      obtain rfl := List.mem_singleton.mp hw
      exact Or.inl ⟨mem_append_left _ ht,h⟩
    exact Or.inl ⟨mem_append_right _ hw,hn⟩
  rintro (⟨hw,h⟩|⟨t,ht,_,hw⟩)
  · rcases mem_append.mp hw with h' | h'
    · exact Or.inl ⟨w,h',by rw [(hs _ h').1 h]; simp⟩
    exact Or.inr ⟨h',h⟩
  exact Or.inl ⟨t,ht,hw⟩

lemma swap_ports {V J : Cell} {P L : List Cell} {q : Point} {B : Cell → List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (hd : P.Nodup)
    (hc : P.IsChain (fun t u => ShareTriangle t u ∧ ¬(J ⊆ t ∧ J ⊆ u)))
    (ho : ∀ t ∈ P, J ⊆ t → q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ i, b i = i.val) ∧ (∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p) ∧
      ∀ i : t, b.coord i q < 0 → insert q (t.erase i.val) ∈ L)
    (hs : ∀ t ∈ P, (¬ J ⊆ t → B t = [t]) ∧
      (J ⊆ t → IsTetrahedralization (insert q t) (B t) ∧
        ∀ v, v ∈ B t ↔ ∃ j ∈ J, insert q (t.erase j) = v))
    (hb : ∀ x ∈ P, B x ≠ [] ∧ (B x).Nodup ∧
      ∀ v ∈ B x, ∀ w ∈ B x, v ≠ w → ShareTriangle v w) :
    ∃ K : List Cell, K.Perm (P.flatMap B) ∧ K.IsChain ShareTriangle := by
  let A := fun t u v : Cell => J ⊆ t →
    ∃ j ∈ J, j ∉ u ∧ t.erase j ⊆ u ∧ insert q (t.erase j) = v
  have hport (t : Cell) (ht : t ∈ P) (u : Cell) (hu : u ∈ P)
      (htu : ShareTriangle t u) (hjt : J ⊆ t) (hju : ¬ J ⊆ u) :
      ∃ v ∈ B t, A t u v ∧ ShareTriangle v u := by
    obtain ⟨j,hj,hju'⟩ := Finset.not_subset.mp hju
    have hf := shared_face (hm.1 _ (mem_append_left L ht)) htu (hjt hj) hju'
    obtain ⟨hmt,hbt⟩ := (hs t ht).2 hjt
    have hv := (hbt _).mpr ⟨j,hj,rfl⟩
    have htet := hmt.1 _ hv
    have hq : q ∉ u := by
      intro hqu
      have e : insert q (t.erase j) = u := eq_of_subset_of_card_le
        (Finset.insert_subset hqu hf) (by rw [htet.2.1,(hm.1 _ (mem_append_left L hu)).2.1])
      exact swap_fresh hm ho ht hjt hj (by rw [e]; exact mem_append_left L hu)
    exact ⟨_,hv,fun _ => ⟨j,hj,hju',hf,rfl⟩,triangle_of_switch htet
      (mem_insert_self _ _) hq (fun _ h hn => hf ((mem_insert.mp h).resolve_left hn))⟩
  refine expand_blocks B A hd hc hb ?_ ?_
  · rintro t ht u hu ⟨htu,hn⟩
    by_cases hjt : J ⊆ t
    · have hju := fun h => hn ⟨hjt,h⟩
      obtain ⟨v,hv,ha,hvu⟩ := hport _ ht _ hu htu hjt hju
      exact ⟨v,hv,u,by rw [(hs _ hu).1 hju]; simp,ha,fun h => (hju h).elim,hvu⟩
    by_cases hju : J ⊆ u
    · obtain ⟨w,hw,ha,hwt⟩ := hport _ hu _ ht (share_symm htu) hju hjt
      exact ⟨t,by rw [(hs _ ht).1 hjt]; simp,w,hw,fun h => (hjt h).elim,ha,share_symm hwt⟩
    exact ⟨t,by rw [(hs _ ht).1 hjt]; simp,u,by rw [(hs _ hu).1 hju]; simp,
      fun h => (hjt h).elim,fun h => (hju h).elim,htu⟩
  intro t ht v hv u hu w hw hau haw
  by_cases h : J ⊆ t
  · obtain ⟨i,hi,hiu,hfu,he⟩ := hau h
    obtain ⟨j,hj,hjw,hfw,he'⟩ := haw h
    have hn := (ho _ ht h).1
    have heq := (swap_unique h h hn hn hi hj (he.trans he'.symm)).2
    subst j
    have heq : t ≠ u ∧ t ≠ w :=
      ⟨fun e => hiu (e ▸ h hi), fun e => hjw (e ▸ h hi)⟩
    exact Or.inl (unique_port hm (mem_append_left L ht)
      (mem_append_left L hu) (mem_append_left L hw) heq.1 heq.2 (h hi) hfu hfw)
  rw [(hs _ ht).1 h] at hv ⊢
  exact Or.inr (by rw [List.mem_singleton.mp hv])

lemma swap_mesh {V J : Cell} {P L : List Cell} {q : Point} {B : Cell → List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (hq : q ∈ V)
    (ho : ∀ t ∈ P, J ⊆ t → q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ i, b i = i.val) ∧ (∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p) ∧
      ∀ i : t, b.coord i q < 0 → insert q (t.erase i.val) ∈ L)
    (hl : ∀ w ∈ L, J ⊆ w → ∃ t ∈ P, J ⊆ t ∧ w ⊆ insert q t)
    (hs : ∀ t ∈ P, (¬ J ⊆ t → B t = [t]) ∧
      (J ⊆ t → IsTetrahedralization (insert q t) (B t) ∧
        ∀ v, v ∈ B t ↔ ∃ j ∈ J, insert q (t.erase j) = v)) :
    IsTetrahedralization V (P.flatMap B ++ L.filter fun w => decide (¬ J ⊆ w)) := by
  let M := P.flatMap B ++ L.filter fun w => decide (¬ J ⊆ w)
  have htet (w : Cell) (hw : w ∈ M) : IsTet V w := by
    rcases (swap_mem hs w).mp hw with ⟨hw',_⟩ | ⟨t,ht,hJ,hw'⟩
    · exact hm.1 _ hw'
    have h := ((hs _ ht).2 hJ).1.1 _ hw'
    exact ⟨h.1.trans (Finset.insert_subset hq (hm.1 _ (mem_append_left _ ht)).1),h.2⟩
  have hmix (t : Cell) (ht : t ∈ P) (hJ : J ⊆ t)
      (v : Cell) (hv : v ∈ B t) (w : Cell) (hw : w ∈ P ++ L) (hn : ¬ J ⊆ w) :
      region v ∩ region w = convexHull ℝ ((v : Set Point) ∩ (w : Set Point)) := by
    obtain ⟨_,b,hb,hpos,hneg⟩ := ho t ht hJ
    obtain ⟨j,hj,hjw⟩ := Finset.not_subset.mp hn
    obtain ⟨i,hi,rfl⟩ := (hpos j).mp hj
    exact patch_compatible hm (mem_append_left L ht) hw hb
      (fun k hk => mem_append_right _ (hneg k hk)) hi hjw (((hs _ ht).2 hJ).1.1 _ hv)
  refine ⟨htet,?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨w,hw,hzw⟩ := (hm.2.1 z).mp hz
      by_cases h : J ⊆ w
      · obtain ⟨t,ht,hJ,hsub⟩ : ∃ t ∈ P, J ⊆ t ∧ w ⊆ insert q t := by
          rcases mem_append.mp hw with h' | h'
          · exact ⟨w,h',h,Finset.subset_insert _ _⟩
          exact hl _ h' h
        obtain ⟨v,hv,hzv⟩ := (((hs _ ht).2 hJ).1.2.1 z).mp
          (convexHull_mono (coe_subset.mpr hsub) hzw)
        exact ⟨v,(swap_mem hs v).mpr (.inr ⟨t,ht,hJ,hv⟩),hzv⟩
      exact ⟨w,(swap_mem hs w).mpr (.inl ⟨hw,h⟩),hzw⟩
    rintro ⟨w,hw,hz⟩
    exact convexHull_mono (coe_subset.mpr (htet w hw).1) hz
  intro v hv w hw hne
  rcases (swap_mem hs v).mp hv with ⟨hv',hnv⟩ | ⟨t,ht,hJ,hv'⟩ <;>
    rcases (swap_mem hs w).mp hw with ⟨hw',hnw⟩ | ⟨u,hu,hJ',hw'⟩
  · exact hm.2.2 _ hv' _ hw' hne
  · rw [Set.inter_comm,Set.inter_comm (v : Set Point)]
    exact hmix u hu hJ' w hw' v hv' hnv
  · exact hmix t ht hJ v hv' w hw' hnw
  obtain ⟨hmt,hbt⟩ := (hs _ ht).2 hJ
  obtain ⟨hmu,hbu⟩ := (hs _ hu).2 hJ'
  by_cases he : t = u
  · subst u
    exact hmt.2.2 _ hv' _ hw' hne
  obtain ⟨_,b,hb,hbt',_⟩ := ho t ht hJ
  obtain ⟨_,d,hd,hbu',_⟩ := ho u hu hJ'
  obtain ⟨f,hfq,hft,hfu⟩ := axis_sep hm (mem_append_left L ht)
    (mem_append_left L hu) he hb hd hbt' hbu'
  obtain ⟨j,hj,rfl⟩ := (hbt v).mp hv'
  obtain ⟨k,hk,rfl⟩ := (hbu w).mp hw'
  exact axis_cross hmt hv' ((hbt _).mpr ⟨k,hk,rfl⟩) (hmu.1 _ hw') f hfq hft hfu

/- A closed collection of replacements around a common face J,
   provided the old path never goes directly from one host to another. -/
theorem swap_axis {V J : Cell} {P L : List Cell} {q : Point}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (he : P ≠ []) (hq : q ∈ V)
    (hc : P.IsChain (fun t u => ShareTriangle t u ∧ ¬(J ⊆ t ∧ J ⊆ u)))
    (ho : ∀ t ∈ P, J ⊆ t → q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ i, b i = i.val) ∧ (∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p) ∧
      ∀ i : t, b.coord i q < 0 → insert q (t.erase i.val) ∈ L)
    (hl : ∀ w ∈ L, J ⊆ w → ∃ t ∈ P, J ⊆ t ∧ w ⊆ insert q t) :
    ∃ K : List Cell, IsTetrahedralization V (K ++ L.filter fun w => decide (¬ J ⊆ w)) ∧
      (K ++ L.filter fun w => decide (¬ J ⊆ w)).Nodup ∧ K ≠ [] ∧ K.IsChain ShareTriangle ∧
      ∀ y ∈ K, y ∉ P → ∃ u ∈ P, J ⊆ u ∧ ∃ j ∈ J, y = insert q (u.erase j) := by
  obtain ⟨B,hb,hs⟩ := swap_lists hm ho
  obtain ⟨K,hK,hch⟩ := swap_ports hm hd.of_append_left hc ho hs hb
  have hp := hK.symm.append_right (L.filter fun w => decide (¬ J ⊆ w))
  refine ⟨K, mesh_perm hp (swap_mesh hm hq ho hl hs),
    hp.nodup_iff.mp (swap_nodup hm hd ho hs hb), ?_,hch,?_⟩
  case refine_2 =>
    intro y hy hn
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp (hK.mem_iff.mp hy)
    by_cases hj : J ⊆ u
    · obtain ⟨j,hj',he⟩ := (((hs _ hu).2 hj).2 y).mp h
      exact ⟨u,hu,hj,j,hj',he.symm⟩
    rw [(hs _ hu).1 hj] at h
    exact (hn ((List.mem_singleton.mp h).symm ▸ hu)).elim
  obtain ⟨x,hx⟩ := exists_mem_of_ne_nil P he
  obtain ⟨v,hv⟩ := exists_mem_of_ne_nil _ (hb _ hx).1
  have hmem := hK.mem_iff.mpr (List.mem_flatMap.mpr ⟨x,hx,hv⟩)
  rintro rfl
  exact not_mem_nil hmem

/-! ### Certifying the replacement set and routing across consecutive hosts -/

lemma close_star {V J : Cell} {M : List Cell}
    (hm : IsTetrahedralization V M) (A : Cell → Prop)
    {t : Cell} (ht : t ∈ M) (hat : A t) (hJ : J ⊆ t) (hn : J.Nonempty)
    (hstep : ∀ v ∈ M, A v → ∀ w ∈ M, ShareTriangle v w → J ⊆ w → A w) :
    ∀ w ∈ M, J ⊆ w → A w := by
  obtain ⟨b,hb⟩ := cell_basis (hm.1 _ ht)
  let I := Finset.univ.filter fun i : t => i.val ∈ J
  obtain ⟨p,hp⟩ := hn
  have hi : I.Nonempty := ⟨⟨p,hJ hp⟩,mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨z,hzt,hp',hz'⟩ := center_of_face hb I hi
  have hz : z ∈ region J := by
    apply face_of_zero hb hzt
    intro i hi'
    rw [hb]
    exact (mem_filter.mp (show i ∈ I from by by_contra h; exact hi' (hz' i h))).2
  intro u hu hju
  by_contra hnu
  obtain ⟨v,hv,w,hw,hav,hnw,hsh,_,hzw⟩ := star_cut hm A ht hu hat hnu hzt
    (convexHull_mono (coe_subset.mpr hju) hz)
  apply hnw (hstep _ hv hav _ hw hsh ?_)
  intro y hy
  let i : t := ⟨y,hJ hy⟩
  have hi' := hp' i (mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  have hztw : z ∈ convexHull ℝ ((t : Set Point) ∩ (w : Set Point)) := by
    rw [← faces_meet hm ht hw (Finset.Subset.refl _) (Finset.Subset.refl _)]
    exact ⟨hzt,hzw⟩
  by_contra h
  exact hi'.ne' (zero_off_face hb Set.inter_subset_left hztw (by rw [hb]; exact fun e => h e.2))

lemma wall_closed {V t u : Cell} {M : List Cell}
    (hm : IsTetrahedralization V M) (ht : t ∈ M) (hu : u ∈ M)
    (hs : ShareTriangle t u) {a : Point} (ha : a ∈ t) (hau : a ∉ u)
    (f : Point →ᵃ[ℝ] ℝ) (hfa : 0 < f a) (hf : ∀ p ∈ t, p ≠ a → f p = 0)
    (hn : ∀ p ∈ V, 0 ≤ f p) : False := by
  obtain ⟨b,hb⟩ := cell_basis (hm.1 _ ht)
  have hne : t ≠ u := by rintro rfl; exact hau ha
  obtain ⟨y,hy,_,i,hi,hneg⟩ := outside_tip (hm.1 _ ht) (hm.1 _ hu) hne
    (hm.2.2 _ ht _ hu hne) hb
  have he : i.val = a := by
    by_contra h
    exact hi (shared_face (hm.1 _ ht) hs ha hau (mem_erase.mpr ⟨h,i.property⟩))
  subst a
  exact no_support hb i (subset_convexHull ℝ _ ((hm.1 _ hu).1 hy)) hneg f hfa hf hn

lemma force_wall {V t u v : Cell} {M : List Cell} (hm : IsTetrahedralization V M)
    (ht : t ∈ M) (hu : u ∈ M) (hv : v ∈ M)
    (hs : ShareTriangle t u) {a : Point} (ha : a ∈ t) (hau : a ∉ u) (hav : a ∉ v)
    (hf : ∀ p ∈ t, p ≠ a → p ∈ v) : u = v :=
  unique_port hm ht hu hv (by rintro rfl; exact hau ha) (by rintro rfl; exact hav ha)
    ha (shared_face (hm.1 _ ht) hs ha hau)
    (fun _ h => hf _ (mem_erase.mp h).2 (mem_erase.mp h).1)

lemma gap_or_chain {P : List Cell} (hc : P.IsChain ShareTriangle) (D : Cell → Prop) :
    P.IsChain (fun t u => ShareTriangle t u ∧ ¬(D t ∧ D u)) ∨
      ∃ (A B : List Cell) (t u : Cell), P = A ++ t :: u :: B ∧ D t ∧ D u := by
  induction P with
  | nil => exact Or.inl List.isChain_nil
  | cons x xs ih =>
    cases xs with
    | nil => exact Or.inl (by simp)
    | cons y ys =>
      obtain ⟨hxy,hy⟩ := isChain_cons_cons.mp hc
      by_cases h : D x ∧ D y
      · exact Or.inr ⟨[],ys,x,y,rfl,h⟩
      rcases ih hy with h' | ⟨A,B,t,u,he,h'⟩
      · exact Or.inl (isChain_cons_cons.mpr ⟨⟨hxy,h⟩,h'⟩)
      exact Or.inr ⟨x :: A,B,t,u,congrArg (List.cons x) he,h'⟩

lemma detour_two {V : Cell} {P L A B : List Cell} {t u v w : Cell}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (he : P = A ++ t :: u :: B) (hv : v ∈ L) (hw : w ∈ L)
    (htv : ShareTriangle t v) (hvw : ShareTriangle v w) (hwu : ShareTriangle w u) :
    ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length + 2 ≤ L.length := by
  have hne : w ≠ v := by
    rintro rfl
    exact not_self (hm.1 _ (mem_append_right P hv)) hvw
  have hw' := (List.mem_erase_of_ne hne).mpr hw
  let R := (L.erase v).erase w
  have hp : (v :: w :: R).Perm L := (List.Perm.cons _ (perm_cons_erase hw').symm).trans
    (perm_cons_erase hv).symm
  subst P
  have hp' : ((A ++ t :: v :: w :: u :: B) ++ R).Perm ((A ++ t :: u :: B) ++ L) := by
    have hh : ([v,w] ++ (u :: B)).Perm ((u :: B) ++ [v,w]) := List.perm_append_comm
    have h := ((hh.append_right R).append_left [t]).append_left A
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    exact h.trans (List.Perm.append_left A (List.Perm.cons t (hp.append_left (u :: B))))
  obtain ⟨ha,_,hb⟩ := List.isChain_append_cons_cons.mp hc
  have hpath := path_splice A (w :: u :: B) t v ha
    (isChain_cons_cons.mpr ⟨hvw,isChain_cons_cons.mpr ⟨hwu,hb⟩⟩) htv
  refine ⟨_,_,mesh_perm hp'.symm hm,hp'.nodup_iff.mpr hd,by simp,hpath,
    List.erase_sublist.trans List.erase_sublist,?_⟩
  have hh := hp.length_eq
  simp only [List.length_cons] at hh
  omega

lemma erase_apex {V v : Cell} {P L : List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hv : v ∈ L) (h : ∃ K : List Cell, K.Perm P ∧ K.IsChain ShareTriangle ∧
       ∀ t ∈ K.head?, ShareTriangle v t) :
    ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length := by
  obtain ⟨K,hk,hc',he⟩ := h
  have hp : ((v :: K) ++ L.erase v).Perm (P ++ L) := by
    have hh : (v :: (K ++ L.erase v)).Perm (K ++ v :: L.erase v) := List.perm_middle.symm
    exact hh.trans (hk.append (perm_cons_erase hv).symm)
  refine ⟨_,_,mesh_perm hp.symm hm,hp.nodup_iff.mpr hd,List.cons_ne_nil _ _,
    List.isChain_cons.mpr ⟨he,hc'⟩,List.erase_sublist,?_⟩
  have hh := (perm_cons_erase hv).length_eq
  simp only [List.length_cons] at hh
  omega

lemma shrink_star {V J : Cell} {P L : List Cell} {q : Point}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle) (hq : q ∈ V)
    (A : Cell → Prop) (hn : J.Nonempty)
    {t v : Cell} (ht : t ∈ P) (hat : A t) (hjt : J ⊆ t) (hv : v ∈ L) (hjv : J ⊆ v)
    (hstep : ∀ s ∈ P ++ L, A s → ∀ w ∈ P ++ L, ShareTriangle s w → J ⊆ w → A w)
    (ho : ∀ t ∈ P, A t → q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ i, b i = i.val) ∧ (∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p) ∧
      ∀ i : t, b.coord i q < 0 → insert q (t.erase i.val) ∈ L)
    (hl : ∀ w ∈ L, A w → ∃ t ∈ P, J ⊆ t ∧ w ⊆ insert q t)
    (hgap : ∀ x ∈ P, A x → ∀ y ∈ P, A y → x ≠ y →
      ∃ v ∈ L, ∃ w ∈ L, ShareTriangle x v ∧ ShareTriangle v w ∧ ShareTriangle w y) :
    ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length ∧
      (R.length + 1 = L.length →
      (∀ w ∈ L, J ⊆ w → w ∉ R) ∧ ∀ y ∈ K, y ∉ P →
        ∃ u ∈ P, A u ∧ ∃ j ∈ J, y = insert q (u.erase j)) := by
  have hA := close_star hm A (mem_append_left L ht) hat hjt hn hstep
  rcases gap_or_chain hc (fun u => J ⊆ u) with hch | ⟨C,D,x,y,he,hx,hy⟩
  · have hne : P ≠ [] := by rintro rfl; exact not_mem_nil ht
    obtain ⟨K,hm',hd',he,hc',hf⟩ := swap_axis hm hd hne hq hch
      (fun s hs h => ho s hs (hA _ (mem_append_left L hs) h))
      (fun w hw h => hl w hw (hA _ (mem_append_right P hw) h))
    refine ⟨K,_,hm',hd',he,hc',List.filter_sublist,?_,?_⟩
    case refine_2 =>
      intro _
      constructor
      · exact fun _ _ h h' => (of_decide_eq_true (List.mem_filter.mp h').2) h
      intro y hy hny
      obtain ⟨u,hu,hju,hj⟩ := hf _ hy hny
      exact ⟨u,hu,hA _ (mem_append_left L hu) hju,hj⟩
    by_contra! h
    have heq := List.filter_sublist.eq_of_length_le h
    have hv' := List.mem_filter.mp (heq.symm ▸ hv :
      v ∈ L.filter (fun s => decide (¬ J ⊆ s)))
    exact (of_decide_eq_true hv'.2) hjv
  have hxp : x ∈ P := by rw [he]; simp
  have hyp : y ∈ P := by rw [he]; simp
  have hne : x ≠ y := by
    have hdp := hd.of_append_left
    rw [he] at hdp
    rintro rfl
    exact (List.nodup_append.mp hdp).2.1.notMem mem_cons_self
  obtain ⟨v',hv',w,hw,h1,h2,h3⟩ := hgap _ hxp (hA _ (mem_append_left L hxp) hx)
    _ hyp (hA _ (mem_append_left L hyp) hy) hne
  obtain ⟨K,R,hk,hkd,hkn,hkc,hr,hle⟩ := detour_two hm hd hc he hv' hw h1 h2 h3
  exact ⟨K,R,hk,hkd,hkn,hkc,hr,by omega,fun h => by omega⟩

lemma pair_is_closed {V J t v : Cell} {q i : Point} {M : List Cell}
    (hm : IsTetrahedralization V M) (ht : t ∈ M) (hv : v ∈ M) (hq : q ∉ t) (hi : i ∈ t)
    (he : v = insert q (t.erase i)) (A : Cell → Prop) (hat : A t) (hav : A v)
    (hex : ∀ a ∈ t, a ≠ i → a ∉ J → ∀ s, s = t ∨ s = v → ∀ w ∈ M,
      ShareTriangle s w → a ∉ w → A w) :
    ∀ s, s = t ∨ s = v → ∀ w ∈ M, ShareTriangle s w → J ⊆ w → A w := by
  have hiv : i ∉ v := by
    rw [he]
    exact fun h => (mem_insert.mp h).elim
      (fun e => hq (e ▸ hi)) (fun h' => Finset.notMem_erase _ _ h')
  have hqv : q ∈ v := by rw [he]; exact mem_insert_self _ _
  rintro s (rfl|rfl) w hw hs hj
  · obtain ⟨a,ha,haw⟩ := shared_omit (hm.1 _ ht) hs
    by_cases h : a = i
    · subst a
      have e := force_wall hm ht hw hv hs hi haw hiv (by
        intro p hp hpi
        rw [he]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hpi,hp⟩))
      exact e.symm ▸ hav
    exact hex _ ha h (fun h => haw (hj h)) _ (.inl rfl) _ hw hs haw
  obtain ⟨a,ha,haw⟩ := shared_omit (hm.1 _ hv) hs
  by_cases h : a = q
  · subst a
    have e := force_wall hm hv hw ht hs hqv haw hq (by
      intro p hp hpq
      rw [he] at hp
      exact (mem_erase.mp ((mem_insert.mp hp).resolve_left hpq)).2)
    exact e.symm ▸ hat
  rw [he] at ha
  obtain ⟨hai,hat'⟩ := mem_erase.mp ((mem_insert.mp ha).resolve_left h)
  exact hex _ hat' hai (fun h => haw (hj h)) _ (.inr rfl) _ hw hs haw

/-! ### One exposed replacement or a directed obstruction -/

lemma positive_labels {t : Cell} (q : Point) (b : AffineBasis t ℝ Point) :
    ∃ J : Cell, J.Nonempty ∧ ∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p := by
  let J := (Finset.univ.filter (fun i : t => 0 < b.coord i q)).image Subtype.val
  have hJ (p : Point) : p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p := by
    simp [J]
  have hn : ∃ i, 0 < b.coord i q := by
    by_contra! h
    have hle := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [b.sum_coord_apply_eq_one] at hle
    exact one_pos.not_ge hle
  obtain ⟨i,hi⟩ := hn
  exact ⟨J,⟨i.val,(hJ _).mpr ⟨i,hi,rfl⟩⟩,hJ⟩

/- This includes the usual 2-to-3 move. A zero coordinate is also
   allowed when the corresponding flat quadrilateral is exposed. -/
theorem single_swap {V t v : Cell} {P L : List Cell} {q : Point}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle) (hq : q ∈ V)
    (ht : t ∈ P) (hv : v ∈ L) (hqt : q ∉ t)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {i : t} (hi : b.coord i q < 0) (he : v = insert q (t.erase i.val))
    (hs : ∀ j : t, j ≠ i → b.coord j q ≤ 0 → b.coord j q = 0 ∧
      ∃ f : Point →ᵃ[ℝ] ℝ, f q = 0 ∧ 0 < f j.val ∧
        (∀ p ∈ t, p ≠ j.val → f p = 0) ∧ ∀ p ∈ V, 0 ≤ f p) :
    ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length ∧
      (R.length + 1 = L.length → ∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
          ∀ y ∈ K, y ∉ P → s ∈ y ∧ y ⊆ insert q t) := by
  obtain ⟨J,hn,hJ⟩ := positive_labels q b
  have hjt : J ⊆ t := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := (hJ p).mp hp
    exact j.property
  have hjv : J ⊆ v := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := (hJ p).mp hp
    rw [he]
    refine mem_insert_of_mem (mem_erase.mpr ⟨?_,j.property⟩)
    intro e
    have heq : j = i := Subtype.ext e
    exact hi.not_ge (heq ▸ hj.le)
  let A := fun x : Cell => x = t ∨ x = v
  have old (u : Cell) (hu : u ∈ P) (ha : A u) : u = t :=
    ha.resolve_right (by rintro rfl; exact hd.disjoint hu hv)
  have ht' := hm.1 _ (mem_append_left L ht)
  have hne {j : t} (hj : 0 < b.coord j q) : j ≠ i := by
    rintro rfl
    exact hi.not_ge hj.le
  have hni : i.val ∉ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) := by
    intro hm'
    obtain ⟨_,g,_,hgq,hgi,hg⟩ := mem_filter.mp hm'
    have hpos (j : t) (hj : j ≠ i) : 0 < g (b j) := by
      rw [hb]
      exact hg _ (ht'.1 j.property) (fun e => hqt (e ▸ j.property))
        (fun e => hj (Subtype.ext e))
    have h0 : 0 < ∑ j, b.coord j q * g (b j) := by
      refine Finset.sum_pos' ?_ ?_
      · intro j _
        by_cases h : j = i
        · rw [h,hb,hgi,mul_zero]
        exact mul_nonneg (by by_contra! h'; exact h'.ne (hs _ h h'.le).1) (hpos _ h).le
      obtain ⟨p,hp⟩ := hn
      obtain ⟨j,hj,_⟩ := (hJ p).mp hp
      exact ⟨j,Finset.mem_univ _,mul_pos hj (hpos _ (hne hj))⟩
    rw [affine_weight,hgq] at h0
    exact lt_irrefl _ h0
  suffices hh : ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length ∧
      (R.length + 1 = L.length →
      (∀ w ∈ L, J ⊆ w → w ∉ R) ∧ ∀ y ∈ K, y ∉ P →
        ∃ u ∈ P, A u ∧ ∃ j ∈ J, y = insert q (u.erase j)) by
    obtain ⟨K,R,hk,hkd,hkn,hkc,hr,hle,hgood⟩ := hh
    refine ⟨K,R,hk,hkd,hkn,hkc,hr,hle,fun hh' => ⟨t,ht',hqt,i.val,i.property,hni,?_⟩⟩
    intro y hy hny
    obtain ⟨u,hu,ha,j,hj,rfl⟩ := (hgood hh').2 y hy hny
    obtain rfl := old _ hu ha
    obtain ⟨k,hk,rfl⟩ := (hJ _).mp hj
    exact ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨fun e => hne hk (Subtype.ext e.symm),i.property⟩),
      Finset.insert_subset_insert _ (erase_subset _ _)⟩
  refine shrink_star hm hd hc hq A hn ht (.inl rfl) hjt hv hjv ?_ ?_ ?_ ?_
  · have htm := mem_append_left L ht
    have hvm := mem_append_right P hv
    have hex : ∀ a ∈ t, a ≠ i.val → a ∉ J → ∀ s, s = t ∨ s = v →
        ∀ w ∈ P ++ L, ShareTriangle s w → a ∉ w → A w := by
      intro a ha hai haj
      let j : t := ⟨a,ha⟩
      obtain ⟨_,f,hfq,hfa,hft,hfn⟩ := hs j (fun e => hai (congrArg Subtype.val e))
        (by by_contra! h; exact haj ((hJ _).mpr ⟨j,h,rfl⟩))
      have hav : a ∈ v := by rw [he]; exact mem_insert_of_mem (mem_erase.mpr ⟨hai,ha⟩)
      rintro s (rfl|rfl) w hw hsw haw
      · exact (wall_closed hm htm hw hsw ha haw f hfa hft hfn).elim
      refine (wall_closed hm hvm hw hsw hav haw f hfa ?_ hfn).elim
      intro p hp hpa
      rw [he] at hp
      rcases mem_insert.mp hp with rfl | h
      · exact hfq
      exact hft _ (mem_erase.mp h).2 hpa
    exact fun s _ => pair_is_closed hm htm hvm hqt i.property he A (.inl rfl) (.inr rfl) hex s
  · intro s hsp ha
    obtain rfl := old s hsp ha
    refine ⟨hqt,b,hb,hJ,?_⟩
    intro j hj
    by_cases h : j = i
    · rw [h,← he]
      exact hv
    exact (hj.ne (hs j h hj.le).1).elim
  · intro w hw ha
    obtain rfl := ha.resolve_left (by rintro rfl; exact hd.disjoint ht hw)
    refine ⟨t,ht,hjt,?_⟩
    rw [he]
    exact Finset.insert_subset_insert _ (erase_subset _ _)
  intro x hx ha y hy ha' hne
  exact (hne ((old _ hx ha).trans (old _ hy ha').symm)).elim

lemma two_positive {V t : Cell} {q : Point} (hV : IsVertexSet V) (hq : q ∈ V)
    (ht : IsTet V t) (hqt : q ∉ t) {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {i j : t} (hi : b.coord i q < 0) (hj : b.coord j q ≤ 0) (hij : j ≠ i) :
    ∀ k : t, k ≠ i → k ≠ j → 0 < b.coord k q := by
  intro k hki hkj
  by_contra! hk
  have h3 : ({i.val,j.val,k.val} : Cell).card = 3 := Finset.card_eq_three.mpr
    ⟨_,_,_,fun e => hij (Subtype.ext e.symm),fun e => hki (Subtype.ext e.symm),
      fun e => hkj (Subtype.ext e.symm),rfl⟩
  obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i.val,j.val,k.val} : Cell).card < t.card by rw [h3,ht.2.1]; decide)
  have he : ({p,i.val,j.val,k.val} : Cell) = t := eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff,hp,i.property,j.property,k.property])
    (by rw [Finset.card_insert_of_notMem hp',h3,ht.2.1])
  obtain ⟨f,hfp,hf⟩ := expose_site hV (ht.1 hp)
  have hpos := hf q (mem_erase.mpr ⟨by rintro rfl; exact hqt hp,hq⟩)
  apply hpos.not_ge (side_bound hb f ?_ ?_).1
  · intro x hx
    by_cases e : x = p
    · exact e ▸ hfp.ge
    exact (hf _ (mem_erase.mpr ⟨e,ht.1 hx⟩)).le
  intro l hl
  have hl' : l.val ∈ ({p,i.val,j.val,k.val} : Cell) := by rw [he]; exact l.property
  simp only [mem_insert,mem_singleton] at hl'
  rcases hl' with e|e|e|e
  · exact e.symm ▸ hfp
  · exact (hl.not_ge ((show l = i from Subtype.ext e) ▸ hi.le)).elim
  · exact (hl.not_ge ((show l = j from Subtype.ext e) ▸ hj)).elim
  exact (hl.not_ge ((show l = k from Subtype.ext e) ▸ hk)).elim

lemma shared_tip {V t v : Cell} {M : List Cell} {q : Point}
    (hm : IsTetrahedralization V M) (ht : t ∈ M) (hv : v ∈ M)
    (hs : ShareTriangle t v) (hqt : q ∉ t) (hqv : q ∈ v)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val) :
    ∃ i : t, b.coord i q < 0 ∧ v = insert q (t.erase i.val) := by
  have hne : t ≠ v := by rintro rfl; exact hqt hqv
  obtain ⟨y,hy,hyt,i,hi,hneg⟩ := outside_tip (hm.1 _ ht) (hm.1 _ hv) hne
    (hm.2.2 _ ht _ hv hne) hb
  have he : y = q := by
    by_contra hn
    exact hyt (shared_face (hm.1 _ hv) (share_symm hs) hqv hqt (mem_erase.mpr ⟨hn,hy⟩))
  subst y
  refine ⟨i,hneg,(eq_of_subset_of_card_le
    (Finset.insert_subset hqv (shared_face (hm.1 _ ht) hs i.property hi)) ?_).symm⟩
  rw [(hm.1 _ hv).2.1,(replace_tet_of_ne (hm.1 _ ht) hqt hb hneg.ne).2.1]

lemma arrow_face {V t v w : Cell} {M : List Cell} {q : Point}
    (hV : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization V M)
    (ht : t ∈ M) (hv : v ∈ M) (hqt : q ∉ t)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    {i j : t} (hi : b.coord i q < 0) (he : v = insert q (t.erase i.val))
    (hj : b.coord j q ≤ 0) (hij : j ≠ i)
    (hs : ShareTriangle v w) (hjw : j.val ∉ w) :
    ∀ p, p ∈ (v ∩ w).erase q ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p := by
  have hjv : j.val ∈ v := by
    rw [he]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hij (Subtype.ext e),j.property⟩)
  intro p
  constructor
  · intro hp
    obtain ⟨hpq,hp'⟩ := mem_erase.mp hp
    obtain ⟨hpv,hpw⟩ := mem_inter.mp hp'
    rw [he] at hpv
    obtain ⟨hpi,hpt⟩ := mem_erase.mp ((mem_insert.mp hpv).resolve_left hpq)
    let k : t := ⟨p,hpt⟩
    exact ⟨k,two_positive hV hq (hm.1 _ ht) hqt hb hi hj hij k
      (fun e => hpi (congrArg Subtype.val e))
      (fun e => hjw ((show p = j.val from congrArg Subtype.val e) ▸ hpw)),rfl⟩
  rintro ⟨k,hk,rfl⟩
  have hki : k.val ≠ i.val := by
    intro e
    exact hk.not_ge ((show k = i from Subtype.ext e) ▸ hi.le)
  have hkj : k.val ≠ j.val := by
    intro e
    exact hk.not_ge ((show k = j from Subtype.ext e) ▸ hj)
  have hkv : k.val ∈ v := by rw [he]; exact mem_insert_of_mem (mem_erase.mpr ⟨hki,k.property⟩)
  exact mem_erase.mpr ⟨fun e => hqt (e ▸ k.property), mem_inter.mpr
    ⟨hkv,shared_face (hm.1 _ hv) hs hjv hjw (mem_erase.mpr ⟨hkj,hkv⟩)⟩⟩

/- A failed improvement directs each inaccessible cross face to
   another tetrahedron at q. The arrow records the common edge
   whose two vertices have positive coordinates. -/

lemma blocked_gain {V t v : Cell} {P L : List Cell} {q : Point}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (ht : t ∈ P) (hv : v ∈ L) (hs : ShareTriangle t v) (hqt : q ∉ t) (hqv : q ∈ v)
    (hn : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length ∧
      (R.length + 1 = L.length → ∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
          ∀ y ∈ K, y ∉ P → s ∈ y ∧ y ⊆ insert q t)) :
    ∃ w ∈ P ++ L, q ∈ w ∧ ShareTriangle v w ∧
      q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ a, b a = a.val) ∧ (∀ p, p ∈ (v ∩ w).erase q ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) ∧
      ∃ i : t, b.coord i q < 0 ∧ v = insert q (t.erase i.val) := by
  have htm := mem_append_left L ht
  have hvm := mem_append_right P hv
  have hq := (hm.1 _ hvm).1 hqv
  obtain ⟨b,hb⟩ := cell_basis (hm.1 _ htm)
  obtain ⟨i,hi,he⟩ := shared_tip hm htm hvm hs hqt hqv hb
  by_contra hno
  apply hn
  refine single_swap hm hd hc hq ht hv hqt hb hi he ?_
  intro j hji hj
  have hjv : j.val ∈ v := by
    rw [he]
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun e => hji (Subtype.ext e),j.property⟩)
  have hqj : q ≠ j.val := fun e => hqt (e.symm ▸ j.property)
  rcases wall_of_mesh hm _ hvm _ hjv with ⟨f,hfj,hfz,hfn⟩|⟨w,hw,hjw,hf⟩
  · have hfq := hfz q hqv hqj
    have hzero (p : Point) (hp : p ∈ t) (hpi : p ≠ i.val) (hpj : p ≠ j.val) : f p = 0 :=
      hfz p (by rw [he]; exact mem_insert_of_mem (mem_erase.mpr ⟨hpi,hp⟩)) hpj
    have hfi := hfn i.val ((hm.1 _ htm).1 i.property)
    have hsum := side_formula hb f (Ne.symm hji) hzero q
    have hleft : f i.val * b.coord i q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfi hi.le
    have hj0 : b.coord j q = 0 := by
      refine le_antisymm hj ?_
      by_contra! hj'
      linarith [mul_neg_of_pos_of_neg hfj hj']
    have hfi' : f i.val = 0 := by
      rw [hfq,hj0,mul_zero,add_zero] at hsum
      exact (mul_eq_zero.mp hsum.symm).resolve_right hi.ne
    refine ⟨hj0,f,hfq,hfj,?_,hfn⟩
    intro p hp hpj
    by_cases h : p = i.val
    · rwa [h]
    exact hzero p hp h hpj
  have hsh := triangle_of_switch (hm.1 _ hvm) hjv hjw hf
  exact (hno ⟨w,hw,hf q hqv hqj,hsh,hqt,b,hb,
    arrow_face hV hq hm htm hvm hqt hb hi he hj hji hsh hjw,i,hi,he⟩).elim

theorem blocked_face {V t v : Cell} {P L : List Cell} {q : Point}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (ht : t ∈ P) (hv : v ∈ L) (hs : ShareTriangle t v) (hqt : q ∉ t) (hqv : q ∈ v)
    (hn : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length) :
    ∃ w ∈ P ++ L, q ∈ w ∧ ShareTriangle v w ∧
      q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ a, b a = a.val) ∧ (∀ p, p ∈ (v ∩ w).erase q ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) ∧
      ∃ i : t, b.coord i q < 0 ∧ v = insert q (t.erase i.val) := by
  refine blocked_gain hV hm hd hc ht hv hs hqt hqv ?_
  rintro ⟨K,R,hk,hkd,hkn,hkc,hr,hle,_⟩
  exact hn ⟨K,R,hk,hkd,hkn,hkc,hr,hle⟩

/-! ### Mutual obstructions and their simultaneous resolution -/

/- The adjacency graph of any collection of outer cones is a forest.
   In particular, when each cell selects a neighbor some selection
   is mutual. A new cell in a nonbacktracking walk has one fresh
   outer vertex, so its only earlier neighbor is its predecessor. -/
theorem outer_arrows {V : Cell} {q : Point} {M L : List Cell}
    (hV : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization V M)
    (hsub : ∀ v ∈ L, v ∈ M) (hn : L ≠ [])
    (hp : ∀ t ∈ L, q ∈ t ∧ t.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)))
    (A : Cell → Cell → Prop) (ha : ∀ t ∈ L, ∃ u ∈ L, A t u)
    (hs : ∀ t ∈ L, ∀ u ∈ L, A t u → ShareTriangle t u) :
    ∃ t ∈ L, ∃ u ∈ L, A t u ∧ A u t := by
  by_contra hno
  have aux (n : ℕ) : ∃ F : Finset Cell, F ⊆ L.toFinset ∧ F.card = n + 1 ∧
      ∃ W ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)), W.card ≤ F.card + 2 ∧
        (∀ t ∈ F, t.erase q ⊆ W) ∧ ∃ t ∈ F, ∀ u ∈ F, ¬ A t u := by
    induction n with
    | zero =>
      obtain ⟨t,ht⟩ := exists_mem_of_ne_nil L hn
      have he : (t.erase q).card = 3 := by
        rw [card_erase_of_mem (hp _ ht).1,(hm.1 _ (hsub _ ht)).2.1]
      refine ⟨{t},by simp [ht],by simp,t.erase q,(hp _ ht).2,by simp [he],?_,t,by simp,?_⟩
      · intro u hu
        rw [mem_singleton.mp hu]
      intro u hu h
      obtain rfl := mem_singleton.mp hu
      exact hno ⟨_,ht,_,ht,h,h⟩
    | succ n ih =>
      obtain ⟨F,hF,hcard,W,hW,hbound,hcover,t,ht,ht'⟩ := ih
      have hFL (s : Cell) (hs : s ∈ F) : s ∈ L := mem_toFinset.mp (hF hs)
      obtain ⟨u,hu,htu⟩ := ha t (hFL _ ht)
      have huF : u ∉ F := fun h => ht' u h htu
      have hsu := share_symm (hs t (hFL _ ht) u hu htu)
      have hum := hsub _ hu
      have htm := hsub _ (hFL _ ht)
      obtain ⟨p,hpu,hpt⟩ := shared_omit (hm.1 _ hum) hsu
      have hpq : p ≠ q := by rintro rfl; exact hpt (hp _ (hFL _ ht)).1
      have hnew : u.erase q ⊆ insert p W := by
        intro y hy
        obtain ⟨hyq,hyu⟩ := mem_erase.mp hy
        by_cases e : y = p
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (hcover _ ht (mem_erase.mpr ⟨hyq,
          shared_face (hm.1 _ hum) hsu hpu hpt (mem_erase.mpr ⟨e,hyu⟩)⟩))
      have h' : ∀ s ∈ insert u F, s ∈ L := by
        intro s h
        rcases mem_insert.mp h with rfl|h
        · exact hu
        exact hFL _ h
      have he := Finset.card_insert_of_notMem huF
      have hpW : p ∉ W := by
        intro hin
        rw [Finset.insert_eq_of_mem hin] at hnew
        have hle := outer_subset hV hq hm hW (T := insert u F)
          (fun _ h => hsub _ (h' _ h)) (Finset.insert_nonempty _ _)
          (fun _ h => (hp _ (h' _ h)).1) (by
            intro s h
            rcases mem_insert.mp h with rfl|h
            · exact hnew
            exact hcover _ h)
        omega
      refine ⟨insert u F,Finset.insert_subset (mem_toFinset.mpr hu) hF,by omega,insert p W,
        Finset.insert_subset ((hp _ hu).2 (mem_erase.mpr ⟨hpq,hpu⟩)) hW,
        by rw [Finset.card_insert_of_notMem hpW]; omega,?_,u,mem_insert_self _ _,?_⟩
      · intro s h
        rcases mem_insert.mp h with rfl|h
        · exact hnew
        exact (hcover _ h).trans (Finset.subset_insert _ _)
      intro s h hus
      rcases mem_insert.mp h with rfl|h
      · exact hno ⟨_,hu,_,hu,hus,hus⟩
      have hps : p ∉ s := fun e => hpW (hcover _ h (mem_erase.mpr ⟨hpq,e⟩))
      have hus' := hs _ hu _ (hFL _ h) hus
      have heq := unique_port hm hum htm (hsub _ (hFL _ h))
        (by rintro rfl; exact hpt hpu) (by rintro rfl; exact hps hpu)
        hpu (shared_face (hm.1 _ hum) hsu hpu hpt) (shared_face (hm.1 _ hum) hus' hpu hps)
      subst s
      exact hno ⟨t,hFL _ ht,u,hu,htu,hus⟩
  obtain ⟨F,hF,hcard,_⟩ := aux L.toFinset.card
  exact Nat.not_succ_le_self _ (hcard ▸ card_le_card hF)

lemma mutual_half {V J t u v w : Cell} {q : Point} {P L : List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (ht : t ∈ P) (hu : u ∈ P)
    (hv : v ∈ L) (hw : w ∈ L) (hs : ShareTriangle v w) (hj : J = (v ∩ w).erase q)
    (h1 : q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ a, b a = a.val) ∧ (∀ p, p ∈ J ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) ∧
      ∃ i : t, b.coord i q < 0 ∧ v = insert q (t.erase i.val))
    (h2 : q ∉ u ∧ ∃ d : AffineBasis u ℝ Point,
      (∀ a, d a = a.val) ∧ (∀ p, p ∈ J ↔ ∃ k : u, 0 < d.coord k q ∧ k.val = p) ∧
      ∃ l : u, d.coord l q < 0 ∧ w = insert q (u.erase l.val))
    (A : Cell → Prop) (hat : A t) (hau : A u) (hav : A v) (haw : A w) :
    J.Nonempty ∧ J ⊆ t ∧ J ⊆ v ∧ v ⊆ insert q t ∧ ShareTriangle t v ∧
    (q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ i, b i = i.val) ∧ (∀ p, p ∈ J ↔ ∃ i : t, 0 < b.coord i q ∧ i.val = p) ∧
      ∀ i : t, b.coord i q < 0 → insert q (t.erase i.val) ∈ L) ∧
    ∀ s, s = t ∨ s = v → ∀ x ∈ P ++ L, ShareTriangle s x → J ⊆ x → A x := by
  have htm := mem_append_left L ht
  have hum := mem_append_left L hu
  have hvm := mem_append_right P hv
  have hwm := mem_append_right P hw
  obtain ⟨hqt,b,hb,hJ,i,hi,he⟩ := h1
  obtain ⟨hqu,d,hd,hJ',l,_,he'⟩ := h2
  have hjt : J ⊆ t := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := (hJ _).mp hp
    exact k.property
  have hju : J ⊆ u := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := (hJ' _).mp hp
    exact k.property
  have hjv : J ⊆ v := by rw [hj]; exact (erase_subset _ _).trans Finset.inter_subset_left
  have htv : ShareTriangle t v := by
    apply share_symm
    apply triangle_of_switch (hm.1 _ hvm) (show q ∈ v by rw [he]; exact mem_insert_self _ _) hqt
    intro p hp hpq
    rw [he] at hp
    exact (mem_erase.mp ((mem_insert.mp hp).resolve_left hpq)).2
  have hwu : ShareTriangle w u := by
    apply triangle_of_switch (hm.1 _ hwm) (show q ∈ w by rw [he']; exact mem_insert_self _ _) hqu
    intro p hp hpq
    rw [he'] at hp
    exact (mem_erase.mp ((mem_insert.mp hp).resolve_left hpq)).2
  have hneg (k : t) (hk : b.coord k q < 0) : k.val ∈ u := by
    by_cases h : t = u
    · exact h ▸ k.property
    obtain ⟨f,hfq,hft,hfu⟩ := axis_sep hm htm hum h hb hd hJ hJ'
    refine (hft _ k.property).2 ((side_bound hb f (fun _ hh => (hft _ hh).1) ?_).2 hfq _ hk)
    intro r hr
    exact le_antisymm (hfu _ (hju ((hJ _).mpr ⟨r,hr,rfl⟩))).1 (hft _ r.property).1
  have pair (a : Point) (ha : a ∈ t) (hai : a ≠ i.val) (han : a ∉ J) :
      a ∈ v ∧ a ∉ w ∧ t.erase a ⊆ u ∧
        (a ∈ u → t = u ∧ w = insert q (t.erase a)) := by
    have hav' : a ∈ v := by
      rw [he]
      exact mem_insert_of_mem (mem_erase.mpr ⟨hai,ha⟩)
    have haw' : a ∉ w := by
      intro h
      apply han
      rw [hj]
      exact mem_erase.mpr ⟨fun e => hqt (e ▸ ha),mem_inter.mpr ⟨hav',h⟩⟩
    have hsub : t.erase a ⊆ u := by
      intro p hp
      obtain ⟨hpa,hpt⟩ := mem_erase.mp hp
      by_cases hpi : p = i.val
      · rw [hpi]; exact hneg _ hi
      have hpv : p ∈ v := by
        rw [he]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hpi,hpt⟩)
      have hpw := shared_face (hm.1 _ hvm) hs hav' haw' (mem_erase.mpr ⟨hpa,hpv⟩)
      apply hju
      rw [hj]
      exact mem_erase.mpr ⟨fun e => hqt (e ▸ hpt),mem_inter.mpr ⟨hpv,hpw⟩⟩
    refine ⟨hav',haw',hsub,?_⟩
    intro hau'
    have htu : t = u := by
      have hsub' : insert a (t.erase a) ⊆ u := Finset.insert_subset hau' hsub
      rw [Finset.insert_erase ha] at hsub'
      exact eq_of_subset_of_card_le hsub' (by rw [(hm.1 _ htm).2.1,(hm.1 _ hum).2.1])
    have hal : a = l.val := by
      by_contra hn
      apply haw'
      rw [he']
      exact mem_insert_of_mem (mem_erase.mpr ⟨hn,hau'⟩)
    exact ⟨htu,by rw [hal,htu,he']⟩
  obtain ⟨I,⟨p,hp⟩,hI⟩ := positive_labels q b
  refine ⟨⟨p,(hJ _).mpr ((hI _).mp hp)⟩,hjt,hjv,?_,htv,⟨hqt,b,hb,hJ,?_⟩,?_⟩
  · rw [he]
    exact Finset.insert_subset_insert _ (erase_subset _ _)
  · intro k hk
    by_cases h : k = i
    · rw [h,← he]
      exact hv
    have hnk : k.val ∉ J := by
      intro h'
      obtain ⟨a,ha,ha'⟩ := (hJ _).mp h'
      exact hk.not_ge ((show a = k from Subtype.ext ha') ▸ ha.le)
    have e := ((pair _ k.property (fun e => h (Subtype.ext e)) hnk).2.2.2 (hneg k hk)).2
    rwa [← e]
  apply pair_is_closed hm htm hvm hqt i.property he A hat hav
  intro a ha hai han
  obtain ⟨hav',haw',hsub,hend⟩ := pair a ha hai han
  rintro s (rfl|rfl) x hx hs' hax
  · by_cases h : a ∈ u
    · have e := (hend h).1
      have hf := shared_face (hm.1 _ hum) (share_symm hwu) h haw'
      rw [← e] at hf
      have ex := force_wall hm htm hx hwm hs' ha hax haw'
        (fun _ hp hpa => hf (mem_erase.mpr ⟨hpa,hp⟩))
      exact ex.symm ▸ haw
    have ex := force_wall hm htm hx hum hs' ha hax h
      (fun _ hp hpa => hsub (mem_erase.mpr ⟨hpa,hp⟩))
    exact ex.symm ▸ hau
  have ex := force_wall hm hvm hx hwm hs' hav' hax haw'
    (fun _ hp hpa => shared_face (hm.1 _ hvm) hs hav' haw' (mem_erase.mpr ⟨hpa,hp⟩))
  exact ex.symm ▸ haw

lemma mutual_gain {V J t u v w : Cell} {q : Point} {P L : List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (ht : t ∈ P) (hu : u ∈ P)
    (hv : v ∈ L) (hw : w ∈ L) (hs : ShareTriangle v w) (hj : J = (v ∩ w).erase q)
    (h1 : q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ a, b a = a.val) ∧ (∀ p, p ∈ J ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) ∧
      ∃ i : t, b.coord i q < 0 ∧ v = insert q (t.erase i.val))
    (h2 : q ∉ u ∧ ∃ d : AffineBasis u ℝ Point,
      (∀ a, d a = a.val) ∧ (∀ p, p ∈ J ↔ ∃ k : u, 0 < d.coord k q ∧ k.val = p) ∧
      ∃ l : u, d.coord l q < 0 ∧ w = insert q (u.erase l.val))
    (hd : (P ++ L).Nodup) (hc : P.IsChain ShareTriangle) (hq : q ∈ V) :
    ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length + 2 ≤ L.length := by
  let A := fun x : Cell => (x = t ∨ x = v) ∨ (x = u ∨ x = w)
  have hat : A t := .inl (.inl rfl)
  have hau : A u := .inr (.inl rfl)
  have hav : A v := .inl (.inr rfl)
  have haw : A w := .inr (.inr rfl)
  obtain ⟨hn,hjt,hjv,hsub,htv,hot,hs1⟩ := mutual_half hm ht hu hv hw hs hj h1 h2 A hat hau hav haw
  obtain ⟨_,hju,_,hsub',huw,hou,hs2⟩ := mutual_half hm hu ht hw hv (share_symm hs)
    (show J = (w ∩ v).erase q by rw [Finset.inter_comm,← hj]) h2 h1 A hau hat haw hav
  have hosts (x : Cell) (hx : x ∈ P) (hax : A x) : x = t ∨ x = u := by
    rcases hax with h|h
    · exact Or.inl (h.resolve_right (by rintro rfl; exact hd.disjoint hx hv))
    exact Or.inr (h.resolve_right (by rintro rfl; exact hd.disjoint hx hw))
  suffices hh : ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length ∧
      (R.length + 1 = L.length →
      (∀ w ∈ L, J ⊆ w → w ∉ R) ∧ ∀ y ∈ K, y ∉ P →
        ∃ u ∈ P, A u ∧ ∃ j ∈ J, y = insert q (u.erase j)) by
    obtain ⟨K,R,hk,hkd,hkn,hkc,hr,hle,hgood⟩ := hh
    refine ⟨K,R,hk,hkd,hkn,hkc,hr,?_⟩
    by_contra! h
    have hdrops := (hgood (by omega)).1
    have hjw : J ⊆ w := by
      rw [hj]
      exact (erase_subset _ _).trans Finset.inter_subset_right
    have hne : w ≠ v := by
      rintro rfl
      exact not_self (hm.1 _ (mem_append_right P hv)) hs
    have hsub := hr.erase v
    rw [List.erase_of_not_mem (hdrops v hv hjv)] at hsub
    have heq := hsub.eq_of_length_le (by rw [List.length_erase_of_mem hv]; omega)
    exact hdrops w hw hjw (heq.symm ▸ (List.mem_erase_of_ne hne).mpr hw)
  refine shrink_star hm hd hc hq A hn ht hat hjt hv hjv ?_ ?_ ?_ ?_
  · rintro s _ (h|h)
    · exact hs1 _ h
    exact hs2 _ h
  · intro x hx ha
    rcases hosts _ hx ha with rfl|rfl
    · exact hot
    exact hou
  · rintro x hx (h|h)
    · have e := h.resolve_left (by rintro rfl; exact hd.disjoint ht hx)
      rw [e]
      exact ⟨t,ht,hjt,hsub⟩
    have e := h.resolve_left (by rintro rfl; exact hd.disjoint hu hx)
    rw [e]
    exact ⟨u,hu,hju,hsub'⟩
  intro x hx hax y hy hay hne
  rcases hosts _ hx hax with h|h <;> rcases hosts _ hy hay with k|k
  · exact (hne (h.trans k.symm)).elim
  · rw [h,k]
    exact ⟨v,hv,w,hw,htv,hs,share_symm huw⟩
  · rw [h,k]
    exact ⟨w,hw,v,hv,huw,share_symm hs,share_symm htv⟩
  exact (hne (h.trans k.symm)).elim

lemma mutual_swap {V J t u v w : Cell} {q : Point} {P L : List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (ht : t ∈ P) (hu : u ∈ P)
    (hv : v ∈ L) (hw : w ∈ L) (hs : ShareTriangle v w) (hj : J = (v ∩ w).erase q)
    (h1 : q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ a, b a = a.val) ∧ (∀ p, p ∈ J ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) ∧
      ∃ i : t, b.coord i q < 0 ∧ v = insert q (t.erase i.val))
    (h2 : q ∉ u ∧ ∃ d : AffineBasis u ℝ Point,
      (∀ a, d a = a.val) ∧ (∀ p, p ∈ J ↔ ∃ k : u, 0 < d.coord k q ∧ k.val = p) ∧
      ∃ l : u, d.coord l q < 0 ∧ w = insert q (u.erase l.val))
    (hd : (P ++ L).Nodup) (hc : P.IsChain ShareTriangle) (hq : q ∈ V) :
    ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length := by
  obtain ⟨K,R,hk,hkd,hkn,hkc,hr,hle⟩ := mutual_gain hm ht hu hv hw hs hj h1 h2 hd hc hq
  exact ⟨K,R,hk,hkd,hkn,hkc,hr,by omega⟩

/- The first insertion improvement works for any number of outer
   cells. If no exposed flip is available, select an obstructing
   neighbor at each cone and simultaneously flip a mutual pair. -/
theorem improve_outer {V : Cell} {q : Point} {P L : List Cell}
    (hV : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hn : L ≠ []) (hout : ∀ t ∈ P, q ∉ t)
    (ho : ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧ ∃ t ∈ P, ShareTriangle v t) :
    ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length ∧
      (R.length + 1 = L.length → ∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
          ∀ y ∈ K, y ∉ P → s ∈ y ∧ y ⊆ insert q t) := by
  by_contra hno
  let A := fun v w : Cell => ShareTriangle v w ∧ ∃ t ∈ P, q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ a, b a = a.val) ∧ (∀ p, p ∈ (v ∩ w).erase q ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) ∧
      ∃ i : t, b.coord i q < 0 ∧ v = insert q (t.erase i.val)
  have ha (v : Cell) (hv : v ∈ L) : ∃ w ∈ L, A v w := by
    obtain ⟨hqv,_,t,ht,h⟩ := ho _ hv
    obtain ⟨w,hw,hqw,hvw,hw'⟩ := blocked_gain hV hm hd hc ht hv (share_symm h)
      (hout _ ht) hqv hno
    exact ⟨w,(mem_append.mp hw).resolve_left (fun h => hout _ h hqw),hvw,t,ht,hw'⟩
  obtain ⟨v,hv,w,hw,⟨hs,t,ht,h1⟩,_,u,hu,h2⟩ := outer_arrows hV hq hm
    (fun _ h => mem_append_right P h) hn
    (fun _ h => ⟨(ho _ h).1,(ho _ h).2.1⟩) A ha (fun _ _ _ _ h => h.1)
  rw [Finset.inter_comm w v] at h2
  obtain ⟨K,R,hk,hkd,hkn,hkc,hr,hle⟩ := mutual_gain hm ht hu hv hw hs rfl h1 h2 hd hc hq
  exact hno ⟨K,R,hk,hkd,hkn,hkc,hr,by omega,fun h => by omega⟩

/-! ### Insertion with at most degree minus three unvisited cells -/

lemma residual_base {V v : Cell} {q : Point} {P L : List Cell}
    (hW : IsVertexSet (V.erase q)) (hm : IsTetrahedralization V (P ++ L))
    (hv : v ∈ L) (hqv : q ∈ v) (ho : ∀ u ∈ L, q ∈ u)
    (hs : (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p)) :
    ∃ t ∈ P, q ∉ t ∧ ShareTriangle t v := by
  have hvm := mem_append_right P hv
  rcases wall_of_mesh hm _ hvm _ hqv with ⟨g,hg,hgz,hgn⟩|⟨t,ht,hqt,hsub⟩
  · obtain ⟨f,hf,hfz,hfn⟩ := hs
    obtain ⟨b,hb⟩ := cell_basis (hm.1 _ hvm)
    let i : v := ⟨q,hqv⟩
    have hq : b i = q := hb i
    have he (j : v) (h : i ≠ j) : b j ∈ v.erase q := by
      rw [hb]
      exact mem_erase.mpr ⟨fun e => h (Subtype.ext e.symm),j.property⟩
    have h0 (p : Point) (hp : p ∈ V.erase q) : g p = 0 := by
      have hge := hgn _ (mem_erase.mp hp).2
      have hle := hfn _ hp
      rw [scalar_coord b f i (fun j h => hfz _ (he _ h)) p, hq] at hle
      refine le_antisymm ?_ hge
      rw [scalar_coord b g i (fun j h => hgz _ (mem_erase.mp (he j h)).2
        (mem_erase.mp (he j h)).1) p,hq]
      refine mul_nonpos_of_nonneg_of_nonpos hg.le ?_
      by_contra! h
      exact (mul_neg_of_neg_of_pos hf h).not_ge hle
    obtain ⟨s,hst⟩ := some_tet hW
    obtain ⟨d,hd⟩ := cell_basis hst
    have hg0 : g = 0 := by
      apply AffineMap.ext_on d.tot
      rintro _ ⟨j,rfl⟩
      change g (d j) = 0
      rw [hd]
      exact h0 _ (hst.1 j.property)
    exact (hg.ne' (by rw [hg0]; rfl)).elim
  exact ⟨t,(mem_append.mp ht).resolve_right (fun h => hqt (ho t h)),hqt,
    share_symm (triangle_of_switch (hm.1 _ hvm) hqv hqt hsub)⟩

theorem insert_bound {V : Cell} {q : Point} (hV : IsVertexSet V) (hq : q ∈ V)
    (hW : ∃ M : List Cell, IsTetrahedralization (V.erase q) M ∧ M ≠ [] ∧ M.Nodup ∧ M.IsChain ShareTriangle) :
    ∃ P L : List Cell, IsTetrahedralization V (P ++ L) ∧ (P ++ L).Nodup ∧
      P ≠ [] ∧ P.IsChain ShareTriangle ∧ L.length + 3 ≤ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)).card ∧
      ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p) := by
  obtain ⟨M,hM,hne,hd,hc⟩ := hW
  obtain ⟨L,hm,hd',hn,hle,ho⟩ := place_few hV hq hM hne hd
  have hout (t : Cell) (ht : t ∈ M) : q ∉ t :=
    fun h => Finset.notMem_erase _ _ ((hM.1 _ ht).1 h)
  obtain ⟨P,R,hp,hpd,hpn,hpc,hR,hlt,_⟩ := improve_outer hV hq hm hd' hc hn hout (by
    intro v hv
    obtain ⟨hqv,hs,t,ht,hsh,_⟩ := ho _ hv
    exact ⟨hqv,hs,t,ht,hsh⟩)
  refine ⟨P,R,hp,hpd,hpn,hpc,by omega,?_⟩
  intro v hv
  obtain ⟨hqv,hs,_,_,_,hvisible⟩ := ho v (hR.subset hv)
  exact ⟨hqv,hs,hvisible⟩

/-! ### The original cones bound the number of contacts after a change of mesh -/

lemma same_omission {V v t u : Cell} (hv : IsTet V v)
    (hs : ShareTriangle v t)
    {a : Point} (ha : a ∈ v) (hat : a ∉ t) (hau : a ∉ u) :
    ∀ b ∈ v, b ∉ t → b ∉ u := by
  intro b hb hbt
  by_cases h : b = a
  · rwa [h]
  exact (hbt (shared_face hv hs ha hat (mem_erase.mpr ⟨h,hb⟩))).elim

/- Shrinking the deficit may change the mesh, but a wall that gains
   a neighbor in the path must already have had an old neighbor.
   For a wall through q that old neighbor belonged to the lost set. -/
lemma transfer_side {V v x : Cell} {q : Point} {P L B U : List Cell}
    (hm₀ : IsTetrahedralization V (B ++ U)) (hout : ∀ u ∈ B, q ∉ u)
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hL : L.Sublist U) (hp : ∀ v ∈ U, q ∈ v)
    (hv : v ∈ L) (hx : x ∈ P) (hqx : q ∈ x) (hs : ShareTriangle v x) :
    ∃ u ∈ U, u ∉ L ∧ ShareTriangle v u ∧ ∃ a ∈ v, a ∉ u ∧ a ∉ x := by
  have hv₀ := mem_append_right B (hL.subset hv)
  have hvm := mem_append_right P hv
  have hxm := mem_append_left L hx
  obtain ⟨a,ha,hax⟩ := shared_omit (hm.1 _ hvm) hs
  have hqa : q ≠ a := by rintro rfl; exact hax hqx
  rcases wall_of_mesh hm₀ _ hv₀ _ ha with ⟨f,hfa,hft,hfn⟩|⟨u,hu,hau,hsub⟩
  · exact (wall_closed hm hvm hxm hs ha hax f hfa hft hfn).elim
  have hqu := hsub q (hp _ (hL.subset hv)) hqa
  have huU := (mem_append.mp hu).resolve_left (fun h => hout u h hqu)
  have hun : u ∉ L := by
    intro huL
    have he := force_wall hm hvm hxm (mem_append_right P huL) hs ha hax hau hsub
    exact hd.disjoint hx (he.symm ▸ huL)
  exact ⟨u,huU,hun,triangle_of_switch (hm.1 _ hvm) ha hau hsub,a,ha,hau,hax⟩

lemma side_count {V v : Cell} {q : Point} {P L B U : List Cell}
    (hm₀ : IsTetrahedralization V (B ++ U)) (hout : ∀ u ∈ B, q ∉ u)
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hL : L.Sublist U) (hp : ∀ v ∈ U, q ∈ v)
    (hv : v ∈ L) :
    (P.toFinset.filter fun x => q ∈ x ∧ ShareTriangle v x).card + L.length ≤ U.length := by
  let S := (P.toFinset.filter fun x => q ∈ x ∧ ShareTriangle v x)
  have hS (x : Cell) (hx : x ∈ S) : x ∈ P ∧ q ∈ x ∧ ShareTriangle v x := by
    obtain ⟨hx',h⟩ := mem_filter.mp hx
    exact ⟨mem_toFinset.mp hx',h⟩
  have h (x : Cell) (hx : x ∈ S) : ∃ u ∈ U, u ∉ L ∧ ShareTriangle v u ∧ ∃ a ∈ v, a ∉ u ∧ a ∉ x :=
    transfer_side hm₀ hout hm hd hL hp hv (hS x hx).1 (hS x hx).2.1 (hS x hx).2.2
  choose! f hf using h
  have hs : L.toFinset ⊆ U.toFinset := fun _ ht =>
    mem_toFinset.mpr (hL.subset (mem_toFinset.mp ht))
  have him : S.card ≤ (U.toFinset \ L.toFinset).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨mem_toFinset.mpr (hf x hx).1,
        fun e => (hf x hx).2.1 (mem_toFinset.mp e)⟩
    intro x hx y hy hxy
    obtain ⟨_,_,hsx,a,ha,hax,hax'⟩ := hf x hx
    obtain ⟨_,_,hsy,b,hb,hby,hby'⟩ := hf y hy
    rw [hxy] at hax
    have hv' := mem_append_right P hv
    have hay := same_omission (hm.1 _ hv') hsy hb hby hby' a ha hax
    exact force_wall hm hv' (mem_append_left L (hS _ hx).1)
      (mem_append_left L (hS _ hy).1) (hS _ hx).2.2 ha hax' hay
      (fun _ h hp => shared_face (hm.1 _ hv') (hS _ hy).2.2 ha hay (mem_erase.mpr ⟨hp,h⟩))
  have hle := card_le_card hs
  have he := List.toFinset_card_of_nodup (List.nodup_append.mp hd).2.1
  rw [Finset.card_sdiff_of_subset hs] at him
  have hUc := List.toFinset_card_le (l := U)
  change S.card + L.length ≤ U.length
  omega

theorem no_outer_triangle {V t u v : Cell} {q : Point} {M U : List Cell}
    (hV : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization V M)
    (hsub : ∀ x ∈ U, x ∈ M)
    (hp : ∀ x ∈ U, q ∈ x ∧ x.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)))
    (ht : t ∈ U) (hu : u ∈ U) (hv : v ∈ U)
    (htu : ShareTriangle t u) (htv : ShareTriangle t v) (huv : ShareTriangle u v) :
    False := by
  let A := fun x y : Cell => x = t ∧ y = u ∨ x = u ∧ y = v ∨ x = v ∧ y = t
  have h (x : Cell) (hx : x ∈ [t,u,v]) : x ∈ U := by
    simp only [mem_cons,not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have ha (x : Cell) (hx : x ∈ [t,u,v]) : ∃ y ∈ [t,u,v], A x y := by
    simp only [mem_cons,not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨u,by simp,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨v,by simp,.inr (.inl ⟨rfl,rfl⟩)⟩
    exact ⟨_,by simp,.inr (.inr ⟨rfl,rfl⟩)⟩
  have hne : t ≠ u := by rintro rfl; exact not_self (hm.1 _ (hsub _ ht)) htu
  have hne' : t ≠ v := by rintro rfl; exact not_self (hm.1 _ (hsub _ ht)) htv
  have hne'' : u ≠ v := by rintro rfl; exact not_self (hm.1 _ (hsub _ hu)) huv
  obtain ⟨x,_,y,_,h1,h2⟩ := outer_arrows hV hq hm
    (fun _ h' => hsub _ (h _ h')) (by simp) (fun _ h' => hp _ (h _ h')) A ha (by
      rintro x _ y _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact htu
      · exact huv
      exact share_symm htv)
  unfold A at h1 h2
  grind

lemma adjacent_sides {V v w : Cell} {q : Point} {P L B U : List Cell}
    (hV : IsVertexSet V) (hq : q ∈ V) (hm₀ : IsTetrahedralization V (B ++ U)) (hout : ∀ u ∈ B, q ∉ u)
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hL : L.Sublist U) (hp : ∀ v ∈ U, q ∈ v)
    (he : ∀ x ∈ U, x.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)))
    (hc : U.length ≤ 3) (hv : v ∈ L) (hw : w ∈ L) (hs : ShareTriangle v w) :
    (∀ x ∈ P, q ∈ x → ¬ ShareTriangle v x) ∨
      (∀ y ∈ P, q ∈ y → ¬ ShareTriangle w y) := by
  by_contra! h
  obtain ⟨⟨x,hx,hqx,hvx⟩,y,hy,hqy,hwy⟩ := h
  obtain ⟨a,ha,ha',hva,_⟩ := transfer_side hm₀ hout hm hd hL hp hv hx hqx hvx
  obtain ⟨b,hb,hb',hwb,_⟩ := transfer_side hm₀ hout hm hd hL hp hw hy hqy hwy
  have hvU := hL.subset hv
  have hwU := hL.subset hw
  have hvw : v ≠ w := by
    rintro rfl
    exact not_self (hm.1 _ (mem_append_right P hv)) hs
  have e : a = b := by
    by_contra hn
    have h4 : ({a,b,v,w} : Finset Cell).card = 4 := Finset.card_eq_four.mpr
      ⟨a,b,v,w,hn,by rintro rfl; exact ha' hv,by rintro rfl; exact ha' hw,
        by rintro rfl; exact hb' hv,by rintro rfl; exact hb' hw,hvw,rfl⟩
    have hsub : ({a,b,v,w} : Finset Cell) ⊆ U.toFinset := by
      simp [Finset.insert_subset_iff,ha,hb,hvU,hwU]
    have hle := (card_le_card hsub).trans (List.toFinset_card_le U)
    omega
  subst b
  exact no_outer_triangle hV hq hm₀ (fun _ h' => mem_append_right B h')
    (fun x h' => ⟨hp x h',he x h'⟩) hvU hwU ha hs hva hwb

/-! ### A minimal residual list and two forbidden path operations -/

lemma minimize_deficit {V : Cell} {P L : List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle) (he : P ≠ []) :
    ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ (L.length ≤ R.length → K = P) ∧
      (¬ ∃ A S : List Cell, IsTetrahedralization V (A ++ S) ∧ (A ++ S).Nodup ∧
        A ≠ [] ∧ A.IsChain ShareTriangle ∧ S.Sublist R ∧ S.length < R.length) := by
  suffices h : ∀ n : ℕ, ∀ P L : List Cell, L.length ≤ n →
      IsTetrahedralization V (P ++ L) → (P ++ L).Nodup → P.IsChain ShareTriangle → P ≠ [] →
      ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ (L.length ≤ R.length → K = P) ∧
        (¬ ∃ A S : List Cell, IsTetrahedralization V (A ++ S) ∧ (A ++ S).Nodup ∧
          A ≠ [] ∧ A.IsChain ShareTriangle ∧ S.Sublist R ∧ S.length < R.length) from
    h _ P L le_rfl hm hd hc he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P L hle hm hd hc he
    by_cases h : ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length
    · obtain ⟨K,R,hm',hd',he',hc',hs,hlt⟩ := h
      obtain ⟨A,S,hA,hAd,hAe,hAc,hS,_,hmin⟩ := ih R.length (hlt.trans_le hle) K R le_rfl hm' hd' hc' he'
      exact ⟨A,S,hA,hAd,hAe,hAc,hS.trans hs,fun hh => (not_lt.mpr hh (hS.length_le.trans_lt hlt)).elim,hmin⟩
    exact ⟨P,L,hm,hd,he,hc,List.Sublist.refl _,fun _ => rfl,h⟩

lemma minimal_corner {V : Cell} {q : Point} (hV : IsVertexSet V) (hq : q ∈ V)
    (h0 : ∃ M : List Cell, IsTetrahedralization (V.erase q) M ∧ M ≠ [] ∧ M.Nodup ∧ M.IsChain ShareTriangle) :
    ∃ B U P L : List Cell, IsTetrahedralization V (B ++ U) ∧ (∀ u ∈ B, q ∉ u) ∧
      U.length + 2 ≤ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)).card ∧
      (∀ v ∈ U, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p)) ∧
      IsTetrahedralization V (P ++ L) ∧ (P ++ L).Nodup ∧
      P ≠ [] ∧ P.IsChain ShareTriangle ∧
      L.Sublist U ∧ L.length < U.length ∧
      (L.length + 1 = U.length → ∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
          ∀ y ∈ P, q ∈ y → s ∈ y ∧ y ⊆ insert q t) ∧
      (¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length) := by
  obtain ⟨B,hB,hn,hbd,hbc⟩ := h0
  obtain ⟨U,hm,hd,hu,hle,ho⟩ := place_few hV hq hB hn hbd
  have hout (t : Cell) (ht : t ∈ B) : q ∉ t :=
    fun h => Finset.notMem_erase _ _ ((hB.1 _ ht).1 h)
  obtain ⟨K,R,hk,hkd,hke,hkc,hR,hlt,htight⟩ := improve_outer hV hq hm hd hbc hu hout (by
    intro v hv
    obtain ⟨hqv,hs,t,ht,hsh,_⟩ := ho _ hv
    exact ⟨hqv,hs,t,ht,hsh⟩)
  obtain ⟨P,L,hp,hpd,hpe,hpc,hL,hkeep,hmin⟩ := minimize_deficit hk hkd hkc hke
  have hdrop : L.length + 1 = U.length → ∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
          ∀ y ∈ P, q ∈ y → s ∈ y ∧ y ⊆ insert q t := by
    intro h
    have hl := hL.length_le
    rw [hkeep (by omega)]
    obtain ⟨t,htt,hqt,s,hst,hse,hy⟩ := htight (by omega)
    exact ⟨t,htt,hqt,s,hst,hse,fun y hyp hqy => hy _ hyp
      (fun h => hout _ h hqy)⟩
  refine ⟨B,U,P,L,hm,hout,hle,?_,hp,hpd,hpe,hpc,hL.trans hR,hL.length_le.trans_lt hlt,hdrop,hmin⟩
  intro v hv
  obtain ⟨hqv,hs,_,_,_,hvisible⟩ := ho v hv
  exact ⟨hqv,hs,hvisible⟩

lemma cannot_end {V : Cell} {P L : List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length) :
    ∀ K : List Cell, K.Perm P → K.IsChain ShareTriangle →
      ∀ t ∈ K.head?, ∀ v ∈ L, ¬ ShareTriangle t v := by
  intro K hp hc t ht v hv hs
  exact hmin (erase_apex hm hd hv ⟨K,hp,hc,fun x hx => by
    have e := Option.some.inj (ht.symm.trans hx)
    rw [← e]
    exact share_symm hs⟩)

lemma forbid_insertion {V : Cell} {P L A B T R : List Cell} {x y : Cell}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (hp : (A ++ x :: y :: B).Perm P) (ht : (T ++ R).Perm L) (he : T ≠ [])
    (hs : R.Sublist L) (hc : (A ++ x :: (T ++ y :: B)).IsChain ShareTriangle) : False := by
  have hperm : ((A ++ x :: (T ++ y :: B)) ++ R).Perm (P ++ L) := by
    have hh : (T ++ y :: B).Perm ((y :: B) ++ T) := List.perm_append_comm
    have h := ((hh.append_right R).append_left [x]).append_left A
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h ⊢
    exact h.trans (by simpa only [List.append_assoc,List.cons_append] using hp.append ht)
  apply hmin
  refine ⟨_,_,mesh_perm hperm.symm hm,hperm.nodup_iff.mpr hd,by simp,hc,hs,?_⟩
  have hh := ht.length_eq
  rw [List.length_append] at hh
  have hh' := List.length_pos_iff.mpr he
  omega

/- A single virtual edge is forbidden even if the path is globally
   reordered first. Each of the two path segments may consist of
   just its contact cell. -/
lemma forbid_bridge {V : Cell} {P L : List Cell}
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length) :
    ∀ x y : Cell, ∀ v ∈ L, ∀ w ∈ L, ShareTriangle x v → ShareTriangle y w →
      (v = w ∨ ShareTriangle v w) → ∀ A B : List Cell, (A ++ x :: y :: B).Perm P →
        (A ++ [x]).IsChain ShareTriangle → (y :: B).IsChain ShareTriangle → False := by
  intro x y v hv w hw hx hy h A B hp ha hb
  have hwy := share_symm hy
  rcases h with rfl|h
  · have ht : ([v] ++ L.erase v).Perm L := (perm_cons_erase hv).symm
    exact forbid_insertion hm hd hmin hp ht (by simp) List.erase_sublist
      (path_splice _ _ _ _ ha (isChain_cons_cons.mpr ⟨hwy,hb⟩) hx)
  have hne : w ≠ v := by
    rintro rfl
    exact not_self (hm.1 _ (mem_append_right P hv)) h
  have hw' := (List.mem_erase_of_ne hne).mpr hw
  have ht : ([v,w] ++ (L.erase v).erase w).Perm L :=
    (List.Perm.cons _ (perm_cons_erase hw').symm).trans (perm_cons_erase hv).symm
  exact forbid_insertion hm hd hmin hp ht (by simp) (List.erase_sublist.trans List.erase_sublist)
    (path_splice _ _ _ _ ha (isChain_cons_cons.mpr
      ⟨h,isChain_cons_cons.mpr ⟨hwy,hb⟩⟩) hx)

/-! ### No closed set of missed cones and no common owner -/

/- There is no closed subsystem of unvisited outer cones. -/
lemma side_exit {V : Cell} {q : Point} {P L S : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (hq : q ∈ V) (hW : IsVertexSet (V.erase q)) (ho : ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p))
    (hS : S ⊆ L) (hn : S ≠ []) :
    ∃ v ∈ S, ∃ x ∈ P ++ L, x ∉ S ∧ q ∈ x ∧ ShareTriangle v x := by
  by_contra hno
  let A := fun v w : Cell => ShareTriangle v w ∧ ∃ t ∈ P, q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ a, b a = a.val) ∧ (∀ p, p ∈ (v ∩ w).erase q ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) ∧
      ∃ i : t, b.coord i q < 0 ∧ v = insert q (t.erase i.val)
  have ha (v : Cell) (hv : v ∈ S) : ∃ w ∈ S, A v w := by
    have hvl := hS hv
    obtain ⟨hqv,_,hvis⟩ := ho v hvl
    obtain ⟨t,ht,hqt,h⟩ := residual_base hW hm hvl hqv (fun _ h => (ho _ h).1) hvis
    obtain ⟨w,hw,hqw,hvw,hw'⟩ := blocked_face hV hm hd hc ht hvl h hqt hqv hmin
    have hwS : w ∈ S := by
      by_contra h
      exact hno ⟨v,hv,w,hw,h,hqw,hvw⟩
    exact ⟨w,hwS,hvw,t,ht,hw'⟩
  obtain ⟨v,hv,w,hw,⟨hs,t,ht,h1⟩,_,u,hu,h2⟩ := outer_arrows hV hq hm
    (fun _ h => mem_append_right P (hS h)) hn
    (fun _ h => ⟨(ho _ (hS h)).1,(ho _ (hS h)).2.1⟩) A ha (fun _ _ _ _ h => h.1)
  rw [Finset.inter_comm w v] at h2
  exact hmin (mutual_swap hm ht hu (hS hv) (hS hw) hs rfl h1 h2 hd hc hq)

lemma no_common_host {V t v w : Cell} {P L : List Cell} {q : Point}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (ht : t ∈ P) (hv : v ∈ L) (hw : w ∈ L) (hne : v ≠ w)
    (htv : ShareTriangle t v) (htw : ShareTriangle t w)
    (hqt : q ∉ t) (hqv : q ∈ v) (hqw : q ∈ w) : False := by
  have htm := mem_append_left L ht
  have hvm := mem_append_right P hv
  have hwm := mem_append_right P hw
  have hq := (hm.1 _ hvm).1 hqv
  obtain ⟨b,hb⟩ := cell_basis (hm.1 _ htm)
  obtain ⟨i,hi,he⟩ := shared_tip hm htm hvm htv hqt hqv hb
  obtain ⟨j,hj,he'⟩ := shared_tip hm htm hwm htw hqt hqw hb
  have hne' : i ≠ j := by rintro rfl; exact hne (he.trans he'.symm)
  have hs : ShareTriangle v w := by rw [he,he']; exact replace_share (hm.1 _ htm) hqt hne'
  have hjw : j.val ∉ w := by
    rw [he']
    exact fun h => (mem_insert.mp h).elim (fun e => hqt (e ▸ j.property))
      (fun h' => Finset.notMem_erase _ _ h')
  have hiv : i.val ∉ v := by
    rw [he]
    exact fun h => (mem_insert.mp h).elim (fun e => hqt (e ▸ i.property))
      (fun h' => Finset.notMem_erase _ _ h')
  have h1 := arrow_face hV hq hm htm hvm hqt hb hi he hj.le (Ne.symm hne') hs hjw
  have h2 := arrow_face hV hq hm htm hwm hqt hb hj he' hi.le hne' (share_symm hs) hiv
  rw [Finset.inter_comm w v] at h2
  exact hmin (mutual_swap hm ht ht hv hw hs rfl ⟨hqt,b,hb,h1,i,hi,he⟩
    ⟨hqt,b,hb,h2,j,hj,he'⟩ hd hc hq)

lemma disjoint_contacts {V t v w : Cell} {P L : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (ht : t ∈ P) (hv : v ∈ L) (hw : w ∈ L) (hs : ShareTriangle v w)
    (htv : ShareTriangle t v) (htw : ShareTriangle t w) : False := by
  have htm := mem_append_left L ht
  have hvm := mem_append_right P hv
  have hwm := mem_append_right P hw
  obtain ⟨q,hqv,hqt⟩ := shared_omit (hm.1 _ hvm) (share_symm htv)
  have hne : v ≠ w := by rintro rfl; exact not_self (hm.1 _ hvm) hs
  by_cases hqw : q ∈ w
  · exact no_common_host hV hm hd hc hmin ht hv hw hne htv htw hqt hqv hqw
  have he := unique_port hm hvm htm hwm (by rintro rfl; exact hqt hqv) hne hqv
    (shared_face (hm.1 _ hvm) (share_symm htv) hqv hqt)
    (shared_face (hm.1 _ hvm) hs hqv hqw)
  exact hd.disjoint ht (he.symm ▸ hw)

/-! ### The exact contact counts for one or two missing cells -/

lemma base_count {V v : Cell} {P L : List Cell} {q : Point}
    (hm : IsTetrahedralization V (P ++ L))
    (hW : IsVertexSet (V.erase q)) (ho : ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p))
    (hv : v ∈ L) :
    (P.toFinset.filter fun t => ShareTriangle v t).card = (P.toFinset.filter fun x => q ∈ x ∧ ShareTriangle v x).card + 1 := by
  obtain ⟨hqv,_,hvis⟩ := ho v hv
  obtain ⟨t,ht,hqt,h⟩ := residual_base hW hm hv hqv (fun _ h => (ho _ h).1) hvis
  have htm := mem_append_left L ht
  have hvm := mem_append_right P hv
  have he : (P.toFinset.filter fun t => ShareTriangle v t) = insert t (P.toFinset.filter fun x => q ∈ x ∧ ShareTriangle v x) := by
    ext u
    simp only [mem_filter,mem_insert,mem_toFinset]
    constructor
    · rintro ⟨hu,huv⟩
      by_cases hqu : q ∈ u
      · exact .inr ⟨hu,hqu,huv⟩
      exact .inl (unique_port hm hvm (mem_append_left L hu) htm
        (by rintro rfl; exact hqu hqv) (by rintro rfl; exact hqt hqv) hqv
        (shared_face (hm.1 _ hvm) huv hqv hqu)
        (shared_face (hm.1 _ hvm) (share_symm h) hqv hqt))
    rintro (rfl|⟨hu,_,huv⟩)
    · exact ⟨ht,share_symm h⟩
    exact ⟨hu,huv⟩
  rw [he,Finset.card_insert_of_notMem (by simp [hqt])]

lemma lone_exit {V v : Cell} {P L : List Cell} {q : Point}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length) (hq : q ∈ V) (hW : IsVertexSet (V.erase q)) (ho : ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p))
    (hv : v ∈ L) (hi : ∀ u ∈ L, ¬ ShareTriangle v u) :
    0 < (P.toFinset.filter fun x => q ∈ x ∧ ShareTriangle v x).card := by
  obtain ⟨t,ht,x,hx,_,hqx,hs⟩ := side_exit hV hm hd hc hmin hq hW ho
    (S := [v]) (by simpa using hv) (by simp)
  obtain rfl := List.mem_singleton.mp ht
  have hxp := (mem_append.mp hx).resolve_right (fun h => hi _ h hs)
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_toFinset.mpr hxp,hqx,hs⟩⟩

lemma contact_bound {V v : Cell} {P L B U : List Cell} {q : Point}
    (hV : IsVertexSet V) (hm₀ : IsTetrahedralization V (B ++ U)) (hout : ∀ u ∈ B, q ∉ u)
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hL : L.Sublist U) (hp : ∀ v ∈ U, q ∈ v)
    (hc : P.IsChain ShareTriangle) (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (hq : q ∈ V) (hW : IsVertexSet (V.erase q)) (ho : ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p))
    (hv : v ∈ L) :
    1 ≤ (P.toFinset.filter fun t => ShareTriangle v t).card ∧ (P.toFinset.filter fun t => ShareTriangle v t).card + L.length ≤ U.length + 1 ∧
      ((∀ u ∈ L, ¬ ShareTriangle v u) → 2 ≤ (P.toFinset.filter fun t => ShareTriangle v t).card) := by
  have he := base_count hm hW ho hv
  have hle := side_count hm₀ hout hm hd hL hp hv
  refine ⟨by omega,by omega,?_⟩
  intro hi
  have hpos := lone_exit hV hm hd hc hmin hq hW ho hv hi
  omega

lemma one_profile {V v : Cell} {P L B U : List Cell} {q : Point}
    (hV : IsVertexSet V) (hm₀ : IsTetrahedralization V (B ++ U)) (hout : ∀ u ∈ B, q ∉ u)
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hL : L.Sublist U) (hp : ∀ v ∈ U, q ∈ v)
    (hc : P.IsChain ShareTriangle) (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (hq : q ∈ V) (hW : IsVertexSet (V.erase q)) (ho : ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p))
    (hle : U.length ≤ 3) (h : L = [v]) :
    2 ≤ (P.toFinset.filter fun t => ShareTriangle v t).card ∧ (P.toFinset.filter fun t => ShareTriangle v t).card ≤ 3 := by
  have hv : v ∈ L := by simp [h]
  have hh (u : Cell) (hu : u ∈ L) : ¬ ShareTriangle v u := by
    rw [h] at hu
    rw [List.mem_singleton.mp hu]
    exact not_self (hm.1 _ (mem_append_right P hv))
  obtain ⟨_,h1,h2⟩ := contact_bound hV hm₀ hout hm hd hL hp hc hmin hq hW ho hv
  have hlen : L.length = 1 := by simp [h]
  exact ⟨h2 hh,by omega⟩

lemma two_profile {V v w : Cell} {P L B U : List Cell} {q : Point}
    (hV : IsVertexSet V) (hm₀ : IsTetrahedralization V (B ++ U)) (hout : ∀ u ∈ B, q ∉ u)
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hL : L.Sublist U) (hp : ∀ v ∈ U, q ∈ v)
    (hc : P.IsChain ShareTriangle) (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (hq : q ∈ V) (hW : IsVertexSet (V.erase q)) (ho : ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p))
    (he : ∀ x ∈ U, x.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)))
    (hle : U.length ≤ 3) (h : L = [v,w]) :
    (if ShareTriangle v w then
      (P.toFinset.filter fun t => ShareTriangle v t).card + (P.toFinset.filter fun t => ShareTriangle w t).card = 3 ∧
      ∀ t ∈ P, ShareTriangle t v → ¬ ShareTriangle t w
    else (P.toFinset.filter fun t => ShareTriangle v t).card = 2 ∧ (P.toFinset.filter fun t => ShareTriangle w t).card = 2) := by
  have hv : v ∈ L := by simp [h]
  have hw : w ∈ L := by simp [h]
  have hlen : L.length = 2 := by simp [h]
  have hh {x : Cell} (hx : x ∈ L) := contact_bound hV hm₀ hout hm hd hL hp hc hmin hq hW ho hx
  obtain ⟨h1,h2,h3⟩ := hh hv
  obtain ⟨k1,k2,k3⟩ := hh hw
  split
  next hsh =>
    refine ⟨?_, fun _ ht htv htw => disjoint_contacts hV hm hd hc hmin ht hv hw hsh htv htw⟩
    have hv' := base_count hm hW ho hv
    have hw' := base_count hm hW ho hw
    have hit : 0 < (P.toFinset.filter fun x => q ∈ x ∧ ShareTriangle v x).card ∨ 0 < (P.toFinset.filter fun x => q ∈ x ∧ ShareTriangle w x).card := by
      obtain ⟨u,hu,x,hx,hn,hqx,hux⟩ := side_exit hV hm hd hc hmin hq hW ho
        (List.Subset.refl L) (by simp [h])
      have hxp := (mem_append.mp hx).resolve_right hn
      simp only [h,mem_cons,not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl
      · exact Or.inl (card_pos.mpr ⟨x,mem_filter.mpr
          ⟨mem_toFinset.mpr hxp,hqx,hux⟩⟩)
      exact Or.inr (card_pos.mpr ⟨x,mem_filter.mpr
        ⟨mem_toFinset.mpr hxp,hqx,hux⟩⟩)
    have zero : (P.toFinset.filter fun x => q ∈ x ∧ ShareTriangle v x).card = 0 ∨ (P.toFinset.filter fun x => q ∈ x ∧ ShareTriangle w x).card = 0 := by
      rcases adjacent_sides hV hq hm₀ hout hm hd hL hp he hle hv hw hsh with ht|ht
      · apply Or.inl
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨hy',hqy,hvy⟩ := mem_filter.mp hy
        exact ht y (mem_toFinset.mp hy') hqy hvy
      apply Or.inr
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy',hqy,hwy⟩ := mem_filter.mp hy
      exact ht y (mem_toFinset.mp hy') hqy hwy
    omega
  next hsh =>
    have hnv : ∀ u ∈ L, ¬ ShareTriangle v u := by
      intro u hu
      simp only [h,mem_cons,not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl
      · exact not_self (hm.1 _ (mem_append_right P hv))
      exact hsh
    have hnw : ∀ u ∈ L, ¬ ShareTriangle w u := by
      intro u hu
      simp only [h,mem_cons,not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl
      · exact fun h' => hsh (share_symm h')
      exact not_self (hm.1 _ (mem_append_right P hw))
    have hv' := h3 hnv
    have hw' := k3 hnw
    omega

/-! ### A geometric obstruction at every cross face -/

lemma sign_intersection {t J : Cell} {q : Point} {b : AffineBasis t ℝ Point}
    (hb : ∀ i, b i = i.val) (hq : q ∉ t)
    (hJ : ∀ p, p ∈ J ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) :
    (region J ∩ region (insert q t \ J)).Nonempty := by
  by_contra h
  obtain ⟨L,a,c,hL,hac,hR⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ (J : Set Point)) (J.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ (↑(insert q t \ J) : Set Point)) (closed_region _) (Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp h))
  let f := L.toLinearMap.toAffineMap - AffineMap.const ℝ Point a
  have he (x : Point) : f x = L x - a := rfl
  have ht : J ⊆ t := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := (hJ p).mp hp
    exact k.property
  have hf (x : Point) (hx : x ∈ insert q t) (hx' : x ∉ J) : 0 < f x := by
    rw [he]
    exact sub_pos.mpr (hac.trans (hR _ (subset_convexHull ℝ _ (Finset.mem_sdiff.mpr ⟨hx,hx'⟩))))
  have hp := hf q (mem_insert_self _ _) (fun h' => hq (ht h'))
  apply hp.not_ge
  rw [← affine_weight b f q]
  apply Finset.sum_nonpos
  intro k _
  rw [hb]
  rcases le_or_gt (b.coord k q) 0 with hk|hk
  · have hn : k.val ∉ J := by
      intro h'
      obtain ⟨j,hj,e⟩ := (hJ _).mp h'
      exact hk.not_gt ((show j = k from Subtype.ext e) ▸ hj)
    exact mul_nonpos_of_nonpos_of_nonneg hk (hf _ (mem_insert_of_mem k.property) hn).le
  have hmem := (hJ _).mpr ⟨k,hk,rfl⟩
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr
    (hL _ (subset_convexHull ℝ _ hmem)).le)

lemma obstruction_internal {V J t v w : Cell} {q : Point} {M : List Cell}
    (hm : IsTetrahedralization V M) (ht : t ∈ M) (hv : v ∈ M) (hw : w ∈ M)
    (hs : ShareTriangle v w) (hqv : q ∈ v) (heJ : J = (v ∩ w).erase q)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (hJ : ∀ p, p ∈ J ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) :
    ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p := by
  rintro ⟨g,hg,hgz,hgn⟩
  have hgq := le_antisymm (side_bound hb g (fun _ h => hgn _ ((hm.1 _ ht).1 h))
    (fun k hk => hgz _ ((hJ _).mpr ⟨k,hk,rfl⟩))).1 (hgn _ ((hm.1 _ hv).1 hqv))
  obtain ⟨a,ha,haw⟩ := shared_omit (hm.1 _ hv) hs
  have hn (p : Point) (hp : p ∈ v) (hpa : p ≠ a) : g p = 0 := by
    by_cases e : p = q
    · rwa [e]
    apply hgz
    rw [heJ]
    exact mem_erase.mpr ⟨e,mem_inter.mpr ⟨hp,
      shared_face (hm.1 _ hv) hs ha haw (mem_erase.mpr ⟨hpa,hp⟩)⟩⟩
  have hga : 0 < g a := by
    refine lt_of_le_of_ne (hgn _ ((hm.1 _ hv).1 ha)) ?_
    intro e
    apply hg
    obtain ⟨c,hc⟩ := cell_basis (hm.1 _ hv)
    apply AffineMap.ext_on c.tot
    rintro _ ⟨k,rfl⟩
    change g (c k) = 0
    rw [hc]
    by_cases h : k.val = a
    · rw [h,← e]
    exact hn _ k.property h
  exact wall_closed hm hv hw hs ha haw g hga hn hgn

/- Every cross face has an interior edge which intersects the
   complementary triangle of the five sites, allowing a flat hit. -/
theorem crossed_edge {V : Cell} {P L : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length) :
    ∀ v ∈ L, ∀ t ∈ P, ShareTriangle v t → ∃ J ⊆ v ∩ t, J.card = 2 ∧
      (region J ∩ region ((v ∪ t) \ J)).Nonempty ∧
      (¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p) := by
  intro v hv t ht hs
  have hvm := mem_append_right P hv
  obtain ⟨q,hqv,hqt⟩ := shared_omit (hm.1 _ hvm) hs
  obtain ⟨w,hw,hqw,hvw,_,b,hb,hpos,i,_,e⟩ :=
    blocked_face hV hm hd hc ht hv (share_symm hs) hqt hqv hmin
  let J := (v ∩ w).erase q
  have hsub : J ⊆ v ∩ t := by
    intro p hp
    obtain ⟨hpq,hp'⟩ := mem_erase.mp hp
    have hpv := (mem_inter.mp hp').1
    exact mem_inter.mpr ⟨hpv,shared_face (hm.1 _ hvm) hs hqv hqt
      (mem_erase.mpr ⟨hpq,hpv⟩)⟩
  refine ⟨J,hsub,?_,?_,obstruction_internal hm (mem_append_left _ ht) hvm hw hvw
    hqv rfl hb hpos⟩
  · unfold J
    rw [card_erase_of_mem (mem_inter.mpr ⟨hqv,hqw⟩),show (v ∩ w).card = 3 from hvw]
  · have he : v ∪ t = insert q t := by
      rw [e,Finset.insert_union,Finset.union_eq_right.mpr (erase_subset _ _)]
    rw [he]
    exact sign_intersection hb hqt hpos

/-! ### Low degrees and the obstruction with a single omission -/

lemma minimum_degree {V : Cell} (hV : IsVertexSet V) (hc : 5 ≤ V.card)
    (ih : ∀ W ⊂ V, IsVertexSet W → ∃ L : List Cell, IsTetrahedralization W L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle)
    (hbad : ¬ ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle) :
    (∀ z ∈ V, 4 ≤ ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a)).card) ∧ (∀ z ∈ V, ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).card + 4 ≤ V.card) := by
  constructor
  · intro q hq
    by_contra! hd
    have hW := full_deletion hV hq (by omega)
    obtain ⟨P,L,hm,hpd,hpn,hpc,hL,_⟩ :=
      insert_bound hV hq (ih _ (Finset.erase_ssubset hq) hW)
    have he : L = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he,List.append_nil] at hm hpd
    exact hbad ⟨P,hm,hpn,hpd,hpc⟩
  intro q hq
  by_contra! h
  exact hbad (two_noncofacial hV hq (by omega))

lemma many_fives {V : Cell} (hV : IsVertexSet V)
    (hm : ∀ z ∈ V, 5 ≤ ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a)).card) :
    12 ≤ (V.filter fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a)).card = 5).card := by
  let D := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a)).card
  have h (z : Point) (hz : z ∈ V) : 6 ≤ D z + if D z = 5 then 1 else 0 := by
    have h5 : 5 ≤ D z := hm z hz
    split <;> omega
  have hle := sum_le_sum h
  rw [sum_const_nat (m := 6) (fun _ _ => rfl),Finset.sum_add_distrib,
    Finset.sum_boole,Nat.cast_id] at hle
  have hs : (∑ z ∈ V, D z) + 12 ≤ 6 * V.card := polytope_degree_sum hV
  change 12 ≤ (V.filter fun z => D z = 5).card
  omega

lemma locked_single {V x : Cell} {K : List Cell} (hV : IsVertexSet V)
    (hbad : ¬ ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle)
    (hm : IsTetrahedralization V (K ++ [x])) (hd : (K ++ [x]).Nodup)
    (hc : K.IsChain ShareTriangle) :
    (∀ t ∈ K.head?, ¬ ShareTriangle t x) ∧
      (∀ t ∈ K, ShareTriangle x t → ∃ J ⊆ x ∩ t, J.card = 2 ∧
        (region J ∩ region ((x ∪ t) \ J)).Nonempty ∧
        (¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p)) := by
  have hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist [x] ∧ R.length < [x].length := by
    rintro ⟨P,R,hp,hpd,hpn,hpc,_,hle⟩
    have he : R = [] := List.length_eq_zero_iff.mp (by simp only [List.length_singleton] at hle; omega)
    rw [he,List.append_nil] at hp hpd
    exact hbad ⟨P,hp,hpn,hpd,hpc⟩
  exact ⟨fun _ h => cannot_end hm hd hmin K (List.Perm.refl _) hc _ h _ mem_cons_self,
    crossed_edge hV hm hd hc hmin _ mem_cons_self⟩

/-! ### Cofacial pairs on the rim of a pulling -/

/- A cell with two labels has a unique boundary side. Both label
   sites are cofacial with the pulling vertex. -/
lemma rim_edge {V : Cell} {ts : List Cell} {p q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {t : Cell} (ht : t ∈ ts) (hg : (G t).card ≤ 2) (hp : p ∈ G t) :
    p ∈ F ∧ ∃ r ∈ F, r ≠ p ∧ r ∈ G t ∧
      ∀ u ∈ ts, p ∈ u → r ∈ u → t = u := by
  obtain ⟨u,hu,w,hw,hne,eu,ew⟩ := two_contacts hm hcontact ht
  have h2 : (G t).card = 2 := le_antisymm hg (degree_labels hm hG ht [u,w]
    (by simp [hne]) (by simp [hu,hw,eu,ew]))
  obtain ⟨r,hr,hrp⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p} : Cell).card < (G t).card by rw [h2,Finset.card_singleton]; decide)
  have hne' : r ≠ p := by simpa using hrp
  have hsites (z : Point) (hz : z ∈ G t) : z ∈ t ∧ z ≠ q := by
    obtain ⟨hzt,y,hy,_,hzy⟩ := (hG _ _).mp hz
    exact ⟨hzt,by rintro rfl; exact hzy (hpull _ hy)⟩
  obtain ⟨hpt,hpq⟩ := hsites _ hp
  obtain ⟨hrt,hrq⟩ := hsites _ hr
  have h3 : ({q,p,r} : Cell).card = 3 :=
    Finset.card_eq_three.mpr ⟨q,p,r,Ne.symm hpq,Ne.symm hrq,Ne.symm hne',rfl⟩
  obtain ⟨a,ha,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({q,p,r} : Cell).card < t.card by rw [h3,(hm.1 _ ht).2.1]; decide)
  simp only [mem_insert,mem_singleton,not_or] at hout
  rcases wall_of_mesh hm t ht a ha with ⟨f,hfa,hzero,hpos⟩|⟨v,hv,hav,hs⟩
  · have hf : f ≠ 0 := fun e => hfa.ne' (by rw [e]; rfl)
    have fq := hzero q (hpull _ ht) (Ne.symm hout.1)
    have fp := hzero p hpt (Ne.symm hout.2.1)
    have fr := hzero r hrt (Ne.symm hout.2.2)
    refine ⟨(hF _).mpr ⟨mem_erase.mpr ⟨hpq,(hm.1 _ ht).1 hpt⟩,f,hf,fq,fp,hpos⟩,
      r,(hF _).mpr ⟨mem_erase.mpr ⟨hrq,(hm.1 _ ht).1 hrt⟩,f,hf,fq,fr,hpos⟩,
      hne',hr,?_⟩
    intro v hv hpv hrv
    exact exposed_wall_unique hm ht hv
      (by simp [Finset.insert_subset_iff,hpull _ ht,hpt,hrt])
      (by simp [Finset.insert_subset_iff,hpull _ hv,hpv,hrv]) h3 f hf fq fp fr
      (fun _ h => hpos _ ((hm.1 _ ht).1 h)) (fun _ h => hpos _ ((hm.1 _ hv).1 h))
  have hga : a ∈ G t := (hG _ _).mpr ⟨ha,v,hv,triangle_of_switch (hm.1 _ ht) ha hav hs,hav⟩
  exact (hg.not_gt (Finset.two_lt_card.mpr
    ⟨a,hga,p,hp,r,hr,hout.2.1,hout.2.2,Ne.symm hne'⟩)).elim

lemma rim_short {V : Cell} {ts : List Cell} {q p : Point}
    (hv : IsVertexSet V)
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    (hp : p ∈ ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))) :
    (ts.toFinset.filter fun t => p ∈ t).card + 2 ≤ ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).card := by
  obtain ⟨hp',hh⟩ := mem_filter.mp hp
  obtain ⟨hpq,hpv⟩ := mem_erase.mp hp'
  let S := ts.toFinset.filter fun t => p ∈ t
  let F := ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).erase q
  have hS (t : Cell) (ht : t ∈ S) : t ∈ ts ∧ q ∈ t ∧ p ∈ t := by
    obtain ⟨h,hp⟩ := mem_filter.mp ht
    exact ⟨mem_toFinset.mp h,hpull _ (mem_toFinset.mp h),hp⟩
  have hle (r : Point) (hr : r ∈ F) : (S.filter (fun t => r ∈ t)).card ≤ 2 := by
    obtain ⟨hrq,hr'⟩ := mem_erase.mp hr
    have hrp := (mem_erase.mp (mem_filter.mp hr').1).1
    apply two_tips hm hpq hrq hrp
    intro t ht
    obtain ⟨ht',hrt⟩ := mem_filter.mp ht
    obtain ⟨hts,hqt,hpt⟩ := hS _ ht'
    exact ⟨hts,hqt,hpt,hrt⟩
  have heq (t : Cell) (ht : t ∈ S) : (F.filter (fun r => r ∈ t)).card = 2 := by
    obtain ⟨hts,hqt,hpt⟩ := hS _ ht
    obtain ⟨f,hfq,hf,hff⟩ := outside_form hm hpull hts
    have hf0 : f ≠ 0 := fun h => hfq.ne' (by rw [h]; rfl)
    have he : F.filter (fun r => r ∈ t) = (t.erase q).erase p := by
      ext r
      constructor
      · intro h
        obtain ⟨h',hrt⟩ := mem_filter.mp h
        obtain ⟨hrq,he⟩ := mem_erase.mp h'
        exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he).1).1,
          mem_erase.mpr ⟨hrq,hrt⟩⟩
      intro h
      obtain ⟨hrp,h'⟩ := mem_erase.mp h
      obtain ⟨hrq,hrt⟩ := mem_erase.mp h'
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hrq,mem_filter.mpr
        ⟨mem_erase.mpr ⟨hrp,(hm.1 _ hts).1 hrt⟩,f,hf0,hf _ hpt hpq,hf _ hrt hrq,hff⟩⟩,hrt⟩
    rw [he, card_erase_of_mem (mem_erase.mpr ⟨hpq,hpt⟩),
      card_erase_of_mem hqt, (hm.1 _ hts).2.1]
  have hb := boundary_twice hv hm hpull hcontact hG hp' hh
  obtain ⟨t,ht⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hb)
  obtain ⟨htb,hpt⟩ := mem_filter.mp ht
  obtain ⟨hts,htg⟩ := mem_filter.mp htb
  have hft := mem_toFinset.mp hts
  obtain ⟨_,r,hr,hrp,hrt,he⟩ := rim_edge hm hpull hcontact hG
    (F := ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))) (fun _ => mem_filter) hft htg hpt
  have hpt' := ((hG _ _).mp hpt).1
  have hrt' := ((hG _ _).mp hrt).1
  have hrq := (mem_erase.mp (mem_filter.mp hr).1).1
  obtain ⟨f,hfq,hf,hff⟩ := outside_form hm hpull hft
  have hrF : r ∈ F := mem_erase.mpr ⟨hrq,mem_filter.mpr
    ⟨mem_erase.mpr ⟨hrp,(hm.1 _ hft).1 hrt'⟩,f,fun e => hfq.ne' (by rw [e]; rfl),
      hf _ hpt' hpq,hf _ hrt' hrq,hff⟩⟩
  have h1 : (S.filter (fun u => r ∈ u)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu',hru⟩ := mem_filter.mp hu
    obtain ⟨hv',hrv⟩ := mem_filter.mp hv
    obtain ⟨hus,_,hpu⟩ := hS _ hu'
    obtain ⟨hvs,_,hpv'⟩ := hS _ hv'
    exact (he _ hus hpu hru).symm.trans (he _ hvs hpv' hrv)
  have h := Finset.sum_lt_sum hle ⟨r,hrF,by omega⟩
  rw [double_count F S (fun r t => r ∈ t), sum_const_nat heq,
    sum_const_nat (m := 2) (fun _ _ => rfl)] at h
  have hq : q ∈ ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)) := by
    obtain ⟨g,hg,hgq,hgp,hgn⟩ := hh
    exact mem_filter.mpr ⟨mem_erase.mpr
      ⟨Ne.symm hpq,(hm.1 _ hft).1 (hpull _ hft)⟩,g,hg,hgp,hgq,hgn⟩
  have hc : F.card + 1 = ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).card := Finset.card_erase_add_one hq
  change S.card + 2 ≤ ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).card
  omega

lemma labels_erase {ts : List Cell} {q : Point}
    (hpull : ∀ t ∈ ts, q ∈ t)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    (t : Cell) : G t ⊆ t.erase q := by
  intro a ha
  obtain ⟨hat,u,hu,_,hau⟩ := (hG t a).mp ha
  exact mem_erase.mpr ⟨by rintro rfl; exact hau (hpull _ hu),hat⟩

lemma opposite_rim {V : Cell} {ts : List Cell} {p q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlen : ∀ p ∈ F, (ts.toFinset.filter fun t => p ∈ t).card ≤ 3)
    {t u : Cell} (ht : t ∈ ts) (hu : u ∈ ts) (htu : t ≠ u) (h3 : 2 < (G t).card)
    (hp : p ∈ F) (hpt : p ∈ t) (hpu : p ∈ u) :
    (G u).card ≤ 2 ∧ p ∈ G u := by
  have hy := (hF _).mp hp
  obtain ⟨v,hv',w,hw',hvw⟩ := Finset.one_lt_card.mp
    (boundary_twice hv hm hpull hcontact hG hy.1 hy.2)
  simp only [mem_filter,mem_toFinset] at hv' hw'
  by_contra h
  have hu' (x : Cell) (hx : (G x).card ≤ 2) (hx' : p ∈ G x) : u ≠ x := by
    rintro rfl
    exact h ⟨hx,hx'⟩
  have ht' (x : Cell) (hx : (G x).card ≤ 2) : t ≠ x := by
    rintro rfl
    exact h3.not_ge hx
  have he (x : Cell) (hx : x ∈ ts) (hx' : p ∈ x) :
      x ∈ ts.toFinset.filter fun y => p ∈ y := mem_filter.mpr
    ⟨mem_toFinset.mpr hx,hx'⟩
  apply (hlen _ hp).not_gt
  exact Finset.three_lt_card.mpr ⟨t,he _ ht hpt,u,he _ hu hpu,
    v,he _ hv'.1.1 ((hG _ _).mp hv'.2).1,w,he _ hw'.1.1 ((hG _ _).mp hw'.2).1,
    htu,ht' _ hv'.1.2,ht' _ hw'.1.2,hu' _ hv'.1.2 hv'.2,hu' _ hw'.1.2 hw'.2,hvw⟩

/- If a cofacial site occurs at most three times, two cells already
   account for its two boundary contacts. A cell with three labels
   can therefore contain at most one such site. -/
lemma narrow_corner {V : Cell} {ts : List Cell} {q p r : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlen : ∀ p ∈ F, (ts.toFinset.filter fun t => p ∈ t).card ≤ 3)
    {t : Cell} (ht : t ∈ ts) (h3 : 2 < (G t).card)
    (hp : p ∈ F) (hpt : p ∈ t) (hr : r ∈ F) (hrt : r ∈ t) : p = r := by
  by_contra hpr
  obtain ⟨a,ha,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,r} : Cell).card < (G t).card from lt_of_le_of_lt Finset.card_le_two h3)
  simp only [mem_insert,mem_singleton,not_or] at hout
  obtain ⟨hat,u,hu,htu,hau⟩ := (hG _ _).mp ha
  have hne : t ≠ u := fun e => hau (e ▸ hat)
  have hsub := shared_face (hm.1 _ ht) htu hat hau
  obtain ⟨hl,hpu⟩ := opposite_rim hv hm hpull hcontact hG hF hlen ht hu hne h3 hp hpt
    (hsub (mem_erase.mpr ⟨Ne.symm hout.1,hpt⟩))
  obtain ⟨_,hru⟩ := opposite_rim hv hm hpull hcontact hG hF hlen ht hu hne h3 hr hrt
    (hsub (mem_erase.mpr ⟨Ne.symm hout.2,hrt⟩))
  obtain ⟨b,hbu,hbt⟩ := shared_omit (hm.1 _ hu) (share_symm htu)
  have hb : b ∈ G u := (hG _ _).mpr ⟨hbu,t,ht,share_symm htu,hbt⟩
  exact hl.not_gt (Finset.two_lt_card.mpr ⟨p,hpu,r,hru,b,hb,hpr,
    fun e => hbt (e ▸ hpt),fun e => hbt (e ▸ hrt)⟩)

/-! ### Connectivity of the narrow rim and closing a cycle on it -/

lemma two_regular_order {α : Type} [DecidableEq α] {A : α → α → Prop} {L : List α}
    (sym : ∀ {x y}, A x y → A y x) (hd : L.Nodup)
    (h0 : ∀ z ∈ L.toFinset, ¬A z z)
    (h2 : (∀ x ∈ L.toFinset, ∃ u ∈ L.toFinset, ∃ v ∈ L.toFinset, u ≠ v ∧ A x u ∧ A x v ∧
      ∀ y ∈ L.toFinset, A x y → y = u ∨ y = v))
    (hcut : ∀ B : α → Prop, ∀ t ∈ L.toFinset, B t → ∀ u ∈ L.toFinset, ¬ B u →
      ∃ x ∈ L.toFinset, ∃ y ∈ L.toFinset, B x ∧ ¬ B y ∧ A x y)
    {z : α} (hz : z ∈ L) :
    ∃ l, (z :: l).Perm L ∧ (z :: l).IsChain A := by
  let W := L.toFinset
  obtain ⟨P,hs,hpd,hc,hm⟩ := longest W A
  have hne : P ≠ [] := by
    have hz' := hm [z] (by simp [W,hz]) (by simp) (by simp)
    rintro he
    simp [he] at hz'
  have hpos := List.length_pos_iff.mpr hne
  have h₀ : P[0] ∈ W := hs _ (List.getElem_mem _)
  have hh : P.head? = some P[0] := by rw [List.head?_eq_some_head hne,List.getElem_zero]
  have hmax {x : α} (hx : x ∈ W) (he : A P[0] x) : x ∈ P :=
    ends_closed hs hpd hc hm hx hh (sym he)
  obtain ⟨v,hv,w,hw,hvw,hv',hw',_⟩ := h2 _ h₀
  have h1 : 1 < P.length := by
    have hle := hm [P[0],v] (by simp [h₀,show v ∈ W from hv]) (by
      have hnv : P[0] ≠ v := by rintro rfl; exact h0 _ h₀ hv'
      simp [hnv]) (by simp [hv'])
    exact hle
  have hex : ∃ x ∈ W, A P[0] x ∧ x ≠ P[1] := by
    by_cases e : v = P[1]
    · exact ⟨w,hw,hw',fun e' => hvw (e.trans e'.symm)⟩
    exact ⟨v,hv,hv',e⟩
  obtain ⟨x,hx,hx',hxn⟩ := hex
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (hmax hx hx')
  have hi1 : 1 < i := by
    have h0' : i ≠ 0 := by rintro rfl; exact h0 _ h₀ hx'
    have h1' : i ≠ 1 := by rintro rfl; exact hxn rfl
    omega
  have hi' : i = P.length - 1 := by
    by_contra hno
    have hplus : i+1 < P.length := by omega
    have hminus : i-1 < P.length := by omega
    obtain ⟨a,_,b,_,_,_,_,htwo⟩ := h2 P[i] hx
    have e₁ : A P[i] P[i-1] := by
      apply sym
      have e := List.isChain_iff_getElem.mp hc (i-1) (by omega)
      have he : P[i-1+1] = P[i] := hpd.getElem_inj_iff.mpr (by omega)
      exact he ▸ e
    have e₂ := List.isChain_iff_getElem.mp hc i hplus
    have e₀ := htwo P[0] h₀ (sym hx')
    have e₃ := htwo P[i-1] (hs _ (List.getElem_mem _)) e₁
    have e₄ := htwo P[i+1] (hs _ (List.getElem_mem _)) e₂
    have hne0 : P[0] ≠ P[i-1] := fun e => by have := hpd.getElem_inj_iff.mp e; omega
    have hne1 : P[0] ≠ P[i+1] := fun e => by have := hpd.getElem_inj_iff.mp e; omega
    have hne2 : P[i-1] ≠ P[i+1] := fun e => by have := hpd.getElem_inj_iff.mp e; omega
    grind only
  have he : ∀ u ∈ P.getLast?, ∀ y ∈ P.head?, A u y := by
    have hlast : P.getLast? = some P[i] := by
      rw [List.getLast?_eq_some_getLast hne,List.getLast_eq_getElem]
      exact congrArg some (hpd.getElem_inj_iff.mpr hi'.symm)
    simp only [hlast,hh,Option.mem_def,Option.some.injEq]
    rintro _ rfl _ rfl
    exact sym hx'
  have hall (u : α) (hu : u ∈ W) : u ∈ P := by
    by_contra hn
    obtain ⟨a,_,b,hb,ha,hb',hab⟩ := hcut (fun y => y ∈ P) _ h₀ (List.getElem_mem _) _ hu hn
    exact ends_open hs hpd hc hm hb hb' ha (sym hab) he
  obtain ⟨K,hk,hk'⟩ := cycle_terminal hc he (hall z (mem_toFinset.mpr hz))
  exact ⟨K,hk.trans ((List.perm_ext_iff_of_nodup hpd hd).mpr
    (fun y => ⟨fun h => mem_toFinset.mp (hs y h),fun h => hall y (mem_toFinset.mpr h)⟩)),hk'⟩

lemma small_alphabet {V X t u : Cell}
    (ht : IsTet V t) (hu : IsTet V u) (hne : t ≠ u)
    (ht' : t ⊆ X) (hu' : u ⊆ X) (hx : X.card ≤ 5) : ShareTriangle t u := by
  have hle := (card_le_card (Finset.union_subset ht' hu')).trans hx
  have hi := Finset.card_union_add_card_inter t u
  rw [ht.2.1,hu.2.1] at hi
  have hlt : (t ∩ u).card < 4 := by
    by_contra! hh
    have he := eq_of_subset_of_card_le
      (show t ∩ u ⊆ t from Finset.inter_subset_left) (ht.2.1.le.trans hh)
    have he' := eq_of_subset_of_card_le
      (show t ∩ u ⊆ u from Finset.inter_subset_right) (hu.2.1.le.trans hh)
    exact hne (he.symm.trans he')
  unfold ShareTriangle
  omega

/- The original edge relation may carry extra restrictions used
   only to justify the shortcut. -/
lemma skip_in_chain {P : List Cell} {u : Cell} {A : Cell → Cell → Prop}
    (hc : P.IsChain A) (hd : P.Nodup) (hi : ∀ x y, A x y → ShareTriangle x y)
    (h : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → A x u → A u y → ShareTriangle x y) :
    (P.erase u).IsChain ShareTriangle := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = u
    · subst x
      rw [List.erase_cons_head]
      exact hc.tail.imp (fun a b => hi a b)
    rw [List.erase_cons_tail (by simpa using hx)]
    have ht : xs.IsChain A := hc.tail
    have hrest := ih ht (List.nodup_cons.mp hd).2
      (fun a ha b hb => h _ (List.mem_cons_of_mem x ha) _ (List.mem_cons_of_mem x hb))
    cases xs with
    | nil => simp
    | cons y ys =>
      have hxy := (isChain_cons_cons.mp hc).1
      by_cases hy : y = u
      · subst y
        rw [List.erase_cons_head] at hrest ⊢
        cases ys with
        | nil => simp
        | cons z zs =>
          refine isChain_cons_cons.mpr ⟨h x (by simp) z (by simp) ?_ hxy
            (isChain_cons_cons.mp ht).1,hrest⟩
          rintro rfl
          exact (List.nodup_cons.mp hd).1 (by simp)
      rw [List.erase_cons_tail (by simpa using hy)] at hrest ⊢
      exact isChain_cons_cons.mpr ⟨hi _ _ hxy,hrest⟩

/-! ### Removing a short joint at a missing cell -/

/- A common host can absorb two cells. Here it is important that
   we know which cells have been removed from the remainder. -/
lemma absorb_twins {V t v w : Cell} {P L : List Cell} {q : Point}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (ht : t ∈ P) (hv : v ∈ L) (hw : w ∈ L) (hne : v ≠ w)
    (htv : ShareTriangle t v) (htw : ShareTriangle t w)
    (hqt : q ∉ t) (hqv : q ∈ v) (hqw : q ∈ w) :
    ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ v ∉ R ∧ w ∉ R := by
  have htm := mem_append_left L ht
  have hvm := mem_append_right P hv
  have hwm := mem_append_right P hw
  have hq := (hm.1 _ hvm).1 hqv
  obtain ⟨b,hb⟩ := cell_basis (hm.1 _ htm)
  obtain ⟨i,hi,he⟩ := shared_tip hm htm hvm htv hqt hqv hb
  obtain ⟨j,hj,he'⟩ := shared_tip hm htm hwm htw hqt hqw hb
  have hne' : i ≠ j := by rintro rfl; exact hne (he.trans he'.symm)
  have hs : ShareTriangle v w := by rw [he,he']; exact replace_share (hm.1 _ htm) hqt hne'
  have hjw : j.val ∉ w := by
    rw [he']
    exact fun h => (mem_insert.mp h).elim (fun e => hqt (e ▸ j.property))
      (fun h' => Finset.notMem_erase _ _ h')
  have hiv : i.val ∉ v := by
    rw [he]
    exact fun h => (mem_insert.mp h).elim (fun e => hqt (e ▸ i.property))
      (fun h' => Finset.notMem_erase _ _ h')
  have h1 := arrow_face hV hq hm htm hvm hqt hb hi he hj.le (Ne.symm hne') hs hjw
  have h2 := arrow_face hV hq hm htm hwm hqt hb hj he' hi.le hne' (share_symm hs) hiv
  rw [Finset.inter_comm w v] at h2
  let A := fun x : Cell => x = t ∨ x = v ∨ x = w
  have hat : A t := .inl rfl
  have hav : A v := .inr (.inl rfl)
  have haw : A w := .inr (.inr rfl)
  let J := (v ∩ w).erase q
  obtain ⟨hn,hjt,hjv,hsub,_,hot,hs1⟩ := mutual_half (J := J) hm ht ht hv hw hs rfl
    ⟨hqt,b,hb,h1,i,hi,he⟩ ⟨hqt,b,hb,h2,j,hj,he'⟩ A hat hat hav haw
  obtain ⟨_,_,hjw,hsub',_,_,hs2⟩ := mutual_half (J := J) hm ht ht hw hv (share_symm hs)
    (by unfold J; rw [Finset.inter_comm]) ⟨hqt,b,hb,h2,j,hj,he'⟩ ⟨hqt,b,hb,h1,i,hi,he⟩
    A hat hat haw hav
  have hA : ∀ y ∈ P ++ L, J ⊆ y → A y := by
    apply close_star hm A htm hat hjt hn
    rintro y _ (h|h|h)
    · exact hs1 _ (.inl h)
    · exact hs1 _ (.inr h)
    exact hs2 _ (.inr h)
  have hsingle (x : Cell) (hx : x ∈ P) (hjx : J ⊆ x) : x = t := by
    rcases hA _ (mem_append_left L hx) hjx with e|rfl|rfl
    · exact e
    · exact (hd.disjoint hx hv).elim
    exact (hd.disjoint hx hw).elim
  rcases gap_or_chain hc (fun x => J ⊆ x) with hch | ⟨D,E,x,y,ex,hx,hy⟩
  · have hl : ∀ z ∈ L, J ⊆ z → ∃ a ∈ P, J ⊆ a ∧ z ⊆ insert q a := by
      intro z hz hjz
      refine ⟨t,ht,hjt,?_⟩
      rcases hA _ (mem_append_right P hz) hjz with rfl|rfl|rfl
      · exact (hd.disjoint ht hz).elim
      · exact hsub
      exact hsub'
    have hpn : P ≠ [] := by rintro rfl; exact not_mem_nil ht
    obtain ⟨K,hm',hd',hkn,hkc,hf⟩ := swap_axis hm hd hpn hq hch
      (fun x hx hjx => by rw [hsingle x hx hjx]; exact hot) hl
    refine ⟨K,_,hm',hd',hkn,hkc,List.filter_sublist,?_,?_⟩
    · exact fun h => (of_decide_eq_true (List.mem_filter.mp h).2) hjv
    exact fun h => (of_decide_eq_true (List.mem_filter.mp h).2) hjw
  have hxt := hsingle x (by rw [ex]; simp) hx
  have hyt := hsingle y (by rw [ex]; simp) hy
  rw [ex] at hc
  obtain ⟨_,hxy,_⟩ := List.isChain_append_cons_cons.mp hc
  rw [hxt,hyt] at hxy
  exact (not_self (hm.1 _ htm) hxy).elim

/- A side contact cannot form a triangle with the base contact
   when the covered q-star is a clique. -/
lemma no_short_joint {V t u v : Cell} {P L : List Cell} {q : Point}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (hv : v ∈ L) (ht : t ∈ P) (hu : u ∈ P) (hqt : q ∉ t) (hqv : q ∈ v) (hqu : q ∈ u)
    (htv : ShareTriangle t v) (htu : ShareTriangle t u) (huv : ShareTriangle u v)
    (cl : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → q ∈ x → q ∈ y → ShareTriangle x y) : False := by
  rcases gap_or_chain hc (fun x => ShareTriangle x v) with hch | ⟨D,E,x,y,ex,hx,hy⟩
  case inr =>
    have hc' := hc
    rw [ex] at hc'
    obtain ⟨ha,_,hb⟩ := List.isChain_append_cons_cons.mp hc'
    exact forbid_bridge hm hd hmin x y v hv v hv hx hy (.inl rfl) D E (by rw [ex]) ha hb
  have hum := mem_append_left L hu
  have hqm (x : Cell) (hx : x ∈ P) (hxu : ShareTriangle u x) (hn : ¬ ShareTriangle x v) :
      q ∈ x := by
    by_contra h
    have e := unique_port hm hum (mem_append_left L hx) (mem_append_left L ht)
      (by rintro rfl; exact h hqu) (by rintro rfl; exact hqt hqu) hqu
      (shared_face (hm.1 _ hum) hxu hqu h)
      (shared_face (hm.1 _ hum) (share_symm htu) hqu hqt)
    exact hn (e.symm ▸ htv)
  have hskip : (P.erase u).IsChain ShareTriangle := skip_in_chain hch hd.of_append_left
    (fun _ _ h => h.1) (fun x hx y hy hne a b => cl x hx y hy hne
      (hqm _ hx (share_symm a.1) (fun e => a.2 ⟨e,huv⟩))
      (hqm _ hy b.1 (fun e => b.2 ⟨huv,e⟩)))
  have hp : (P.erase u ++ (u :: L)).Perm (P ++ L) :=
    List.perm_middle.trans ((perm_cons_erase hu).symm.append_right L)
  have hte : t ∈ P.erase u := (List.mem_erase_of_ne (by rintro rfl; exact hqt hqu)).mpr ht
  obtain ⟨K,R,hm',hd',he,hc',hr,hnv,hnu⟩ :=
    absorb_twins hV (mesh_perm hp.symm hm) (hp.nodup_iff.mpr hd) hskip hte
      (List.mem_cons_of_mem _ hv) mem_cons_self
      (by rintro rfl; exact hd.disjoint hu hv) htv htu hqt hqv hqu
  have hsub := hr.erase u
  rw [List.erase_of_not_mem hnu,List.erase_cons_head] at hsub
  refine hmin ⟨K,R,hm',hd',he,hc',hsub,?_⟩
  by_contra! h
  exact hnv ((hsub.eq_of_length_le h).symm ▸ hv)

lemma separate_ports {V : Cell} {q : Point} {P L B U : List Cell}
    (hV : IsVertexSet V) (hm₀ : IsTetrahedralization V (B ++ U)) (hout : ∀ u ∈ B, q ∉ u)
    (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hL : L.Sublist U) (hp : ∀ u ∈ U, q ∈ u)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (ho : ∀ v ∈ L, v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)))
    (hs : ∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
          ∀ y ∈ P, q ∈ y → s ∈ y ∧ y ⊆ insert q t) (hl : U.length = L.length + 1) :
    (∀ v ∈ L, ∀ w ∈ L, ∀ x ∈ P, ShareTriangle x v → ShareTriangle x w → v = w) ∧
    ∀ v ∈ L, ∀ x ∈ P, ∀ y ∈ P, ShareTriangle x v → ShareTriangle y v → ¬ ShareTriangle x y := by
  obtain ⟨t,ht,hqt,s,hst,hse,hs⟩ := hs
  have cl (x : Cell) (hx : x ∈ P) (y : Cell) (hy : y ∈ P) (hne : x ≠ y)
      (hqx : q ∈ x) (hqy : q ∈ y) : ShareTriangle x y :=
    small_alphabet (hm.1 _ (mem_append_left L hx)) (hm.1 _ (mem_append_left L hy))
      hne (hs _ hx hqx).2 (hs _ hy hqy).2 (by rw [Finset.card_insert_of_notMem hqt,ht.2.1])
  have skip (v : Cell) (hv : v ∈ L) : s ∉ v := by
    intro hsv
    exact hse (ho _ hv (mem_erase.mpr ⟨by rintro rfl; exact hqt hst,hsv⟩))
  constructor
  · intro v hv w hw x hx hxv hxw
    by_cases hqx : q ∈ x
    · have hxm := mem_append_left L hx
      have hsx := (hs _ hx hqx).1
      exact unique_port hm hxm (mem_append_right P hv) (mem_append_right P hw)
        (by rintro rfl; exact hd.disjoint hx hv) (by rintro rfl; exact hd.disjoint hx hw)
        hsx (shared_face (hm.1 _ hxm) hxv hsx (skip _ hv))
          (shared_face (hm.1 _ hxm) hxw hsx (skip _ hw))
    by_contra hn
    exact no_common_host hV hm hd hc hmin hx hv hw hn hxv hxw hqx
      (hp _ (hL.subset hv)) (hp _ (hL.subset hw))
  intro v hv x hx y hy hxv hyv hxy
  have hqv := hp v (hL.subset hv)
  have hvm := mem_append_right P hv
  have hne : x ≠ y := by rintro rfl; exact not_self (hm.1 _ (mem_append_left L hx)) hxy
  by_cases hqx : q ∈ x
  · by_cases hqy : q ∈ y
    · have hle := side_count hm₀ hout hm hd hL hp hv
      have h1 : (P.toFinset.filter fun z => q ∈ z ∧ ShareTriangle v z).card ≤ 1 := by omega
      exact hne (Finset.card_le_one.mp h1 x
        (mem_filter.mpr ⟨mem_toFinset.mpr hx,hqx,share_symm hxv⟩) y
        (mem_filter.mpr ⟨mem_toFinset.mpr hy,hqy,share_symm hyv⟩))
    exact no_short_joint hV hm hd hc hmin hv hy hx hqy hqv hqx hyv (share_symm hxy) hxv cl
  by_cases hqy : q ∈ y
  · exact no_short_joint hV hm hd hc hmin hv hx hy hqx hqv hqy hxv hxy hyv cl
  exact hne (unique_port hm hvm (mem_append_left L hx) (mem_append_left L hy)
    (by rintro rfl; exact hd.disjoint hx hv) (by rintro rfl; exact hd.disjoint hy hv)
    hqv (shared_face (hm.1 _ hvm) (share_symm hxv) hqv hqx)
      (shared_face (hm.1 _ hvm) (share_symm hyv) hqv hqy))

/-! ### The inside of a narrow strip -/

/- On the inside of the boundary cycle, a site on a transition
   has already spent at least three of its incidences in the strip. -/
lemma strip_high {V : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    {u t : Cell} {p : Point} (ht : t ∈ W) (hu : u ∈ ts) (hp : p ∈ F)
    (hpu : p ∈ u) (hs : ShareTriangle t u) : 2 < (G u).card := by
  by_contra! h
  have hpt : p ∉ t := fun h' => ((hW _).mp ht).2 ⟨p,hp,h'⟩
  have hg := (hG u p).mpr ⟨hpu,t,((hW _).mp ht).1,share_symm hs,hpt⟩
  obtain ⟨_,y,hy,hyp,hyg,_⟩ := rim_edge hm hpull hcontact hG hF hu h hg
  exact ((hW _).mp ht).2 ⟨y,hy,shared_face (hm.1 _ hu) (share_symm hs) hpu hpt
    (mem_erase.mpr ⟨hyp,((hG u y).mp hyg).1⟩)⟩

lemma strip_scarce {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlen : ∀ p ∈ F, (ts.toFinset.filter fun t => p ∈ t).card ≤ 3)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    (hval : ∀ x ∈ V.erase q, ∀ u ∈ ts, x ∈ u → (∃ p ∈ F, p ∈ u) →
      (ts.toFinset.filter fun s => x ∈ s).card ≤ 5)
    {u t : Cell} {x p : Point} (ht : t ∈ W) (hu : u ∈ ts) (hp : p ∈ F)
    (hpu : p ∈ u) (hs : ShareTriangle t u) (hx : x ≠ q) (hxu : x ∈ u) :
    (W.filter fun s => x ∈ s).card ≤ 2 := by
  have hg := strip_high hm hpull hcontact hG hF hW ht hu hp hpu hs
  by_cases hxp : x = p
  · have h : W.filter (fun s => x ∈ s) = ∅ := Finset.eq_empty_of_forall_notMem (by
      intro v hv
      obtain ⟨hv,hxv⟩ := mem_filter.mp hv
      exact ((hW _).mp hv).2 ⟨p,hp,hxp ▸ hxv⟩)
    simp [h]
  obtain ⟨b,hb,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,x} : Cell).card < (G u).card from lt_of_le_of_lt Finset.card_le_two hg)
  simp only [mem_insert,mem_singleton,not_or] at hout
  obtain ⟨hbu,v,hv',huv,hbv⟩ := (hG _ _).mp hb
  have hne : u ≠ v := fun e => hbv (e ▸ hbu)
  have hsub := shared_face (hm.1 _ hu) huv hbu hbv
  have hpv := hsub (mem_erase.mpr ⟨Ne.symm hout.1,hpu⟩)
  have hxv := hsub (mem_erase.mpr ⟨Ne.symm hout.2,hxu⟩)
  obtain ⟨hl,hg'⟩ := opposite_rim hv hm hpull hcontact hG hF hlen hu hv' hne hg hp hpu hpv
  obtain ⟨_,r,hr,hrp,hrv,_⟩ := rim_edge hm hpull hcontact hG hF hv' hl hg'
  obtain ⟨_,w,hw,hvw,hpw⟩ := (hG _ _).mp hg'
  have hsub' := shared_face (hm.1 _ hv') hvw hpv hpw
  have hxw := hsub' (mem_erase.mpr ⟨hxp,hxv⟩)
  have hrw := hsub' (mem_erase.mpr ⟨hrp,((hG _ _).mp hrv).1⟩)
  let M := ts.toFinset.filter fun s => x ∈ s
  have hval' : M.card ≤ 5 := 
    hval x (mem_erase.mpr ⟨hx,(hm.1 _ hu).1 hxu⟩) u hu hxu ⟨p,hp,hpu⟩
  let S := M.filter fun s => s ∉ W
  have hit (z : Cell) (hz : z ∈ ts) (hxz : x ∈ z) (hf : ∃ a ∈ F, a ∈ z) : z ∈ S :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_toFinset.mpr hz,hxz⟩,
      fun h => ((hW _).mp h).2 hf⟩
  have h3 : 2 < S.card := Finset.two_lt_card.mpr
    ⟨u,hit _ hu hxu ⟨p,hp,hpu⟩,v,hit _ hv' hxv ⟨p,hp,hpv⟩,w,hit _ hw hxw ⟨r,hr,hrw⟩,
      hne,fun e => hpw (e ▸ hpu),fun e => hpw (e ▸ hpv)⟩
  have hdis : Disjoint S (W.filter fun s => x ∈ s) :=
    Finset.disjoint_left.mpr fun _ h k => (mem_filter.mp h).2 (mem_filter.mp k).1
  have hh : S ∪ (W.filter fun s => x ∈ s) ⊆ M := by
    refine Finset.union_subset (filter_subset _ _) ?_
    intro s hs
    obtain ⟨h,k⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_toFinset.mpr ((hW _).mp h).1,k⟩
  have h := card_le_card hh
  rw [Finset.card_union_of_disjoint hdis] at h
  omega

lemma inside_full {V : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    {t : Cell} (ht : t ∈ W) : G t = t.erase q := by
  obtain ⟨ht',hn⟩ := (hW _).mp ht
  apply eq_of_subset_of_card_le (labels_erase hpull hG t)
  rw [card_erase_of_mem (hpull _ ht'),(hm.1 _ ht').2.1]
  obtain ⟨u,hu,w,hw,hne,eu,ew⟩ := two_contacts hm hcontact ht'
  obtain ⟨p,hp,hpu⟩ := shared_omit (hm.1 _ ht') eu
  have hg := (hG _ _).mpr ⟨hp,u,hu,eu,hpu⟩
  by_contra! h
  exact hn ⟨p,(rim_edge hm hpull hcontact hG hF ht' (by omega) hg).1,hp⟩

/- A label facing outward propagates to every adjacent inner cell. -/
lemma inside_pass {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlen : ∀ p ∈ F, (ts.toFinset.filter fun t => p ∈ t).card ≤ 3)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    (hval : ∀ x ∈ V.erase q, ∀ u ∈ ts, x ∈ u → (∃ p ∈ F, p ∈ u) →
      (ts.toFinset.filter fun s => x ∈ s).card ≤ 5)
    {J : Cell → Cell} (hJ : ∀ t a, a ∈ J t ↔ a ∈ t ∧ ∃ v ∈ ts, (∃ p ∈ F, p ∈ v) ∧ ShareTriangle t v ∧ a ∉ v)
    {t u : Cell} (ht : t ∈ W) (hu : u ∈ W) (h : ShareTriangle t u) : J t ⊆ J u := by
  intro a ha
  obtain ⟨hat,v,hv',⟨p,hp,hpv⟩,htv,hav⟩ := (hJ _ _).mp ha
  obtain ⟨ht',hnt⟩ := (hW _).mp ht
  obtain ⟨hu',hnu⟩ := (hW _).mp hu
  have haq : a ≠ q := by rintro rfl; exact hav (hpull _ hv')
  have hau : a ∈ u := by
    by_contra h'
    have e := unique_port hm ht' hu' hv'
      (by rintro rfl; exact h' hat) (by rintro rfl; exact hav hat)
      hat (shared_face (hm.1 _ ht') h hat h') (shared_face (hm.1 _ ht') htv hat hav)
    exact hnu ⟨p,hp,e.symm ▸ hpv⟩
  have ha' : a ∈ G u := by
    rw [inside_full hm hpull hcontact hG hF hW hu]
    exact mem_erase.mpr ⟨haq,hau⟩
  obtain ⟨_,w,hw,huw,haw⟩ := (hG _ _).mp ha'
  refine (hJ _ _).mpr ⟨hau,w,hw,?_,huw,haw⟩
  by_contra hn
  have hw' := (hW w).mpr ⟨hw,hn⟩
  obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({q,a} : Cell).card < (t ∩ u).card from lt_of_le_of_lt Finset.card_le_two
      (show 2 < (t ∩ u).card by rw [show (t ∩ u).card = 3 from h]; decide))
  simp only [mem_insert,mem_singleton,not_or] at hout
  obtain ⟨hxt,hxu⟩ := mem_inter.mp hx
  have hxv := shared_face (hm.1 _ ht') htv hat hav (mem_erase.mpr ⟨hout.2,hxt⟩)
  have hxw := shared_face (hm.1 _ hu') huw hau haw (mem_erase.mpr ⟨hout.2,hxu⟩)
  have hle := strip_scarce hv hm hpull hcontact hG hF hlen hW hval ht hv' hp hpv htv hout.1 hxv
  exact hle.not_gt (Finset.two_lt_card.mpr
    ⟨t,mem_filter.mpr ⟨ht,hxt⟩,u,mem_filter.mpr ⟨hu,hxu⟩,
      w,mem_filter.mpr ⟨hw',hxw⟩,by rintro rfl; exact not_self (hm.1 _ ht') h,
      fun e => haw (e ▸ hat),fun e => haw (e ▸ hau)⟩)

/-! ### Ordering the inner component from a chosen contact -/

/- A single common outward label gives a cycle. Two common labels
   force a clique. In either case one can start at any contact. -/
lemma inside_order {V : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {L : List Cell} (hd : L.Nodup) (hW : ∀ t, t ∈ L.toFinset ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    {J : Cell → Cell} (hJ : ∀ t a, a ∈ J t ↔ a ∈ t ∧ ∃ v ∈ ts, (∃ p ∈ F, p ∈ v) ∧ ShareTriangle t v ∧ a ∉ v)
    (hpass : ∀ t ∈ L.toFinset, ∀ u ∈ L.toFinset, ShareTriangle t u → J t ⊆ J u)
    (hcut : ∀ B : Cell → Prop, ∀ t ∈ L.toFinset, B t → ∀ u ∈ L.toFinset, ¬ B u →
      ∃ x ∈ L.toFinset, ∃ y ∈ L.toFinset, B x ∧ ¬ B y ∧ ShareTriangle x y)
    {z r : Cell} (hz : z ∈ L) (hr : r ∈ ts) (hf : ∃ p ∈ F, p ∈ r) (hzr : ShareTriangle z r) :
    ∃ l, (z :: l).Perm L ∧ (z :: l).IsChain ShareTriangle := by
  let W := L.toFinset
  have hw (t : Cell) (ht : t ∈ W) := ((hW _).mp ht).1
  have fixed {a : Point} {x : Cell} (hx : x ∈ W) (ha : a ∈ J x) (t : Cell) (ht : t ∈ W) :
      a ∈ J t := by
    by_contra h
    obtain ⟨u,hu,v,hv,heu,hev,huv⟩ := hcut (fun u => a ∈ J u) x hx ha t ht h
    exact hev (hpass _ hu _ hv huv heu)
  have inG (t : Cell) : J t ⊆ G t := by
    intro a ha
    obtain ⟨hat,v,hv,_,htv,hav⟩ := (hJ _ _).mp ha
    exact (hG _ _).mpr ⟨hat,v,hv,htv,hav⟩
  have hz' : z ∈ W := mem_toFinset.mpr hz
  obtain ⟨a,haz,har⟩ := shared_omit (hm.1 _ (hw _ hz')) hzr
  have fa := fixed hz' ((hJ _ _).mpr ⟨haz,r,hr,hf,hzr,har⟩)
  have haq : a ≠ q := by rintro rfl; exact har (hpull _ hr)
  by_cases h : ∃ b ∈ J z, b ≠ a
  · obtain ⟨b,hb,hba⟩ := h
    have fb := fixed hz' hb
    have hbq := (mem_erase.mp (labels_erase hpull hG z (inG _ hb))).1
    refine ⟨_,(perm_cons_erase hz).symm,clique_reorder
      (perm_cons_erase hz).symm hd ?_⟩
    intro t ht u hu hne
    have sub (v : Cell) (hv : v ∈ L) : ({q,a,b} : Cell) ⊆ v := by
      have hv' := mem_toFinset.mpr hv
      exact Finset.insert_subset (hpull _ (hw _ hv')) (Finset.insert_subset
        ((hJ _ _).mp (fa _ hv')).1 (Finset.singleton_subset_iff.mpr ((hJ _ _).mp (fb _ hv')).1))
    have hl := card_le_card (Finset.subset_inter (sub _ ht) (sub _ hu))
    rw [show ({q,a,b} : Cell).card = 3 from Finset.card_eq_three.mpr
      ⟨q,a,b,Ne.symm haq,Ne.symm hbq,Ne.symm hba,rfl⟩] at hl
    have ht4 := (hm.1 _ (hw _ (mem_toFinset.mpr ht))).2.1
    have hu4 := (hm.1 _ (hw _ (mem_toFinset.mpr hu))).2.1
    unfold ShareTriangle
    by_contra he
    have he1 := eq_of_subset_of_card_le
      (show t ∩ u ⊆ t from Finset.inter_subset_left) (by omega)
    have he2 := eq_of_subset_of_card_le
      (show t ∩ u ⊆ u from Finset.inter_subset_right) (by omega)
    exact hne (he1.symm.trans he2)
  refine two_regular_order (A := ShareTriangle) (fun e => share_symm e) hd
    (fun t ht => not_self (hm.1 _ (hw _ ht))) ?_ hcut hz
  intro t ht
  have ht' := hw _ ht
  let S := (G t).erase a
  have h2 : S.card = 2 := by
    change ((G t).erase a).card = 2
    rw [card_erase_of_mem (inG _ (fa _ ht)),inside_full hm hpull hcontact hG hF hW ht,
      card_erase_of_mem (hpull _ ht'),(hm.1 _ ht').2.1]
  obtain ⟨b,c,hbc,hs⟩ := Finset.card_eq_two.mp h2
  have port (x : Point) (hx : x ∈ S) :
      x ∈ t ∧ ∃ u ∈ W, ShareTriangle t u ∧ x ∉ u ∧ t.erase x ⊆ u := by
    obtain ⟨hxa,hxg⟩ := mem_erase.mp hx
    obtain ⟨hxt,u,hu,htu,hxu⟩ := (hG _ _).mp hxg
    refine ⟨hxt,u,(hW _).mpr ⟨hu,?_⟩,htu,hxu,shared_face (hm.1 _ ht') htu hxt hxu⟩
    intro hf'
    exact h ⟨x,fixed ht ((hJ _ _).mpr ⟨hxt,u,hu,hf',htu,hxu⟩) _ hz',hxa⟩
  obtain ⟨hbt,u,hu,htu,hbu,hsub⟩ := port b (by simp [hs])
  obtain ⟨hct,v,hv,htv,hcv,_⟩ := port c (by simp [hs])
  refine ⟨u,hu,v,hv,fun e => hcv (e ▸ hsub (mem_erase.mpr ⟨Ne.symm hbc,hct⟩)),
    htu,htv,?_⟩
  intro y hy hty
  obtain ⟨x,hxt,hxy⟩ := shared_omit (hm.1 _ ht') hty
  have hx : x ∈ S := mem_erase.mpr
    ⟨by rintro rfl; exact hxy ((hJ _ _).mp (fa _ hy)).1,
      (hG _ _).mpr ⟨hxt,y,hw _ hy,hty,hxy⟩⟩
  rw [hs,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact Or.inl (unique_port hm ht' (hw _ hy) (hw _ hu)
      (by rintro rfl; exact hxy hxt) (by rintro rfl; exact hbu hxt)
      hxt (shared_face (hm.1 _ ht') hty hxt hxy) hsub)
  exact Or.inr (unique_port hm ht' (hw _ hy) (hw _ hv)
    (by rintro rfl; exact hxy hxt) (by rintro rfl; exact hcv hxt)
    hxt (shared_face (hm.1 _ ht') hty hxt hxy)
    (shared_face (hm.1 _ ht') htv hxt hcv))

/-! ### A sufficient condition in the cofacial graph -/

/- Removing a triangular cap may expose a new supporting plane.
   The sites on any such plane were already pairwise cofacial. -/
lemma cap_cofacial {V F : Cell} {q x : Point} (hv : IsVertexSet V) (h5 : 5 ≤ V.card)
    (hq : q ∈ V) (hf : F ⊆ V.erase q) (h3 : F.card ≤ 3)
    (hr : ∀ y ∈ V.erase q, ∃ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∈ region F)
    (hx : x ∈ V.erase q) :
    (((V.erase q).erase x).filter fun y => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g x = 0 ∧ g y = 0 ∧ ∀ y ∈ (V.erase q), 0 ≤ g y)) ⊆
      ((V.erase x).filter fun y => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g x = 0 ∧ g y = 0 ∧ ∀ y ∈ V, 0 ≤ g y)) := by
  intro y hy
  obtain ⟨hyy,g,hg,hgx,hgy,hgV⟩ := mem_filter.mp hy
  obtain ⟨hyx,hy⟩ := mem_erase.mp hyy
  refine mem_filter.mpr
    ⟨mem_erase.mpr ⟨hyx,(mem_erase.mp hy).2⟩,?_⟩
  by_cases h : 0 ≤ g q
  · refine ⟨g,hg,hgx,hgy,?_⟩
    intro z hz
    by_cases he : z = q
    · rwa [he]
    exact hgV _ (mem_erase.mpr ⟨he,hz⟩)
  have hn := lt_of_not_ge h
  have hfv := hf.trans (erase_subset q V)
  have mem (a : Point) (ha : a ∈ V.erase q) (he : g a = 0) : a ∈ F :=
    vertex_in_face hv hfv (mem_erase.mp ha).2
      ((ray_guard hr g hn.le (fun z hz => hgV _ (hf hz)) ha).2 hn he)
  have hcard : 4 ≤ (V.erase q).card := by rw [card_erase_of_mem hq]; omega
  have ht := (cap_vertices (q := q) (by rw [Finset.insert_erase hq]; exact hv)
    hcard hf h3 hr).1
  obtain ⟨b,hb⟩ := cell_basis ht
  have hh : ({q,x,y} : Cell).card < (insert q F).card := by
    rw [ht.2.1]
    exact lt_of_le_of_lt Finset.card_le_three (by decide)
  obtain ⟨w,hw,hout⟩ := exists_mem_notMem_of_card_lt_card hh
  simp only [mem_insert,mem_singleton,not_or] at hout
  let i : ↥(insert q F) := ⟨w,hw⟩
  have zero (z : Point) (hz : z ∈ insert q F) (hne : w ≠ z) : b.coord i z = 0 := by
    let j : ↥(insert q F) := ⟨z,hz⟩
    have he : i ≠ j := fun h => hne (congrArg Subtype.val h)
    exact (congrArg (b.coord i) (hb j)).symm.trans (b.coord_apply_ne he)
  have hq0 := zero q (mem_insert_self _ _) hout.1
  refine ⟨b.coord i,?_,zero x (mem_insert_of_mem (mem x hx hgx)) hout.2.1,
    zero y (mem_insert_of_mem (mem y hy hgy)) hout.2.2,?_⟩
  · intro he
    have hone := b.coord_apply_eq i
    rw [he] at hone
    exact zero_ne_one hone
  intro z hz
  by_cases he : z = q
  · rw [he,hq0]
  exact guard_old hb (Finset.subset_insert q F) hr hq0.le (mem_erase.mpr ⟨he,hz⟩)

/-! ### A forest criterion using parity around interior edges -/

/- The cells at a diagonal qp form a ring. In a cut of the dual,
   if we cross the cut at qpr then we cross again at qps with s ≠ r.
   Count the link incidences on one side of the cut modulo two. -/
lemma radial_mate {V t : Cell} {ts : List Cell} {p q r : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hpq : p ≠ q) (hrq : r ≠ q) (hrp : r ≠ p)
    (hn : ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (ht : t ∈ ts) (hp : p ∈ t) (hr : r ∈ t) :
    ∃ u ∈ ts, t ≠ u ∧ ShareTriangle t u ∧ p ∈ u ∧ r ∈ u := by
  have hcard : ({q,p,r} : Cell).card = 3 := Finset.card_eq_three.mpr
    ⟨q,p,r,Ne.symm hpq,Ne.symm hrq,Ne.symm hrp,rfl⟩
  obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card (s := ({q,p,r} : Cell))
    (t := t) (by rw [hcard,(hm.1 _ ht).2.1]; decide)
  simp only [mem_insert,mem_singleton,not_or] at ha'
  rcases wall_of_mesh hm t ht a ha with ⟨f,fa,hf,hf'⟩ | ⟨u,hu,hau,hu'⟩
  · exact (hn ⟨f,fun e => fa.ne' (by rw [e]; rfl),hf q (hpull _ ht) (Ne.symm ha'.1),
      hf p hp (Ne.symm ha'.2.1),hf'⟩).elim
  exact ⟨u,hu,fun e => hau (e ▸ ha),triangle_of_switch (hm.1 _ ht) ha hau hu',
    hu' p hp (Ne.symm ha'.2.1),hu' r hr (Ne.symm ha'.2.2)⟩

lemma radial_again {V t u : Cell} {ts : List Cell} {p q r : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hpq : p ≠ q) (hrq : r ≠ q) (hrp : r ≠ p)
    (hn : ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {B : Cell → Prop}
    (ht : t ∈ ts) (hp : p ∈ t) (hr : r ∈ t) (bt : B t)
    (hu : u ∈ ts) (hp' : p ∈ u) (hr' : r ∈ u) (bu : ¬ B u) :
    ∃ s, s ≠ r ∧ s ≠ q ∧ s ≠ p ∧ ∃ x ∈ ts, ∃ y ∈ ts,
      B x ∧ ¬ B y ∧ ShareTriangle x y ∧ p ∈ x ∧ p ∈ y ∧ s ∈ x ∧ s ∈ y := by
  let S := ts.toFinset.filter fun z => p ∈ z ∧ B z
  let R := (V.erase q).erase p
  let c := fun s => (S.filter fun z => s ∈ z).card
  have hz (z : Cell) : z ∈ S ↔ z ∈ ts ∧ p ∈ z ∧ B z := by simp [S]
  have hR : r ∈ R := mem_erase.mpr ⟨hrp,mem_erase.mpr ⟨hrq,(hm.1 _ ht).1 hr⟩⟩
  have ht' : t ∈ S := (hz _).mpr ⟨ht,hp,bt⟩
  have cr : c r = 1 := by
    refine Finset.card_eq_one.mpr ⟨t,?_⟩
    ext z
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨h,hzr⟩
      obtain ⟨hzt,hzp,bz⟩ := (hz z).mp h
      by_contra hne
      have hcard : ({q,p,r} : Cell).card = 3 := Finset.card_eq_three.mpr
        ⟨q,p,r,Ne.symm hpq,Ne.symm hrq,Ne.symm hrp,rfl⟩
      have hzu : z = u := no_shared_pair_twice hm hcard ht hzt hu
        (by simp [Finset.insert_subset_iff,hpull _ ht,hp,hr])
        (by simp [Finset.insert_subset_iff,hpull _ hzt,hzp,hzr])
        (by simp [Finset.insert_subset_iff,hpull _ hu,hp',hr'])
        (Ne.symm hne) (fun e => bu (e ▸ bt))
      exact bu (hzu ▸ bz)
    rintro rfl
    exact ⟨ht',hr⟩
  have hsum : ∑ s ∈ R, c s = S.card * 2 := by
    unfold c
    rw [double_count R S (fun s z => s ∈ z)]
    apply sum_const_nat
    intro z hs
    obtain ⟨hzt,hzp,_⟩ := (hz z).mp hs
    have he : R.filter (fun s => s ∈ z) = (z.erase q).erase p := by
      ext s
      simp only [R,mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,(hm.1 _ hzt).1 h.2.2⟩,h.2.2⟩⟩
    rw [he,card_erase_of_mem (mem_erase.mpr ⟨hpq,hzp⟩),
      card_erase_of_mem (hpull _ hzt),(hm.1 _ hzt).2.1]
  have hs : ∃ s ∈ R.erase r, c s = 1 := by
    by_contra! none
    have he : ∑ s ∈ R.erase r, c s = 2 * ∑ s ∈ R.erase r, c s / 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s h
      obtain ⟨hsp,h'⟩ := mem_erase.mp (mem_erase.mp h).2
      have hle : c s ≤ 2 := by
        apply two_tips hm hpq (mem_erase.mp h').1 hsp
        intro z hzs
        obtain ⟨hzt,hzp,_⟩ := (hz z).mp (mem_filter.mp hzs).1
        exact ⟨hzt,hpull _ hzt,hzp,(mem_filter.mp hzs).2⟩
      have := none s h
      omega
    have := Finset.sum_erase_add _ c hR
    omega
  obtain ⟨s,hs,hc⟩ := hs
  obtain ⟨hsr,hs'⟩ := mem_erase.mp hs
  obtain ⟨hsp,hs'⟩ := mem_erase.mp hs'
  have hsq := (mem_erase.mp hs').1
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hc
  have hx' : x ∈ S.filter fun z => s ∈ z := hx.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hxs,hsx⟩ := mem_filter.mp hx'
  obtain ⟨hxt,hxp,bx⟩ := (hz x).mp hxs
  obtain ⟨y,hy,hne,hxy,hyp,hsy⟩ := radial_mate hm hpull hpq hsq hsp hn hxt hxp hsx
  refine ⟨s,hsr,hsq,hsp,x,hxt,y,hy,bx,?_,hxy,hxp,hyp,hsx,hsy⟩
  intro by'
  have h : y ∈ S.filter fun z => s ∈ z := mem_filter.mpr ⟨(hz y).mpr ⟨hy,hyp,by'⟩,hsy⟩
  rw [hx,mem_singleton] at h
  exact hne h.symm

lemma radial_label {q p r : Point} {e t u : Cell}
    (he : e.card = 2) (hq : q ∉ e) (hqt : q ∈ t) (hqu : q ∈ u)
    (het : e ⊆ t) (heu : e ⊆ u) (htu : ShareTriangle t u)
    (hpq : p ≠ q) (hrq : r ≠ q) (hrp : r ≠ p)
    (hpt : p ∈ t) (hpu : p ∈ u) (hrt : r ∈ t) (hru : r ∈ u) : e = {p,r} := by
  have eq : e = (t ∩ u).erase q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun h => hq (h ▸ hx),mem_inter.mpr ⟨het hx,heu hx⟩⟩
    rw [card_erase_of_mem (mem_inter.mpr ⟨hqt,hqu⟩),he]
    exact le_of_eq (congrArg (fun n : ℕ => n - 1) htu)
  symm
  apply eq_of_subset_of_card_le _ (by rw [he,Finset.card_pair (Ne.symm hrp)])
  rw [eq]
  simp [Finset.insert_subset_iff,hpq,hrq,hpt,hpu,hrt,hru]

/- Delete the dual edges corresponding to a forest on interior sites.
   Any obstructing cut would cross exactly once at a leaf. -/
lemma forest_cut {V X : Cell} {ts : List Cell} {q : Point} {J : Finset Cell}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hJ : ∀ e ∈ J, e.card = 2 ∧ q ∉ e ∧ (∃ p ∈ e, p ∈ X) ∧ ∃ t ∈ ts, e ⊆ t)
    (hforest : ∀ D ⊆ J, D.Nonempty → ∃ p ∈ X, ∃ e ∈ D, p ∈ e ∧ ∀ f ∈ D, p ∈ f → e = f)
    {L : List Cell} (hne : L ≠ []) (hsub : L ⊆ ts) (hnot : ∃ t ∈ ts, t ∉ L) :
    ∃ t ∈ L, ∃ u ∈ ts, u ∉ L ∧ ShareTriangle t u ∧ ∀ e ∈ J, e ⊆ t → ¬e ⊆ u := by
  by_contra h
  let D := J.filter fun e => ∃ t ∈ L, ∃ u ∈ ts, u ∉ L ∧ ShareTriangle t u ∧ e ⊆ t ∧ e ⊆ u
  have cut (t : Cell) (ht : t ∈ L) (u : Cell) (hu : u ∈ ts) (nu : u ∉ L) (htu : ShareTriangle t u) :
      ∃ e ∈ D, e ⊆ t ∧ e ⊆ u := by
    have hf : ¬ ∀ e ∈ J, e ⊆ t → ¬e ⊆ u := fun hs => h ⟨t,ht,u,hu,nu,htu,hs⟩
    push Not at hf
    obtain ⟨e,he,het,heu⟩ := hf
    exact ⟨e,mem_filter.mpr ⟨he,t,ht,u,hu,nu,htu,het,heu⟩,het,heu⟩
  obtain ⟨v,hv,w,hw,nw,hvw⟩ := mesh_dual_cut hm hne hsub hnot
  obtain ⟨j,hj,_⟩ := cut v hv w hw nw hvw
  obtain ⟨p,hpX,e,he,hp,leaf⟩ := hforest D (filter_subset _ _) ⟨j,hj⟩
  obtain ⟨heJ,t,ht,u,hu,nu,_,het,heu⟩ := mem_filter.mp he
  obtain ⟨he2,hes,_⟩ := hJ e heJ
  have hpq := hX p hpX
  obtain ⟨r,hr,hrp⟩ : ∃ r ∈ e, r ≠ p := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < e.card by omega)
    by_cases hpa : a = p
    · exact ⟨b,hb,hpa ▸ Ne.symm hab⟩
    exact ⟨a,ha,hpa⟩
  obtain ⟨s,hsr,hsq,hsp,x,hx,y,hy,bx,ny,hxy,hpx,hpy,hsx,hsy⟩ :=
    radial_again hm hpull hpq.1 (fun eq => hes (eq ▸ hr)) hrp hpq.2 (B := fun z => z ∈ L)
      (hsub ht) (het hp) (het hr) ht hu (heu hp) (heu hr) nu
  obtain ⟨f,hf,hfx,hfy⟩ := cut x bx y hy ny hxy
  obtain ⟨hf2,hfs,_⟩ := hJ f (mem_filter.mp hf).1
  have eq := radial_label hf2 hfs (hpull _ hx) (hpull _ hy)
    hfx hfy hxy hpq.1 hsq hsp hpx hpy hsx hsy
  rw [leaf f hf (by rw [eq]; simp),eq] at hr
  simp [hrp,Ne.symm hsr] at hr

lemma forest_lost {V X : Cell} {ts : List Cell} {q : Point} {J : Finset Cell}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hJ : ∀ e ∈ J, e.card = 2 ∧ q ∉ e ∧ (∃ p ∈ e, p ∈ X) ∧ ∃ t ∈ ts, e ⊆ t)
    {t e : Cell} (ht : t ∈ ts) (he : e ∈ J) (het : e ⊆ t) :
    ∃ u ∈ ts, t ≠ u ∧ ShareTriangle t u ∧ e ⊆ u := by
  obtain ⟨he2,hqe,⟨p,hp,hpX⟩,_⟩ := hJ _ he
  obtain ⟨r,hr,hrp⟩ : ∃ r ∈ e, r ≠ p := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < e.card by omega)
    by_cases hpa : a = p
    · exact ⟨b,hb,hpa ▸ Ne.symm hab⟩
    exact ⟨a,ha,hpa⟩
  obtain ⟨hpq,hn⟩ := hX p hpX
  obtain ⟨u,hu,hne,htu,hpu,hru⟩ :=
    radial_mate hm hpull hpq (fun eq => hqe (eq ▸ hr)) hrp hn ht (het hp) (het hr)
  have heq : ({p,r} : Cell) = e := eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff,hp,hr]) (by rw [he2,Finset.card_pair (Ne.symm hrp)])
  exact ⟨u,hu,hne,htu,by rw [← heq]; simp [Finset.insert_subset_iff,hpu,hru]⟩

lemma forest_two {V X : Cell} {ts : List Cell} {q : Point} {J : Finset Cell}
    (hm : IsTetrahedralization V ts)
    (hJ : ∀ e ∈ J, e.card = 2 ∧ q ∉ e ∧ (∃ p ∈ e, p ∈ X) ∧ ∃ t ∈ ts, e ⊆ t)
    (hmatch : ∀ t ∈ ts, ∀ e ∈ J, ∀ f ∈ J, e ⊆ t → f ⊆ t → e = f)
    (hfull : ∀ t ∈ ts, ∀ e ∈ J, e ⊆ t → ∀ a ∈ e, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u) :
    let A := fun t u : Cell => ShareTriangle t u ∧ ∀ e ∈ J, e ⊆ t → ¬e ⊆ u
    ∀ t ∈ ts, ∀ v, ∃ u ∈ ts, u ≠ v ∧ A t u := by
  intro A t ht v
  by_cases he : ∃ e ∈ J, e ⊆ t
  · obtain ⟨e,he,het⟩ := he
    have he2 := (hJ _ he).1
    have side {p r : Point} (hp : p ∈ e) (hr : r ∈ e) (hpr : p ≠ r) :
        ∃ u ∈ ts, p ∉ u ∧ r ∈ u ∧ A t u := by
      obtain ⟨u,hu,htu,hpu⟩ := hfull t ht e he het p hp
      have hru := shared_face (hm.1 _ ht) htu (het hp) hpu
        (mem_erase.mpr ⟨Ne.symm hpr,het hr⟩)
      refine ⟨u,hu,hpu,hru,htu,?_⟩
      intro d hd hdt hdu
      exact hpu (hdu (hmatch t ht e he d hd het hdt ▸ hp))
    obtain ⟨p,hp,r,hr,hpr⟩ := Finset.one_lt_card.mp (show 1 < e.card by omega)
    obtain ⟨x,hx,hpx,_,hax⟩ := side hp hr hpr
    obtain ⟨y,hy,_,hpy,hay⟩ := side hr hp (Ne.symm hpr)
    by_cases hxv : x = v
    · exact ⟨y,hy,fun h => hpx ((h.trans hxv.symm) ▸ hpy),hay⟩
    exact ⟨x,hx,hxv,hax⟩
  obtain ⟨x,hx,y,hy,hne,hx',hy'⟩ := two_contacts hm hcontact ht
  by_cases hxv : x = v
  · exact ⟨y,hy,hxv ▸ Ne.symm hne,hy',fun e he' hsub _ => he ⟨e,he',hsub⟩⟩
  exact ⟨x,hx,hxv,hx',fun e he' hsub _ => he ⟨e,he',hsub⟩⟩

lemma forest_count {V X : Cell} {ts : List Cell} {q : Point} {J : Finset Cell}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hJ : ∀ e ∈ J, e.card = 2 ∧ q ∉ e ∧ (∃ p ∈ e, p ∈ X) ∧ ∃ t ∈ ts, e ⊆ t)
    (hmatch : ∀ t ∈ ts, ∀ e ∈ J, ∀ f ∈ J, e ⊆ t → f ⊆ t → e = f) :
    let R := ts.toFinset.filter fun t => ∃ e ∈ J, e ⊆ t
    J.card * 2 ≤ R.card := by
  intro R
  have hle (e : Cell) (he : e ∈ J) : 2 ≤ (R.filter fun t => e ⊆ t).card := by
    obtain ⟨t,ht,het⟩ := (hJ _ he).2.2.2
    obtain ⟨u,hu,hne,_,heu⟩ := forest_lost hm hpull hX hJ ht he het
    exact Finset.one_lt_card.mpr ⟨t,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_toFinset.mpr ht,e,he,het⟩,het⟩,u,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_toFinset.mpr hu,e,he,heu⟩,heu⟩,hne⟩
  have hhi (t : Cell) (ht : t ∈ R) : (J.filter fun e => e ⊆ t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    exact hmatch _ (mem_toFinset.mp (mem_filter.mp ht).1) e (mem_filter.mp he).1
      f (mem_filter.mp hf).1 (mem_filter.mp he).2 (mem_filter.mp hf).2
  have h := sum_le_sum hle
  rw [double_count J R (fun e t => e ⊆ t),sum_const_nat (m := 2) (fun _ _ => rfl)] at h
  have h' := h.trans (sum_le_sum hhi)
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one] at h'
  exact h'

/- A checkable criterion of unbounded size. In a pull select a forest
   with at most one cofacial site per component. Cover all but at
   most two noncofacial sites by child-to-parent edges. Each selected
   edge has two full-degree owners. No cell contains two chosen edges. Then the same tetrahedra can be ordered as a path. -/
theorem forest_path {V : Cell} {ts : List Cell} {q : Point} {J : Finset Cell}
    (hv : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization V ts)
    (hne : ts ≠ []) (hd : ts.Nodup) (hpull : ∀ z ∈ ts, q ∈ z)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    (hmatch : ∀ t ∈ ts, ∀ e ∈ J, ∀ f ∈ J, e ⊆ t → f ⊆ t → e = f) :
    let F := ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
    let X := (V.erase q) \ F
    (∀ D ⊆ J, D.Nonempty → ∃ p ∈ X, ∃ e ∈ D, p ∈ e ∧ ∀ f ∈ D, p ∈ f → e = f) →
    (∀ t ∈ ts, ∀ e ∈ J, e ⊆ t → ∀ a ∈ e, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u) →
    (∀ e ∈ J, e.card = 2 ∧ q ∉ e ∧ (∃ p ∈ e, p ∈ X) ∧ ∃ t ∈ ts, e ⊆ t) → X.card ≤ J.card + 2 →
    ∃ K : List Cell, K.Perm ts ∧ K.IsChain ShareTriangle := by
  intro F X hforest hfull hJ hk
  have hX (p : Point) (hp : p ∈ X) :
      p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y :=
    ⟨(mem_erase.mp (Finset.mem_sdiff.mp hp).1).1,
      fun h => (Finset.mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)⟩
  let A := fun t u : Cell => ShareTriangle t u ∧ ∀ e ∈ J, e ⊆ t → ¬e ⊆ u
  let W := ts.toFinset
  let R := W.filter fun t => ∃ e ∈ J, e ⊆ t
  have hmem (t : Cell) : t ∈ W ↔ t ∈ ts := mem_toFinset
  have hsym {t u : Cell} (h : A t u) : A u t :=
    ⟨share_symm h.1,fun e he heu het => h.2 e he het heu⟩
  have h2 (t : Cell) (ht : t ∈ W) (v : Cell) : ∃ u ∈ W, u ≠ v ∧ A t u := by
    obtain ⟨u,hu,hne',ha⟩ := forest_two hm hJ hmatch hfull hcontact _ ((hmem _).mp ht) v
    exact ⟨u,(hmem _).mpr hu,hne',ha⟩
  let G := fun t : Cell => t.filter fun a => ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u
  have hG (t : Cell) (a : Point) : a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u :=
    mem_filter
  let D := fun t => (G t).card - if t ∈ R then 1 else 0
  have hg3 (z : Cell) (hz : z ∈ W) : (G z).card ≤ 3 := by
    have h := card_le_card (labels_erase hpull hG z)
    rw [card_erase_of_mem (hpull _ ((hmem _).mp hz)),(hm.1 _ ((hmem _).mp hz)).2.1] at h
    exact h
  have hD (t : Cell) (ht : t ∈ W) (L : List Cell) (hl : L.Nodup)
      (h : ∀ y ∈ L, y ∈ W ∧ A t y) : L.length ≤ D t := by
    have ht' := (hmem _).mp ht
    have byL (y : Cell) (hy : y ∈ L) := And.intro ((hmem _).mp (h _ hy).1) (h _ hy).2.1
    unfold D
    split
    · rename_i hR
      obtain ⟨_,e,he,het⟩ := mem_filter.mp hR
      obtain ⟨u,hu,_,htu,heu⟩ := forest_lost hm hpull hX hJ ht' he het
      have hnu : u ∉ L := fun hu' => (h _ hu').2.2 e he het heu
      have hle := degree_labels hm hG ht' (u :: L) (List.nodup_cons.mpr ⟨hnu,hl⟩)
        (by intro y hy; rcases mem_cons.mp hy with rfl|hy; exact ⟨hu,htu⟩; exact byL y hy)
      rw [List.length_cons] at hle
      omega
    exact degree_labels hm hG ht' L hl byL
  obtain ⟨P,hs,hpd,hc,hmax⟩ := longest W A
  have hsub : P ⊆ ts := fun _ h => (hmem _).mp (hs _ h)
  have hn : P ≠ [] := by
    obtain ⟨z,hz⟩ := exists_mem_of_ne_nil _ hne
    have h := hmax [z] (by simpa using (hmem _).mpr hz) (by simp) (by simp)
    intro e
    simp [e] at h
  by_cases h : ∀ z ∈ ts, z ∈ P
  · exact ⟨P,(List.perm_ext_iff_of_nodup hpd hd).mpr (fun z => ⟨fun hz => hsub hz,h z⟩),
      hc.imp fun _ _ h => h.1⟩
  push Not at h
  obtain ⟨p,hp,x,hx,hxp,he⟩ := forest_cut hm hpull hX hJ hforest hn hsub h
  have hbr := three_branches (A := A) hsym
    (fun z hz h => not_self (hm.1 _ ((hmem _).mp hz)) h.1) h2
    (fun z hz L d f => pull_degree hm hpull ((hmem _).mp hz) L d
      (fun y hy => ⟨(hmem _).mp (f _ hy).1,(f _ hy).2.1⟩))
    D hD hs hpd hc hmax ((hmem _).mpr hx) hxp hp (hsym he)
  let B := W.filter fun z => 3 ≤ D z
  let N := W.filter fun z => (G z).card ≤ 2
  have hNR : Disjoint (B ∪ N) R := by
    apply Finset.disjoint_left.mpr
    intro z hz hr
    have hw := (mem_filter.mp hr).1
    obtain ⟨v,hv,_,hzv⟩ := h2 z hw z
    obtain ⟨w,hw',hwv,hzw⟩ := h2 z hw v
    have hd2 := hD z hw [w,v] (by simp [hwv]) (by simp [hw',hv,hzw,hzv])
    simp only [List.length_cons,List.length_nil] at hd2
    have h3 := hg3 z hw
    rcases Finset.mem_union.mp hz with hb | hn'
    · have hhi := (mem_filter.mp hb).2
      simp only [D,if_pos hr] at hhi
      omega
    have hlo := (mem_filter.mp hn').2
    simp only [D,if_pos hr] at hd2
    omega
  have hBN : Disjoint B N := by
    apply Finset.disjoint_left.mpr
    intro z hb hn'
    have hhi := (mem_filter.mp hb).2
    have hlo := (mem_filter.mp hn').2
    unfold D at hhi
    omega
  have hle := card_le_card (show B ∪ N ∪ R ⊆ W from Finset.union_subset
    (Finset.union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
  rw [Finset.card_union_of_disjoint hNR,Finset.card_union_of_disjoint hBN] at hle
  have hcW : W.card = ts.length := List.toFinset_card_of_nodup hd
  have hcR : J.card * 2 ≤ R.card := forest_count hm hpull hX hJ hmatch
  have hcN : F.card ≤ N.card := many_boundary hv hm hpull hcontact hG
  have hs' : ts.length + F.card + 4 ≤ V.card * 2 := (pull_charges hv hq hm hd hpull).2
  have hsum : X.card = V.card - 1 - F.card := by
    rw [show X = (V.erase q) \ F from rfl,Finset.card_sdiff_of_subset (filter_subset _ _),
      card_erase_of_mem hq]
  change 3 ≤ B.card at hbr
  omega

lemma extra_port {V t : Cell} {ts : List Cell} {p q a : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hn : ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (ht : t ∈ ts) (hp : p ∈ t) (ha : a ∈ t) (haq : a ≠ q) (hap : a ≠ p) :
    ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u := by
  rcases wall_of_mesh hm t ht a ha with ⟨f,fa,hf,hf'⟩ | ⟨u,hu,hau,hu'⟩
  · exact (hn ⟨f,fun e => fa.ne' (by rw [e]; rfl),hf q (hpull _ ht) (Ne.symm haq),
      hf p hp (Ne.symm hap),hf'⟩).elim
  exact ⟨u,hu,triangle_of_switch (hm.1 _ ht) ha hau hu',hau⟩

lemma inner_full {V X t : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (ht : t ∈ ts) (htX : 2 ≤ (X ∩ t).card) :
    ∀ a ∈ t, a ≠ q → ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u := by
  intro a ha haq
  obtain ⟨p,hp,r,hr,hpr⟩ := Finset.one_lt_card.mp htX
  by_cases h : a = p
  · exact extra_port hm hpull (hX _ (mem_inter.mp hr).1).2 ht
      (mem_inter.mp hr).2 ha haq (h.symm ▸ hpr)
  exact extra_port hm hpull (hX _ (mem_inter.mp hp).1).2 ht
    (mem_inter.mp hp).2 ha haq h

/- Two pairs suffice for four inner sites. The second pair may meet
   the rim if both its owners have the required contacts. -/
lemma use_two_pairs {V e f : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization V ts)
    (hne : ts ≠ []) (hd : ts.Nodup) (hpull : ∀ z ∈ ts, q ∈ z)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u) :
    let F := ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
    let X := (V.erase q) \ F
    e.card = 2 → e ⊆ X → (∃ t ∈ ts, e ⊆ t) →
    f.card = 2 → q ∉ f → (∃ p ∈ f, p ∈ X) → (∃ t ∈ ts, f ⊆ t) →
    (∀ t ∈ ts, f ⊆ t → ∀ a ∈ f, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u) →
    (∀ t ∈ ts, e ⊆ t → f ⊆ t → e = f) →
    X.card ≤ ({e,f} : Finset Cell).card + 2 →
    ∃ K : List Cell, K.Perm ts ∧ K.IsChain ShareTriangle := by
  intro F X he2 he het hf2 hqf hf hft hfull hsame hk
  have hX (p : Point) (hp : p ∈ X) :
      p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y :=
    ⟨(mem_erase.mp (Finset.mem_sdiff.mp hp).1).1,
      fun h => (Finset.mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)⟩
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < e.card by omega)
  refine forest_path (J := {e,f}) hv hq hm hne hd hpull hcontact ?_ ?_ ?_ ?_ hk
  · intro t ht a ha b hb hat hbt
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · exact hsame _ ht hat hbt
    · exact (hsame _ ht hbt hat).symm
    · rfl
  · intro D hD hn
    by_cases heD : e ∈ D
    · by_cases h : e ⊆ f
      · have heq := eq_of_subset_of_card_le h (hf2.trans he2.symm).le
        refine ⟨p,he hp,e,heD,hp,?_⟩
        intro a ha _
        have ha' := hD ha
        simp [← heq] at ha'
        exact ha'.symm
      obtain ⟨r,hr,hrf⟩ := Finset.not_subset.mp h
      refine ⟨r,he hr,e,heD,hr,?_⟩
      intro a ha hra
      rcases mem_insert.mp (hD ha) with rfl|ha'
      · rfl
      exact (hrf ((mem_singleton.mp ha') ▸ hra)).elim
    have one (a : Cell) (ha : a ∈ D) : a = f := by
      rcases mem_insert.mp (hD ha) with rfl | h
      · exact (heD ha).elim
      exact mem_singleton.mp h
    obtain ⟨a,ha⟩ := hn
    obtain ⟨r,hr,hrX⟩ := hf
    exact ⟨r,hrX,f,one _ ha ▸ ha,hr,fun y hy _ => (one _ hy).symm⟩
  · intro t ht a ha hat
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · have hle := card_le_card (Finset.subset_inter he hat)
      exact fun b hb => inner_full hm hpull hX ht (he2 ▸ hle) b (hat hb) (hX b (he hb)).1
    exact hfull t ht hat
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨he2,fun h => (hX q (he h)).1 rfl,⟨p,hp,he hp⟩,het⟩
  exact ⟨hf2,hqf,hf,hft⟩

lemma clash_inner {V X : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hblocked : ∀ e ⊆ X, e.card = 2 → (∃ t ∈ ts, e ⊆ t) →
      ∀ f : Cell, f.card = 2 → q ∉ f → (∃ p ∈ f, p ∈ X) → (∃ t ∈ ts, f ⊆ t) →
      (∀ t ∈ ts, f ⊆ t → ∀ a ∈ f, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u) →
      (∃ t ∈ ts, e ⊆ t ∧ f ⊆ t) ∧ (e = f → 4 ≤ X.card))
    {e f : Cell} (he : e ⊆ X) (he2 : e.card = 2) (het : ∃ t ∈ ts, e ⊆ t)
    (hf : f ⊆ X) (hf2 : f.card = 2) (hft : ∃ t ∈ ts, f ⊆ t) :
    (∃ t ∈ ts, e ⊆ t ∧ f ⊆ t) ∧ (e = f → 4 ≤ X.card) := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < f.card by omega)
  apply hblocked e he he2 het f hf2 (fun h => (hX _ (hf h)).1 rfl) ⟨p,hp,hf hp⟩ hft
  intro t ht hst a ha
  have hle := card_le_card (Finset.subset_inter hf hst)
  exact inner_full hm hpull hX ht (hf2 ▸ hle) a (hst ha) (hX _ (hf ha)).1

lemma tips_count {V : Cell} {ts : List Cell} {q r s : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hrq : r ≠ q) (hsq : s ≠ q) (hrs : r ≠ s) :
    ((ts.toFinset.filter fun t => r ∈ t) ∩ (ts.toFinset.filter fun t => s ∈ t)).card ≤ 2 := by
  apply two_tips hm hrq hsq (Ne.symm hrs)
  intro t ht
  obtain ⟨h1,h2⟩ := mem_inter.mp ht
  obtain ⟨h,hr⟩ := mem_filter.mp h1
  exact ⟨mem_toFinset.mp h,hpull _ (mem_toFinset.mp h),hr,(mem_filter.mp h2).2⟩

/- If two distinct interior edges cannot be used separately, four
   sites of degree at least four in twelve cells force a triple. -/
lemma force_triple {V X : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlo : ∀ p ∈ X, 4 ≤ (ts.toFinset.filter fun t => p ∈ t).card)
    (hblocked : ∀ e ⊆ X, e.card = 2 → (∃ t ∈ ts, e ⊆ t) →
      ∀ f : Cell, f.card = 2 → q ∉ f → (∃ p ∈ f, p ∈ X) → (∃ t ∈ ts, f ⊆ t) →
      (∀ t ∈ ts, f ⊆ t → ∀ a ∈ f, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u) →
      (∃ t ∈ ts, e ⊆ t ∧ f ⊆ t) ∧ (e = f → 4 ≤ X.card))
    (hsize : ts.toFinset.card ≤ 12) (hcnt : ts.toFinset.card < X.card * 4) :
    4 ≤ X.card ∧ ∃ t ∈ ts, t.erase q ⊆ X := by
  let W := ts.toFinset
  have hsum : X.card * 4 ≤ ∑ t ∈ W, (X ∩ t).card := by
    have h := sum_le_sum hlo
    rw [double_count X ts.toFinset (fun p t => p ∈ t),
      sum_const_nat (m := 4) (fun _ _ => rfl)] at h
    simpa only [Finset.filter_mem_eq_inter] using h
  have hex : ∃ t ∈ W, 1 < (X ∩ t).card := by
    by_contra! hh
    have h := hsum.trans (sum_le_sum hh)
    rw [sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one] at h
    exact hcnt.not_ge h
  obtain ⟨z,hz,hz'⟩ := hex
  obtain ⟨r,hr,s,hs,hrs⟩ := Finset.one_lt_card.mp hz'
  obtain ⟨hrX,hrz⟩ := mem_inter.mp hr
  obtain ⟨hsX,hsz⟩ := mem_inter.mp hs
  let e : Cell := {r,s}
  have he : e ⊆ X := by simp [e,Finset.insert_subset_iff,hrX,hsX]
  have he2 : e.card = 2 := Finset.card_pair hrs
  have het : ∃ t ∈ ts, e ⊆ t :=
    ⟨z,mem_toFinset.mp hz,by simp [e,Finset.insert_subset_iff,hrz,hsz]⟩
  have hc := (clash_inner hm hpull hX hblocked he he2 het he he2 het).2 rfl
  refine ⟨hc,?_⟩
  by_contra! none
  have few (t : Cell) (ht : t ∈ ts) : (X ∩ t).card ≤ 2 := by
    have he' : X ∩ t ⊆ t.erase q := fun p hp => mem_erase.mpr
      ⟨(hX _ (mem_inter.mp hp).1).1,(mem_inter.mp hp).2⟩
    by_contra! h
    have eq := eq_of_subset_of_card_le he'
      (by rw [card_erase_of_mem (hpull _ ht),(hm.1 _ ht).2.1]; exact h)
    exact none _ ht (eq ▸ Finset.inter_subset_left)
  have hle (t : Cell) (ht : t ∈ W) : (X ∩ t).card ≤ 1 + if e ⊆ t then 1 else 0 := by
    have ht' := mem_toFinset.mp ht
    by_cases h : 1 < (X ∩ t).card
    · have hf2 := le_antisymm (few t ht') h
      have hex := (clash_inner hm hpull hX hblocked he he2 het
        Finset.inter_subset_left hf2 ⟨t,ht',Finset.inter_subset_right⟩).1
      obtain ⟨u,hu,heu,htu⟩ := hex
      have eq := eq_of_subset_of_card_le (Finset.subset_inter he heu)
        ((few u hu).trans he2.ge)
      have eq' := eq_of_subset_of_card_le (Finset.subset_inter
        (show X ∩ t ⊆ X from Finset.inter_subset_left) htu) ((few u hu).trans hf2.ge)
      have hsub : e ⊆ t := (eq.trans eq'.symm) ▸ Finset.inter_subset_right
      rw [if_pos hsub,hf2]
    omega
  have h := hsum.trans (sum_le_sum hle)
  rw [Finset.sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),
    Nat.mul_one,Finset.sum_boole,Nat.cast_id] at h
  have heq : W.filter (fun t => e ⊆ t) =
      ((W.filter fun t => r ∈ t) ∩ (W.filter fun t => s ∈ t)) := by
    ext t
    simp [e,Finset.insert_subset_iff,and_assoc,and_left_comm,and_comm]
  rw [heq] at h
  have := tips_count hm hpull (hX r hrX).1 (hX s hsX).1 hrs
  unfold W at h
  omega

lemma cross_unusable {V X : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hblocked : ∀ e ⊆ X, e.card = 2 → (∃ t ∈ ts, e ⊆ t) →
      ∀ f : Cell, f.card = 2 → q ∉ f → (∃ p ∈ f, p ∈ X) → (∃ t ∈ ts, f ⊆ t) →
      (∀ t ∈ ts, f ⊆ t → ∀ a ∈ f, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u) →
      (∃ t ∈ ts, e ⊆ t ∧ f ⊆ t) ∧ (e = f → 4 ≤ X.card))
    {e f : Cell} (he : e ⊆ X) (he2 : e.card = 2) (het : ∃ t ∈ ts, e ⊆ t)
    (hf2 : f.card = 2) (hqf : q ∉ f) (hfx : ∃ p ∈ f, p ∈ X) (hft : ∃ t ∈ ts, f ⊆ t)
    (hfull : ∀ t ∈ ts, f ⊆ t → ∀ a ∈ f, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    (hdis : Disjoint e f) : False := by
  obtain ⟨t,ht,het',hft'⟩ := (hblocked e he he2 het f hf2 hqf hfx hft hfull).1
  have hs : e ∪ f ⊆ t.erase q := by
    intro a ha
    have hat := Finset.union_subset het' hft' ha
    refine mem_erase.mpr ⟨?_,hat⟩
    rcases Finset.mem_union.mp ha with h|h
    · exact (hX _ (he h)).1
    exact fun eq => hqf (eq ▸ h)
  have hle := card_le_card hs
  rw [Finset.card_union_of_disjoint hdis,he2,hf2,card_erase_of_mem (hpull _ ht),
    (hm.1 _ ht).2.1] at hle
  omega

lemma fourth_isolated {V X : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hblocked : ∀ e ⊆ X, e.card = 2 → (∃ t ∈ ts, e ⊆ t) →
      ∀ f : Cell, f.card = 2 → q ∉ f → (∃ p ∈ f, p ∈ X) → (∃ t ∈ ts, f ⊆ t) →
      (∀ t ∈ ts, f ⊆ t → ∀ a ∈ f, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u) →
      (∃ t ∈ ts, e ⊆ t ∧ f ⊆ t) ∧ (e = f → 4 ≤ X.card))
    {A : Cell} (hA : A ⊆ X) (hc : A.card = 3) (ht : ∃ t ∈ ts, A ⊆ t)
    {w : Point} (hw : w ∈ X) (hnw : w ∉ A) :
    ∀ u ∈ ts, w ∈ u → ∀ p ∈ A, p ∉ u := by
  intro u hu hwu p hp hpu
  have hpw : p ≠ w := fun eq => hnw (eq ▸ hp)
  have hf : ({p,w} : Cell) ⊆ X := by simp [Finset.insert_subset_iff,hA hp,hw]
  have hf2 : ({p,w} : Cell).card = 2 := Finset.card_pair hpw
  obtain ⟨t,ht,hat⟩ := ht
  refine cross_unusable hm hpull hX hblocked (e := A.erase p) (f := {p,w})
    ((erase_subset _ _).trans hA) (by rw [card_erase_of_mem hp,hc])
    ⟨t,ht,(erase_subset _ _).trans hat⟩ hf2 (fun h => (hX _ (hf h)).1 rfl)
    ⟨p,by simp,hA hp⟩ ⟨u,hu,by simp [Finset.insert_subset_iff,hpu,hwu]⟩ ?_ ?_
  · intro x hx hfx a ha
    have hle := card_le_card (Finset.subset_inter hf hfx)
    exact inner_full hm hpull hX hx (hf2 ▸ hle) a (hfx ha) (hX _ (hf ha)).1
  apply Finset.disjoint_left.mpr
  intro a ha h
  obtain ⟨hap,haA⟩ := mem_erase.mp ha
  simp only [mem_insert,mem_singleton] at h
  exact h.elim hap (fun e => hnw (e ▸ haA))

/- At a corner p of the inner triangle, no more than two cells
   meeting only p of its three corners remain available. -/
lemma corner_budget {V X : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlo : ∀ p ∈ X, 4 ≤ (ts.toFinset.filter fun t => p ∈ t).card)
    (hsize : ts.toFinset.card ≤ 12)
    {A : Cell} (hA : A ⊆ X) (hc : A.card = 3) {w : Point} (hw : w ∈ X)
    (hsep : ∀ u ∈ ts, w ∈ u → ∀ p ∈ A, p ∉ u)
    {p : Point} (hp : p ∈ A) :
    (ts.toFinset.filter fun z => p ∈ z ∧ Disjoint (A.erase p) z).card ≤ 2 := by
  have he : (A.erase p).card = 2 := by rw [card_erase_of_mem hp,hc]
  obtain ⟨r,s,hrs,heq⟩ := Finset.card_eq_two.mp he
  have hr : r ∈ A.erase p := heq.symm ▸ mem_insert_self _ _
  have hs : s ∈ A.erase p := by rw [heq]; simp
  obtain ⟨_,hrA⟩ := mem_erase.mp hr
  obtain ⟨_,hsA⟩ := mem_erase.mp hs
  let T := fun a => ts.toFinset.filter fun z => a ∈ z
  let C := ts.toFinset.filter fun z => p ∈ z ∧ Disjoint (A.erase p) z
  have dis : Disjoint (T r ∪ T s) (T w) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hzt,hwz⟩ := mem_filter.mp hz'
    have hh := hsep z (mem_toFinset.mp hzt) hwz
    exact (Finset.mem_union.mp hz).elim (fun h => hh r hrA (mem_filter.mp h).2)
      (fun h => hh s hsA (mem_filter.mp h).2)
  have dis' : Disjoint (T r ∪ T s ∪ T w) C := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hzt,hpz,hh⟩ := mem_filter.mp hz'
    rcases Finset.mem_union.mp hz with h | h
    · exact (Finset.mem_union.mp h).elim
        (fun h => Finset.disjoint_left.mp hh hr (mem_filter.mp h).2)
        (fun h => Finset.disjoint_left.mp hh hs (mem_filter.mp h).2)
    exact hsep z (mem_toFinset.mp hzt) (mem_filter.mp h).2 _ hp hpz
  have sub (a : Point) : T a ⊆ ts.toFinset := filter_subset _ _
  have hle := card_le_card (show T r ∪ T s ∪ T w ∪ C ⊆ ts.toFinset from
    Finset.union_subset (Finset.union_subset (Finset.union_subset (sub r) (sub s)) (sub w))
      (filter_subset _ _))
  rw [Finset.card_union_of_disjoint dis',Finset.card_union_of_disjoint dis] at hle
  have hi : (T r ∩ T s).card ≤ 2 := tips_count hm hpull (hX _ (hA hrA)).1 (hX _ (hA hsA)).1 hrs
  have hu := Finset.card_union_add_card_inter (T r) (T s)
  have hr4 : 4 ≤ (T r).card := hlo _ (hA hrA)
  have hs4 : 4 ≤ (T s).card := hlo _ (hA hsA)
  have hw4 : 4 ≤ (T w).card := hlo _ hw
  change C.card ≤ 2
  omega

/- A cell through p leaving the star of a triangle omits p on
   its outgoing side. It must also meet an owner of two corners,
   since it has two different neighbors retaining p. -/
lemma tight_corner {V X : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ z ∈ ts, q ∈ z)
    (hX : ∀ p ∈ X, p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlo : ∀ p ∈ X, 4 ≤ (ts.toFinset.filter fun t => p ∈ t).card)
    (hblocked : ∀ e ⊆ X, e.card = 2 → (∃ t ∈ ts, e ⊆ t) →
      ∀ f : Cell, f.card = 2 → q ∉ f → (∃ p ∈ f, p ∈ X) → (∃ t ∈ ts, f ⊆ t) →
      (∀ t ∈ ts, f ⊆ t → ∀ a ∈ f, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u) →
      (∃ t ∈ ts, e ⊆ t ∧ f ⊆ t) ∧ (e = f → 4 ≤ X.card))
    (hsize : ts.toFinset.card ≤ 12)
    {A : Cell} (hA : A ⊆ X) (hc : A.card = 3) (hAt : ∃ t ∈ ts, A ⊆ t)
    {w : Point} (hw : w ∈ X) (hnw : w ∉ A) : False := by
  have hsep := fourth_isolated hm hpull hX hblocked hA hc hAt hw hnw
  obtain ⟨t,ht,hat⟩ := hAt
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (ts.toFinset.filter fun t => w ∈ t).card by
    have := hlo _ hw
    omega)
  obtain ⟨hvs,hwv⟩ := mem_filter.mp hv
  have hv' := mem_toFinset.mp hvs
  let B := fun x : Cell => ∃ p ∈ A, p ∈ x
  have bt : B t := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
    exact ⟨p,hp,hat hp⟩
  have nv : ¬ B v := by
    rintro ⟨p,hp,hpv⟩
    exact hsep v hv' hwv p hp hpv
  obtain ⟨x,hx,z,hz,⟨p,hp,hpx⟩,nz,hxz,_⟩ := star_cut hm B ht hv' bt nv
    (subset_convexHull ℝ _ (hpull _ ht)) (subset_convexHull ℝ _ (hpull _ hv'))
  have hpz : p ∉ z := fun h => nz ⟨p,hp,h⟩
  have hdis : Disjoint (A.erase p) x := by
    apply Finset.disjoint_left.mpr
    intro a ha hax
    obtain ⟨hap,ha⟩ := mem_erase.mp ha
    exact nz ⟨a,ha,shared_face (hm.1 _ hx) hxz hpx hpz (mem_erase.mpr ⟨hap,hax⟩)⟩
  have hn := hX p (hA hp)
  have htwo := corner_budget hm hpull hX hlo hsize hA hc hw hsep hp
  have hpair : ((x.erase q).erase p).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hn.1,hpx⟩),
      card_erase_of_mem (hpull _ hx),(hm.1 _ hx).2.1]
  obtain ⟨r,s,hrs,he⟩ := Finset.card_eq_two.mp hpair
  have port (a : Point) (ha : a ∈ (x.erase q).erase p) :
      ∃ u ∈ ts, ShareTriangle x u ∧ a ∉ u ∧ p ∈ u := by
    obtain ⟨hap,hax⟩ := mem_erase.mp ha
    obtain ⟨haq,hax⟩ := mem_erase.mp hax
    obtain ⟨u,hu,hxu,hau⟩ := extra_port hm hpull hn.2 hx hpx hax haq hap
    exact ⟨u,hu,hxu,hau,shared_face (hm.1 _ hx) hxu hax hau (mem_erase.mpr ⟨Ne.symm hap,hpx⟩)⟩
  have hr : r ∈ (x.erase q).erase p := by rw [he]; simp
  have hs : s ∈ (x.erase q).erase p := by rw [he]; simp
  obtain ⟨b,hb,hxb,hrb,hpb⟩ := port _ hr
  obtain ⟨c,hc',hxc,hsc,hpc⟩ := port _ hs
  have hrx := (mem_erase.mp (mem_erase.mp hr).2).2
  have hsx := (mem_erase.mp (mem_erase.mp hs).2).2
  have hbc : b ≠ c := fun e => hsc (e ▸ shared_face (hm.1 _ hx) hxb hrx hrb
    (mem_erase.mpr ⟨Ne.symm hrs,hsx⟩))
  have hex : ∃ y ∈ ts, ShareTriangle x y ∧ p ∈ y ∧ ¬ Disjoint (A.erase p) y := by
    by_contra! hh
    apply htwo.not_gt
    exact Finset.two_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_toFinset.mpr hx,hpx,hdis⟩,
      b,mem_filter.mpr ⟨mem_toFinset.mpr hb,hpb,hh b hb hxb hpb⟩,
      c,mem_filter.mpr ⟨mem_toFinset.mpr hc',hpc,hh c hc' hxc hpc⟩,
      fun e => hrb (e ▸ hrx),fun e => hsc (e ▸ hsx),hbc⟩
  obtain ⟨y,hy,hxy,hpy,hother⟩ := hex
  obtain ⟨d,hd,hdy⟩ := Finset.not_disjoint_iff.mp hother
  obtain ⟨hdp,hda⟩ := mem_erase.mp hd
  have hty : 2 ≤ (X ∩ y).card := Finset.one_lt_card.mpr ⟨d,mem_inter.mpr ⟨hA hda,hdy⟩,
    p,mem_inter.mpr ⟨hA hp,hpy⟩,hdp⟩
  obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({q,p} : Cell).card < (x ∩ y).card from lt_of_le_of_lt Finset.card_le_two
      (show 2 < (x ∩ y).card by rw [show (x ∩ y).card = 3 from hxy]; decide))
  obtain ⟨hax,hay⟩ := mem_inter.mp ha
  simp only [mem_insert,mem_singleton,not_or] at ha'
  have hf2 : ({p,a} : Cell).card = 2 := Finset.card_pair (Ne.symm ha'.2)
  refine cross_unusable hm hpull hX hblocked (e := A.erase p) (f := {p,a})
    ((erase_subset _ _).trans hA) (by rw [card_erase_of_mem hp,hc])
    ⟨t,ht,(erase_subset _ _).trans hat⟩ hf2 (by simp [Ne.symm hn.1,Ne.symm ha'.1])
    ⟨p,by simp,hA hp⟩ ⟨x,hx,by simp [Finset.insert_subset_iff,hpx,hax]⟩ ?_ ?_
  · intro j hj hfj i hi
    have hiq : i ≠ q := by rintro rfl; simp [Ne.symm hn.1,Ne.symm ha'.1] at hi
    by_cases ej : x = j
    · have hix := ej.symm ▸ hfj hi
      subst j
      by_cases e : i = p
      · exact ⟨z,hz,hxz,e.symm ▸ hpz⟩
      exact extra_port hm hpull hn.2 hx hpx hix hiq e
    have hxy' : x ≠ y := by rintro rfl; exact not_self (hm.1 _ hx) hxy
    have hcard : ({q,p,a} : Cell).card = 3 := Finset.card_eq_three.mpr
      ⟨q,p,a,Ne.symm hn.1,Ne.symm ha'.1,Ne.symm ha'.2,rfl⟩
    have ejy := no_shared_pair_twice hm hcard hx hj hy
      (by simp [Finset.insert_subset_iff,hpull _ hx,hpx,hax])
      (Finset.insert_subset (hpull _ hj) hfj)
      (by simp [Finset.insert_subset_iff,hpull _ hy,hpy,hay]) ej hxy'
    subst j
    exact inner_full hm hpull hX hy hty i (hfj hi) hiq
  exact Disjoint.mono_right (show ({p,a} : Cell) ⊆ x by simp [Finset.insert_subset_iff,hpx,hax]) hdis

theorem four_inside {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hq : q ∈ V) (hm : IsTetrahedralization V ts)
    (hne : ts ≠ []) (hd : ts.Nodup) (hpull : ∀ z ∈ ts, q ∈ z)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    (h4 : ∀ z ∈ V, 4 ≤ ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a)).card) :
    let F := ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
    let X := (V.erase q) \ F
    X.card ≤ 4 → ts.length ≤ 12 → ts.length < X.card * 4 →
    ∃ K : List Cell, K.Perm ts ∧ K.IsChain ShareTriangle := by
  intro F X hk hsize hcnt
  have hX (p : Point) (hp : p ∈ X) :
      p ≠ q ∧ ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y :=
    ⟨(mem_erase.mp (Finset.mem_sdiff.mp hp).1).1,
      fun h => (Finset.mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)⟩
  have hlo (p : Point) (hp : p ∈ X) : 4 ≤ (ts.toFinset.filter fun t => p ∈ t).card := by
    have hp' := (Finset.mem_sdiff.mp hp).1
    have h := one_degree hv hm hpull hp'
    rw [if_neg (hX p hp).2,Nat.add_zero] at h
    exact (h4 _ (mem_erase.mp hp').2).trans h
  by_contra hbad
  have hblocked : ∀ e ⊆ X, e.card = 2 → (∃ t ∈ ts, e ⊆ t) →
      ∀ f : Cell, f.card = 2 → q ∉ f → (∃ p ∈ f, p ∈ X) → (∃ t ∈ ts, f ⊆ t) →
      (∀ t ∈ ts, f ⊆ t → ∀ a ∈ f, ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u) →
      (∃ t ∈ ts, e ⊆ t ∧ f ⊆ t) ∧ (e = f → 4 ≤ X.card) := by
    intro e he he2 het f hf2 hqf hf hft hport
    have h := use_two_pairs (e := e) (f := f) hv hq hm hne hd hpull hcontact he2 he het
      hf2 hqf hf hft hport
    by_cases eq : e = f
    · subst f
      obtain ⟨t,ht,hsub⟩ := het
      refine ⟨⟨t,ht,hsub,hsub⟩,?_⟩
      intro _
      by_contra! hlt
      apply hbad
      apply h (fun _ _ _ _ => rfl)
      change X.card ≤ ({e,e} : Finset Cell).card + 2
      simp
      omega
    refine ⟨?_,fun heq => (eq heq).elim⟩
    by_contra! none
    apply hbad
    apply h (fun t ht het hft => (none t ht het hft).elim)
    change X.card ≤ ({e,f} : Finset Cell).card + 2
    rw [Finset.card_pair eq]
    exact hk
  rw [← List.toFinset_card_of_nodup hd] at hsize hcnt
  obtain ⟨h,t,ht,hsub⟩ := force_triple hm hpull hX hlo hblocked hsize hcnt
  have hc : (t.erase q).card = 3 := by
    rw [card_erase_of_mem (hpull _ ht),(hm.1 _ ht).2.1]
  obtain ⟨w,hw,hnw⟩ := exists_mem_notMem_of_card_lt_card
    (show (t.erase q).card < X.card by omega)
  exact tight_corner hm hpull hX hlo hblocked hsize hsub hc
    ⟨t,ht,erase_subset q t⟩ hw hnw

/-! ### Full contacts in a pulling -/

lemma full_contacts {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts)
    (hpull : ∀ t ∈ ts, q ∈ t)
    (hval : ∀ p ∈ V.erase q, 3 ≤ (ts.toFinset.filter fun t => p ∈ t).card) :
    ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u := by
  intro t ht
  have hex (p : Point) (hp : p ∈ t) (hpq : p ≠ q) : ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u := by
    have hpm := (hm.1 _ ht).1 hp
    obtain ⟨v,hv',hnt⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (show 1 < 3 by decide)
      (hval p (mem_erase.mpr ⟨hpq,hpm⟩))) t
    obtain ⟨hv',hpv⟩ := mem_filter.mp hv'
    obtain ⟨w,_,u,hu,e,_,hwu,_,hpu⟩ :=
      star_cut hm (fun z => z = t) ht (mem_toFinset.mp hv') rfl hnt
        (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hpv)
    exact ⟨u,hu,e ▸ hwu,vertex_in_face hv (hm.1 _ hu).1 hpm hpu⟩
  intro p hp
  by_cases h : p = q
  · obtain ⟨x,hx,hxq⟩ := Finset.exists_mem_ne (s := t) (by rw [(hm.1 _ ht).2.1]; decide) q
    obtain ⟨u,hu,htu,_⟩ := hex _ hx hxq
    exact ⟨u,hu,htu,h.symm ▸ hpull _ hu⟩
  exact hex p hp h

/- The obstruction is shared with a second neighbor, even for an
   arbitrary mesh with a path and several fixed omissions. -/
theorem blocking_neighbor {V : Cell} {P L : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length) :
    ∀ v ∈ L, ∀ t ∈ P, ShareTriangle v t → ∃ w ∈ P ++ L, ShareTriangle v w ∧ t ≠ w ∧
      let J := v ∩ (t ∩ w)
      J.card = 2 ∧
      (region J ∩ region ((v ∪ t) \ J)).Nonempty ∧
      (¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p) := by
  intro v hv t ht hs
  have hvm := mem_append_right P hv
  obtain ⟨q,hqv,hqt⟩ := shared_omit (hm.1 _ hvm) hs
  obtain ⟨w,hw,hqw,hvw,_,b,hb,hpos,i,_,e⟩ :=
    blocked_face hV hm hd hc ht hv (share_symm hs) hqt hqv hmin
  let J := (v ∩ w).erase q
  have hsub : J ⊆ v ∩ t := by
    intro p hp
    obtain ⟨hpq,hp'⟩ := mem_erase.mp hp
    have hpv := (mem_inter.mp hp').1
    exact mem_inter.mpr ⟨hpv,shared_face (hm.1 _ hvm) hs hqv hqt
      (mem_erase.mpr ⟨hpq,hpv⟩)⟩
  refine ⟨w,hw,hvw,fun e => hqt (e.symm ▸ hqw),?_⟩
  have hJ : v ∩ (t ∩ w) = J := by
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨hav,haw⟩ := mem_inter.mp ha
      obtain ⟨hat,haw⟩ := mem_inter.mp haw
      exact mem_erase.mpr ⟨by rintro rfl; exact hqt hat,mem_inter.mpr ⟨hav,haw⟩⟩
    intro a ha
    obtain ⟨hav,hat⟩ := mem_inter.mp (hsub ha)
    exact mem_inter.mpr ⟨hav,mem_inter.mpr
      ⟨hat,(mem_inter.mp (mem_erase.mp ha).2).2⟩⟩
  dsimp only
  rw [hJ]
  refine ⟨?_,?_,obstruction_internal hm (mem_append_left _ ht) hvm hw hvw
    hqv rfl hb hpos⟩
  · unfold J
    rw [card_erase_of_mem (mem_inter.mpr ⟨hqv,hqw⟩),show (v ∩ w).card = 3 from hvw]
  · have he : v ∪ t = insert q t := by
      rw [e,Finset.insert_union,Finset.union_eq_right.mpr (erase_subset _ _)]
    rw [he]
    exact sign_intersection hb hqt hpos

/- Work in the two barycentric coordinates transverse to an edge J of v.
   A neighbor t omits j but contains i. If j is on the nonpositive
   side of every support of t through J, the whole remaining link is
   on the nonpositive side of the i-coordinate of v. -/
lemma transverse_coordinate {V v t J r : Cell} {M : List Cell}
    (hm : IsTetrahedralization V M) (hv : v ∈ M) (ht : t ∈ M) (hr : r ∈ M)
    (hvt : ShareTriangle v t) (hJ : J ⊆ v ∩ t) (hR : J ⊆ r)
    {b : AffineBasis v ℝ Point} (hb : ∀ i, b i = i.val)
    {i j : v} (hij : i ≠ j) (hi : i.val ∉ J) (hj : j.val ∉ t)
    (hface : ∀ p ∈ v, p ≠ i.val → p ≠ j.val → p ∈ J)
    (hside : ∀ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p) → (∀ p ∈ J, f p = 0) →
      f j.val ≤ 0) {z : Point} (hz : z ∈ r) (hzv : z ∉ v) : b.coord i z ≤ 0 := by
  have hvr : v ≠ r := by rintro rfl; exact hzv hz
  obtain ⟨f,hfv,hfr⟩ := exact_separator (hm.1 _ hv) (hm.1 _ hr) (hm.2.2 _ hv _ hr hvr)
  have hfz : f z < 0 := lt_of_le_of_ne (hfr _ hz).1 (fun e => hzv ((hfr _ hz).2 e))
  have hf (p : Point) (hp : p ∈ J) : f p = 0 :=
    le_antisymm (hfr _ (hR hp)).1 (hfv _ (mem_inter.mp (hJ hp)).1).1
  rw [side_formula hb f hij (fun p hp x y => hf p (hface p hp x y)) z] at hfz
  by_contra! hpos
  have hneg : b.coord j z < 0 := by
    by_contra! hge
    exact hfz.not_ge (add_nonneg (mul_nonneg (hfv _ i.property).1 hpos.le)
      (mul_nonneg (hfv _ j.property).1 hge))
  have hit := shared_face (hm.1 _ hv) hvt j.property hj
    (mem_erase.mpr ⟨fun e => hij (Subtype.ext e),i.property⟩)
  suffices h : ∃ g : Point →ᵃ[ℝ] ℝ, 0 < g i.val ∧ (∀ p ∈ t, 0 ≤ g p) ∧
      (∀ p ∈ J, g p = 0) ∧ g z ≤ 0 by
    obtain ⟨g,hgi,hgt,hgJ,hgz⟩ := h
    rw [side_formula hb g hij (fun p hp x y => hgJ p (hface p hp x y)) z] at hgz
    exact hgz.not_gt (add_pos_of_pos_of_nonneg (mul_pos hgi hpos)
      (mul_nonneg_of_nonpos_of_nonpos (hside g hgt hgJ) hneg.le))
  by_cases he : t = r
  · subst r
    obtain ⟨c,hc⟩ := cell_basis (hm.1 _ ht)
    let k : t := ⟨i.val,hit⟩
    have ez (p : Point) (hp : p ∈ t) (hne : p ≠ i.val) : c.coord k p = 0 := by
      let l : t := ⟨p,hp⟩
      have hkl : k ≠ l := fun e => hne (congrArg Subtype.val e.symm)
      have h := c.coord_apply_ne hkl
      rw [hc] at h
      exact h
    refine ⟨c.coord k,?_,fun p hp => (cell_coords hc).mp (subset_convexHull ℝ _ hp) k,
      fun p hp => ez _ (mem_inter.mp (hJ hp)).2 (by rintro rfl; exact hi hp),
      (ez z hz (by rintro rfl; exact hzv i.property)).le⟩
    have h := c.coord_apply_eq k
    rw [hc] at h
    change 0 < c.coord k k.val
    rw [h]
    exact zero_lt_one
  obtain ⟨g,hgt,hgr⟩ := exact_separator (hm.1 _ ht) (hm.1 _ hr) (hm.2.2 _ ht _ hr he)
  refine ⟨g,lt_of_le_of_ne (hgt _ hit).1 ?_,fun p hp => (hgt _ hp).1,
    fun p hp => le_antisymm (hgr _ (hR hp)).1 (hgt _ (mem_inter.mp (hJ hp)).2).1,
    (hgr _ hz).1⟩
  intro e
  apply he
  refine unique_port hm hv ht hr (by rintro rfl; exact hj j.property) hvr j.property
    (shared_face (hm.1 _ hv) hvt j.property hj) ?_
  intro p hp
  obtain ⟨hpj,hpv⟩ := mem_erase.mp hp
  by_cases hpi : p = i.val
  · rw [hpi]; exact (hgt _ hit).2 e.symm
  exact hR (hface p hpv hpi hpj)

/- If both neighbors of v at J point across J, every triangle on
   the two remaining vertices of v and a further link vertex meets J.
   This concerns the full star, which can be arbitrarily long. -/
theorem link_crossing {V v t u J : Cell} {M : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V M)
    (hv : v ∈ M) (ht : t ∈ M) (hu : u ∈ M) (hne : t ≠ u)
    (hvt : ShareTriangle v t) (hvu : ShareTriangle v u)
    (hJ : J ⊆ v ∩ (t ∩ u)) (h2 : J.card = 2)
    (hT : ∀ y ∈ v, y ∉ t → ∀ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ t, 0 ≤ f p) →
      (∀ p ∈ J, f p = 0) → f y ≤ 0)
    (hU : ∀ y ∈ v, y ∉ u → ∀ f : Point →ᵃ[ℝ] ℝ, (∀ p ∈ u, 0 ≤ f p) →
      (∀ p ∈ J, f p = 0) → f y ≤ 0) :
    ∀ r ∈ M, J ⊆ r → ∀ z ∈ r, z ∉ v →
      (region J ∩ region (insert z (v \ J))).Nonempty := by
  intro r hr hR z hz hzv
  have h₁ := hm.1 _ hv
  obtain ⟨x,hx,hxu⟩ := shared_omit h₁ hvu
  obtain ⟨y,hy,hyt⟩ := shared_omit h₁ hvt
  have hxy : x ≠ y := by
    intro e
    subst y
    exact hne (unique_port hm hv ht hu (by rintro rfl; exact hyt hx)
      (by rintro rfl; exact hxu hx) hx (shared_face h₁ hvt hx hyt) (shared_face h₁ hvu hx hxu))
  have hJV : J ⊆ v := fun _ h => (mem_inter.mp (hJ h)).1
  have hJT : J ⊆ t := fun _ h => (mem_inter.mp (mem_inter.mp (hJ h)).2).1
  have hJU : J ⊆ u := fun _ h => (mem_inter.mp (mem_inter.mp (hJ h)).2).2
  have hxJ : x ∉ J := fun h => hxu (hJU h)
  have hyJ : y ∉ J := fun h => hyt (hJT h)
  have hpair : v \ J = {x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · exact Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hx,hxJ⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hy,hyJ⟩))
    rw [Finset.card_pair hxy,Finset.card_sdiff_of_subset hJV,h₁.2.1,h2]
  have he (p : Point) (hp : p ∈ v) (hpx : p ≠ x) (hpy : p ≠ y) : p ∈ J := by
    by_contra h
    have h' : p ∈ v \ J := Finset.mem_sdiff.mpr ⟨hp,h⟩
    rw [hpair,mem_insert,mem_singleton] at h'
    exact h'.elim hpx hpy
  obtain ⟨b,hb⟩ := cell_basis h₁
  let i : v := ⟨x,hx⟩
  let j : v := ⟨y,hy⟩
  have hij : i ≠ j := fun eq => hxy (congrArg Subtype.val eq)
  have hix := transverse_coordinate hm hv ht hr hvt (Finset.subset_inter hJV hJT) hR
    hb hij hxJ hyt he (hT y hy hyt) hz hzv
  have hjy := transverse_coordinate hm hv hu hr hvu (Finset.subset_inter hJV hJU) hR
    hb (Ne.symm hij) hyJ hxu (fun p hp a c => he p hp c a) (hU x hx hxu) hz hzv
  have hzV := (hm.1 _ hr).1 hz
  have hneg : ¬ ∀ k, 0 ≤ b.coord k z :=
    fun h => hzv (vertex_in_face hV h₁.1 hzV ((cell_coords hb).mpr h))
  push Not at hneg
  obtain ⟨l,hl⟩ := hneg
  have hpos (k : v) (hki : k ≠ i) (hkj : k ≠ j) : 0 < b.coord k z := by
    by_cases hli : l = i
    · subst l
      exact two_positive hV hzV h₁ hzv hb hl hjy (Ne.symm hij) k hki hkj
    by_cases hlj : l = j
    · subst l
      exact two_positive hV hzV h₁ hzv hb hl hix hij k hkj hki
    exact (hjy.not_gt (two_positive hV hzV h₁ hzv hb hl hix (Ne.symm hli)
      j (Ne.symm hlj) (Ne.symm hij))).elim
  have heq : insert z (v \ J) = (insert z v) \ J := by
    ext y
    by_cases hyz : y = z
    · subst y; simp [show z ∉ J from fun h => hzv (hJV h)]
    simp [hyz]
  rw [heq]
  apply sign_intersection hb hzv
  intro p
  constructor
  · intro hp
    let k : v := ⟨p,hJV hp⟩
    exact ⟨k,hpos k (fun e => hxJ ((show p = x from congrArg Subtype.val e) ▸ hp))
      (fun e => hyJ ((show p = y from congrArg Subtype.val e) ▸ hp)),rfl⟩
  rintro ⟨k,hk,rfl⟩
  exact he _ k.property (fun e => hix.not_gt ((show k = i from Subtype.ext e) ▸ hk))
    (fun e => hjy.not_gt ((show k = j from Subtype.ext e) ▸ hk))

/- All remaining link vertices have the same crossing property.
   This does not require a pulling or a bound on the length of the link. -/
theorem isolated_link {V v : Cell} {P L : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (hvm : v ∈ L) (hiso : ∀ w ∈ L, ¬ ShareTriangle v w)
    (hn : (P.toFinset.filter fun t => ShareTriangle v t).card = 2) :
    ∃ J ⊆ v, J.card = 2 ∧
      (¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p) ∧
      (∀ t ∈ P, ShareTriangle v t → J ⊆ t) ∧
      ∀ r ∈ P, J ⊆ r → ∀ z ∈ r, z ∉ v → (region J ∩ region (insert z (v \ J))).Nonempty := by
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hn
  have hmemb (t : Cell) : (t ∈ P ∧ ShareTriangle v t) ↔ t = a ∨ t = b := by
    have h := Finset.ext_iff.mp he t
    simpa only [mem_filter,mem_toFinset,mem_insert,
      mem_singleton] using h
  have ha := (hmemb a).mpr (.inl rfl)
  have hb := (hmemb b).mpr (.inr rfl)
  have hv : v ∈ P ++ L := mem_append_right _ hvm
  let J := v ∩ (a ∩ b)
  have common (t : Cell) (ht : t ∈ P) (hs : ShareTriangle v t) : J ⊆ t := by
    intro p hp
    have h := mem_inter.mp (mem_inter.mp hp).2
    rcases (hmemb t).mp ⟨ht,hs⟩ with rfl | rfl
    · exact h.1
    exact h.2
  have asPair (t : Cell) (ht : t ∈ P) (hs : ShareTriangle v t)
      (w : Cell) (hw : w ∈ P ++ L) (hvw : ShareTriangle v w) (htw : t ≠ w) :
      J = v ∩ (t ∩ w) := by
    have hw' : w ∈ P := (mem_append.mp hw).resolve_right (by
      intro h
      exact hiso w h hvw)
    have H : a ∩ b = t ∩ w := by
      rcases (hmemb t).mp ⟨ht,hs⟩ with rfl | rfl <;>
        rcases (hmemb w).mp ⟨hw',hvw⟩ with rfl | rfl
      · exact (htw rfl).elim
      · rfl
      · exact Finset.inter_comm _ _
      exact (htw rfl).elim
    unfold J
    rw [H]
  obtain ⟨w,hw,hvw,haw,hJ⟩ :=
    blocking_neighbor hV hm hd hc hmin v hvm a ha.1 ha.2
  dsimp only at hJ
  rw [← asPair a ha.1 ha.2 w hw hvw haw] at hJ
  have side (t : Cell) (ht : t ∈ P) (hs : ShareTriangle v t)
      (y : Point) (hy : y ∈ v) (hyt : y ∉ t)
      (f : Point →ᵃ[ℝ] ℝ) (hf : ∀ p ∈ t, 0 ≤ f p) (hz : ∀ p ∈ J, f p = 0) : f y ≤ 0 := by
    obtain ⟨s,hsm,hys,hvs,_,c,hc',hpos,_⟩ :=
      blocked_face hV hm hd hc ht hvm (share_symm hs) hyt hy hmin
    rw [asPair t ht hs s hsm hvs (by rintro rfl; exact hyt hys)] at hz
    refine (side_bound hc' f hf ?_).1
    intro i hi
    obtain ⟨_,hh⟩ := mem_erase.mp ((hpos _).mpr ⟨i,hi,rfl⟩)
    obtain ⟨hiv,his⟩ := mem_inter.mp hh
    exact hz _ (mem_inter.mpr ⟨hiv,mem_inter.mpr ⟨i.property,his⟩⟩)
  refine ⟨J,Finset.inter_subset_left,hJ.1,hJ.2.2,common,?_⟩
  intro r hr
  exact link_crossing hV hm hv (mem_append_left _ ha.1) (mem_append_left _ hb.1)
    hab ha.2 hb.2 (Finset.Subset.refl _) hJ.1 (side a ha.1 ha.2) (side b hb.1 hb.2)
    r (mem_append_left _ hr)

/-! ### An obstructed link in each component, with any number of omitted cones -/

/- At a cone on cofacial sites the obstruction across its base has a
   reciprocal obstruction whenever it leads to a visited cell. Indeed
   the latter's obstructing edge cannot use the apex. In particular
   this works with three contacts and with neighboring omissions. -/
theorem reciprocal_link {V v t w : Cell} {q : Point} {P L : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (hv : v ∈ L) (hqv : q ∈ v) (he : v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)))
    (ht : t ∈ P) (hw : w ∈ P) (hvt : ShareTriangle v t) (hvw : ShareTriangle v w)
    (hqw : q ∈ w) (hqt : q ∉ t)
    {b : AffineBasis t ℝ Point} (hb : ∀ i, b i = i.val)
    (hpos : ∀ p, p ∈ (v ∩ w).erase q ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) :
    ∃ J ⊆ v.erase q, J.card = 2 ∧
      (¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p) ∧
      ∀ r ∈ P ++ L, J ⊆ r → ∀ z ∈ r, z ∉ v →
        (region J ∩ region (insert z (v \ J))).Nonempty := by
  have hvm := mem_append_right P hv
  have htm := mem_append_left L ht
  have hwm := mem_append_left L hw
  have htV := hm.1 _ hvm
  let J := (v ∩ w).erase q
  have h2 : J.card = 2 := by
    rw [card_erase_of_mem (mem_inter.mpr ⟨hqv,hqw⟩), show (v ∩ w).card = 3 from hvw]
  have hsub : J ⊆ v.erase q := by
    intro p hp
    obtain ⟨hne,h⟩ := mem_erase.mp hp
    exact mem_erase.mpr ⟨hne,(mem_inter.mp h).1⟩
  have hbase := shared_face htV hvt hqv hqt
  refine ⟨J,hsub,h2,obstruction_internal hm htm hvm hwm hvw hqv rfl hb hpos,?_⟩
  refine link_crossing hV hm hvm htm hwm (fun e => hqt (e.symm ▸ hqw))
    hvt hvw ?_ h2 ?_ ?_
  · intro p hp
    obtain ⟨hpv,hpw⟩ := mem_inter.mp (mem_erase.mp hp).2
    exact mem_inter.mpr ⟨hpv,mem_inter.mpr ⟨hbase (hsub hp),hpw⟩⟩
  · intro y hy hyt f hf hz
    have hyq : y = q := by
      by_contra h
      exact hyt (hbase (mem_erase.mpr ⟨h,hy⟩))
    subst y
    exact (side_bound hb f hf (fun i hi => hz _ ((hpos _).mpr ⟨i,hi,rfl⟩))).1
  intro y hy hyw f hf hz
  obtain ⟨s,hsm,hys,hvs,_,d,hd',hplus,_⟩ :=
    blocked_face hV hm hd hc hw hv (share_symm hvw) hyw hy hmin
  have hqs : q ∉ s := by
    intro hqs
    let K := (v ∩ s).erase y
    have hn := obstruction_internal hm hwm hvm hsm hvs hy rfl hd' hplus
    have hK : K.card = 2 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hy,hys⟩), show (v ∩ s).card = 3 from hvs]
    have hqK : q ∈ K := mem_erase.mpr
      ⟨by rintro rfl; exact hyw hqw,mem_inter.mpr ⟨hqv,hqs⟩⟩
    have h1 : (K.erase q).card = 1 := by rw [card_erase_of_mem hqK,hK]
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h1
    have hkp : p ∈ K.erase q := hp.symm ▸ Finset.mem_singleton_self _
    obtain ⟨hpq,hpk⟩ := mem_erase.mp hkp
    have hpv := (mem_inter.mp (mem_erase.mp hpk).2).1
    obtain ⟨g,hg,hgq,hgp,hgn⟩ :=
      (mem_filter.mp (he (mem_erase.mpr ⟨hpq,hpv⟩))).2
    apply hn
    refine ⟨g,hg,?_,hgn⟩
    intro a ha
    by_cases h : a = q
    · exact h ▸ hgq
    have h' : a ∈ K.erase q := mem_erase.mpr ⟨h,ha⟩
    rw [hp,mem_singleton] at h'
    rwa [h']
  have hst := unique_port hm hvm hsm htm (by rintro rfl; exact hqs hqv)
    (by rintro rfl; exact hqt hqv) hqv (shared_face htV hvs hqv hqs) hbase
  subst s
  refine (side_bound hd' f hf ?_).1
  intro i hi
  obtain ⟨_,h⟩ := mem_erase.mp ((hplus _).mpr ⟨i,hi,rfl⟩)
  obtain ⟨hiv,hit⟩ := mem_inter.mp h
  exact hz _ (mem_erase.mpr ⟨by rintro e; exact hqt (e ▸ hit),
    mem_inter.mpr ⟨hiv,i.property⟩⟩)

/- Every nonempty union of components of the omitted cones contains
   a full link obstruction, without any bound on the number of cones. -/
theorem component_link {V : Cell} {q : Point} {P L : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ L)) (hd : (P ++ L).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length)
    (hq : q ∈ V) (hW : IsVertexSet (V.erase q))
    (ho : ∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
      ∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p)
    (D : List Cell) (hne : D ≠ []) (hD : ∀ v ∈ D, v ∈ L)
    (hclosed : ∀ v ∈ D, ∀ w ∈ L, ShareTriangle v w → w ∈ D) :
    ∃ v ∈ D, ∃ J ⊆ v.erase q, J.card = 2 ∧
      (¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p) ∧
      ∀ r ∈ P ++ L, J ⊆ r → ∀ z ∈ r, z ∉ v →
        (region J ∩ region (insert z (v \ J))).Nonempty := by
  by_contra hn
  let A := fun v w : Cell => ShareTriangle v w ∧ ∃ t ∈ P, q ∉ t ∧ ∃ b : AffineBasis t ℝ Point,
      (∀ a, b a = a.val) ∧ (∀ p, p ∈ (v ∩ w).erase q ↔ ∃ k : t, 0 < b.coord k q ∧ k.val = p) ∧
      ∃ i : t, b.coord i q < 0 ∧ v = insert q (t.erase i.val)
  have ha (v : Cell) (hv : v ∈ D) : ∃ w ∈ D, A v w := by
    have hvl := hD v hv
    obtain ⟨hqv,he,hf⟩ := ho _ hvl
    obtain ⟨t,ht,hqt,htv⟩ := residual_base hW hm hvl hqv (fun _ h => (ho _ h).1) hf
    obtain ⟨w,hw,hqw,hvw,hb⟩ :=
      blocked_face hV hm hd hc ht hvl htv hqt hqv hmin
    rcases mem_append.mp hw with hw' | hw'
    · obtain ⟨_,b,hb',hp,_⟩ := hb
      exact (hn ⟨v,hv,reciprocal_link hV hm hd hc hmin hvl hqv (by
        intro p hp
        obtain ⟨h₁,h₂⟩ := mem_filter.mp (he hp)
        exact mem_filter.mpr ⟨h₁,exposed_pair h₂⟩) ht hw'
        (share_symm htv) hvw hqw hqt hb' hp⟩).elim
    exact ⟨w,hclosed v hv w hw' hvw,hvw,t,ht,hb⟩
  obtain ⟨v,hv,w,hw,⟨hs,t,ht,h1⟩,_,u,hu,h2⟩ := outer_arrows hV hq hm
    (fun _ h => mem_append_right P (hD _ h)) hne
    (fun _ h => ⟨(ho _ (hD _ h)).1,(ho _ (hD _ h)).2.1⟩) A ha (fun _ _ _ _ h => h.1)
  rw [Finset.inter_comm w v] at h2
  exact hmin (mutual_swap hm ht hu (hD v hv) (hD w hw) hs rfl h1 h2 hd hc hq)

lemma pair_link {V v w : Cell} {q : Point} {P : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ [v,w])) (hd : (P ++ [v,w]).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist [v,w] ∧ R.length < [v,w].length)
    (hq : q ∈ V) (hW : IsVertexSet (V.erase q))
    (ho : ∀ d ∈ [v,w], q ∈ d ∧ d.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
      ∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ d.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p)
    (u : Cell) (hu : u ∈ [v,w]) :
    ∃ a ∈ [v,w], (u = a ∨ ShareTriangle u a) ∧ ∃ J ⊆ a.erase q, J.card = 2 ∧
      (¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p) ∧
      ∀ r ∈ P ++ [v,w], J ⊆ r → ∀ z ∈ r, z ∉ a →
        (region J ∩ region (insert z (a \ J))).Nonempty := by
  by_cases h : ∀ a ∈ [v,w], u = a ∨ ShareTriangle u a
  · obtain ⟨a,ha,hJ⟩ := component_link hV hm hd hc hmin hq hW ho [v,w]
      (by simp) (fun _ h => h) (fun _ _ _ h _ => h)
    exact ⟨a,ha,h a ha,hJ⟩
  obtain ⟨a,ha,hJ⟩ := component_link hV hm hd hc hmin hq hW ho [u]
    (by simp) (by simpa using hu) (by
      simp only [List.mem_singleton,forall_eq]
      intro a ha hs
      exfalso
      apply h
      intro t ht
      simp only [mem_cons] at hu ha ht
      have hua : u ≠ a := by
        rintro rfl
        exact not_self (hm.1 _ (mem_append_right P (by simpa using hu))) hs
      have hta : t = u ∨ t = a := by grind
      rcases hta with rfl | rfl
      · exact .inl rfl
      exact .inr hs)
  rw [List.mem_singleton] at ha
  subst a
  exact ⟨u,hu,.inl rfl,hJ⟩

lemma link_requirement {V v : Cell} {P : List Cell}
    (hV : IsVertexSet V) (hm : IsTetrahedralization V (P ++ [v])) (hd : (P ++ [v]).Nodup)
    (hc : P.IsChain ShareTriangle)
    (hmin : ¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist [v] ∧ R.length < [v].length) :
  let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
  let N := fun (P : List Cell) v => P.toFinset.filter (ShareTriangle v)
  let I := fun J : Cell => ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p
  let B := fun (P : List Cell) v =>
    (∀ t ∈ N P v, ∃ J ⊆ v ∩ t, J.card = 2 ∧ I J ∧ (region J ∩ region ((v ∪ t) \ J)).Nonempty) ∧
    ((N P v).card = 2 ∨ (∃ a ∈ v, v.erase a ⊆ F a ∧ ∃ t ∈ N P v, a ∉ t) →
      ∃ J ⊆ v, J.card = 2 ∧ I J ∧ ∀ r ∈ P, J ⊆ r → ∀ z ∈ r, z ∉ v →
        (region J ∩ region (insert z (v \ J))).Nonempty)
  B P v := by
  intro F N I B
  have hv : v ∈ [v] := mem_cons_self
  have hvm := mem_append_right P hv
  have hvt := hm.1 _ hvm
  constructor
  · intro t ht
    obtain ⟨hpt,hs⟩ := mem_filter.mp ht
    obtain ⟨J,hJ,h2,hc',hi⟩ := crossed_edge hV hm hd hc hmin v hv t (mem_toFinset.mp hpt) hs
    exact ⟨J,hJ,h2,hi,hc'⟩
  rintro (hn | ⟨a,ha,hf,t,ht,hat⟩)
  · obtain ⟨J,hJ,h2,hi,_,hr⟩ := isolated_link hV hm hd hc hmin hv (by
      intro w hw
      rw [List.mem_singleton.mp hw]
      exact not_self hvt) hn
    exact ⟨J,hJ,h2,hi,hr⟩
  obtain ⟨hpt,hs⟩ := mem_filter.mp ht
  have htp := mem_toFinset.mp hpt
  obtain ⟨w,hw,haw,hvw,_,b,hb,hpos,_⟩ :=
    blocked_face hV hm hd hc htp hv (share_symm hs) hat ha hmin
  have hwp : w ∈ P := (mem_append.mp hw).resolve_right (fun h =>
    not_self hvt (List.mem_singleton.mp h ▸ hvw))
  obtain ⟨J,hJ,h2,hi,hr⟩ := reciprocal_link hV hm hd hc hmin hv ha hf htp hwp hs hvw haw hat hb hpos
  exact ⟨J,hJ.trans (erase_subset _ _),h2,hi,fun r hrp => hr r (mem_append_left _ hrp)⟩

/-! ### A sweep of an unrestricted rim and connectivity of the inside -/

/- A strictly increasing direction out of p is detected by
   at least one cell in its star. -/
lemma rising_neighbor {V : Cell} {ts : List Cell} {p x : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hp : p ∈ V)
    {d : Point →ᵃ[ℝ] ℝ} (dp : d p = 0) (hx : x ∈ V) (dx : 0 < d x) :
    ∃ t ∈ ts, p ∈ t ∧ ∃ y ∈ t, 0 < d y := by
  have hxp : x ≠ p := fun e => dx.ne' (e.symm ▸ dp)
  have hx' := mem_erase.mpr ⟨hxp,hx⟩
  obtain ⟨l,lp,hl⟩ := expose_site hv hp
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image (V.erase p) l ⟨x,hx'⟩
  have lx := hl _ hx'
  have lr := hl _ hr
  let c := l r / (2 * l x)
  have cpos : 0 < c := div_pos lr (by positivity)
  have cup : c ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * l x)).mpr
    (by linarith only [lx,hmin x hx'])
  let z := AffineMap.lineMap p x c
  have hz : z ∈ region V := (convex_convexHull ℝ _).lineMap_mem
    (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hx) ⟨cpos.le,cup⟩
  obtain ⟨t,ht,hzt⟩ := (hm.2.1 z).mp hz
  have dz : 0 < d z := by
    simp only [z,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,dp,mul_zero,zero_add]
    exact mul_pos cpos dx
  have lz : l z < l r := by
    have e : c * (2 * l x) = l r := div_mul_cancel₀ _ (by positivity)
    simp only [z,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,lp,mul_zero,zero_add]
    linarith
  refine ⟨t,ht,?_,?_⟩
  · by_contra hn
    have nn : ∀ y ∈ t, 0 ≤ (l - AffineMap.const ℝ Point (l r)) y := by
      intro y hy
      exact sub_nonneg.mpr (hmin y (mem_erase.mpr
        ⟨fun e => hn (e ▸ hy),(hm.1 _ ht).1 hy⟩))
    exact lz.not_ge (sub_nonneg.mp (show 0 ≤ l z - l r from affine_nonneg_hull _ nn hzt))
  by_contra! hn
  have nn : ∀ y ∈ t, 0 ≤ (-d) y := fun y hy => neg_nonneg.mpr (hn y hy)
  exact dz.not_ge (neg_nonneg.mp (show 0 ≤ -d z from affine_nonneg_hull _ nn hzt))

/- A component of cells touching the rim must contain the unique
   least projected height. The number of rim vertices is arbitrary. -/
lemma rim_sweep_cut {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y) :
    let C := ts.toFinset.filter fun t => ∃ p ∈ F, p ∈ t
    let A := fun t u : Cell => ShareTriangle t u ∧ ∃ p ∈ F, p ∈ t ∧ p ∈ u
    ∀ B : Cell → Prop, ∀ t ∈ C, B t → ∀ u ∈ C, ¬ B u →
      ∃ x ∈ C, ∃ y ∈ C, B x ∧ ¬ B y ∧ A x y := by
  intro C A B t ht hbt u hu hnu
  by_contra h
  have hx (p : Point) (hp : p ∈ F) (x : Cell) (hxs : x ∈ ts) (hpx : p ∈ x) :
      x ∈ C := mem_filter.mpr ⟨mem_toFinset.mpr hxs,p,hp,hpx⟩
  have side {p : Point} (hp : p ∈ F) {x y : Cell}
      (hs : x ∈ ts) (hp₁ : p ∈ x) (hs' : y ∈ ts) (hp₂ : p ∈ y) : B x → B y := by
    intro hb
    by_contra hnb
    obtain ⟨v,hv',w,hw,hbv,hnw,he,hpv,hpw⟩ := star_cut hm B hs hs' hb hnb
      (subset_convexHull ℝ _ hp₁) (subset_convexHull ℝ _ hp₂)
    have hpV := (mem_erase.mp ((hF _).mp hp).1).2
    have pv := vertex_in_face hv (hm.1 _ hv').1 hpV hpv
    have pw := vertex_in_face hv (hm.1 _ hw).1 hpV hpw
    exact h ⟨v,hx _ hp _ hv' pv,w,hx _ hp _ hw pw,hbv,hnw,he,p,hp,pv,pw⟩
  let S := fun D : Cell → Prop => F.filter fun p => ∃ x ∈ ts, p ∈ x ∧ D x
  have hqt := mem_toFinset.mp (mem_filter.mp ht).1
  have hq := (hm.1 _ hqt).1 (hpull _ hqt)
  obtain ⟨g,gq,hg⟩ := expose_site hv hq
  obtain ⟨l,lq,inj⟩ := sweep_order hv hq hg
  let m := fun z => l z / g z
  obtain ⟨_,p,hp,_⟩ := mem_filter.mp ht
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (V.erase q) m ⟨p,((hF _).mp hp).1⟩
  have reaches (D : Cell → Prop)
      (hD : ∀ p ∈ F, ∀ x ∈ ts, p ∈ x → ∀ y ∈ ts, p ∈ y → D x → D y)
      (z : Cell) (hz : z ∈ C) (hd : D z) : a ∈ S D := by
    obtain ⟨hzs,c,hc,hcz⟩ := mem_filter.mp hz
    have hcS : c ∈ S D := mem_filter.mpr ⟨hc,z,mem_toFinset.mp hzs,hcz,hd⟩
    obtain ⟨b,hb,hlow⟩ := Finset.exists_min_image (S D) m ⟨c,hcS⟩
    obtain ⟨hbf,w,hw,hbw,hdw⟩ := mem_filter.mp hb
    have hbb := (hF b).mp hbf
    have push (x : Cell) (hxs : x ∈ ts) (hbx : b ∈ x)
        (y : Point) (hy : y ∈ F) (hyx : y ∈ x) : m b ≤ m y :=
      hlow y (mem_filter.mpr ⟨hy,x,hxs,hyx,hD b hbf w hw hbw x hxs hbx hdw⟩)
    by_contra hna
    have hab : m a < m b := lt_of_le_of_ne (hmin b hbb.1) (by
      intro e
      apply hna
      rw [show a = b from inj ha hbb.1 e]
      exact hb)
    obtain ⟨f,fq,fb,hf⟩ := slope_form gq hg lq hbb.1
    have fa := (hf a ha).1.mpr hab
    obtain ⟨v,hv',hbv,r,hr,fr⟩ := rising_neighbor hv hm (mem_erase.mp hbb.1).2
      (d := -f) (neg_eq_zero.mpr fb) (mem_erase.mp ha).2 (neg_pos.mpr fa)
    obtain ⟨x,hx'⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
      (boundary_twice hv hm hpull hcontact hG hbb.1 hbb.2))
    simp only [mem_filter,mem_toFinset] at hx'
    obtain ⟨_,y,hy,hyb,hgy,_⟩ := rim_edge hm hpull hcontact hG hF hx'.1.1 hx'.1.2 hx'.2
    have hyx := ((hG _ _).mp hgy).1
    have hbx := ((hG _ _).mp hx'.2).1
    have hyv := ((hF _).mp hy).1
    have fy := (hf y hyv).2.mpr (lt_of_le_of_ne (push x hx'.1.1 hbx y hy hyx)
      (fun e => hyb (inj hyv hbb.1 e.symm)))
    let U := V.filter fun j => ∃ x ∈ ts, b ∈ x ∧ j ∈ x
    have hU (j : Point) : j ∈ U ↔ ∃ x ∈ ts, b ∈ x ∧ j ∈ x := by
      refine ⟨fun e => (mem_filter.mp e).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
      obtain ⟨s,hs,_,hjs⟩ := e
      exact (hm.1 _ hs).1 hjs
    obtain ⟨G',hG',Gq,Gb,gnn⟩ := hbb.2
    obtain ⟨i,hi,fi,hface⟩ := rotate_support (S := U) G' (-f) hG' Gq Gb
      (fun j hj => gnn _ (mem_filter.mp hj).1) (neg_eq_zero.mpr fq)
      (neg_eq_zero.mpr fb) ((hU _).mpr ⟨v,hv',hbv,hr⟩) ((hU _).mpr ⟨x,hx'.1.1,hbx,hyx⟩)
      fr (neg_neg_of_pos fy)
    have fi' : f i < 0 := neg_pos.mp fi
    have hiq : i ≠ q := fun e => fi'.ne (e.symm ▸ fq)
    have hib : i ≠ b := fun e => fi'.ne (e.symm ▸ fb)
    obtain ⟨d,hd',hgd⟩ := boundary_labels hm hpull hcontact hG hU
      (mem_erase.mp hbb.1).1 hiq hib hi hface
    have hid : i ∈ G d := by simp [hgd]
    have hif := (rim_edge hm hpull hcontact hG hF hd'
      (by rw [hgd];exact Finset.card_le_two) hid).1
    have hbd := ((hG d b).mp (by simp [hgd])).1
    exact ((hf i ((hF _).mp hif).1).1.mp fi').not_ge
      (push d hd' hbd i hif ((hG _ _).mp hid).1)
  have ht' := reaches B (fun _ hp _ h1 h2 _ h3 h4 => side hp h1 h2 h3 h4) t ht hbt
  have hu' := reaches (fun z => ¬ B z) (fun _ hp _ h1 h2 _ h3 h4 =>
    mt (side hp h3 h4 h1 h2)) u hu hnu
  have extract (D : Cell → Prop) (h : a ∈ S D) :
      a ∈ F ∧ ∃ x ∈ ts, a ∈ x ∧ D x := mem_filter.mp h
  obtain ⟨ha',x,hxs,hax,hbx⟩ := extract _ ht'
  obtain ⟨_,y,hys,hay,hny⟩ := extract _ hu'
  exact hny (side ha' hxs hax hys hay hbx)

/- In the ring about a nonboundary ray, every closed neighborhood
   contains at least three cells. Two such neighborhoods meet when
   the ring has length at most five. -/
lemma close_sector {V t u : Cell} {ts : List Cell} {q x : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hn : ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g x = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hs : (ts.toFinset.filter fun s => x ∈ s).card ≤ 5)
    (ht : t ∈ ts) (hxt : x ∈ t) (hu : u ∈ ts) (hxu : x ∈ u) :
    ∃ w ∈ ts, x ∈ w ∧ (t = w ∨ ShareTriangle t w) ∧ (u = w ∨ ShareTriangle u w) := by
  let S := ts.toFinset.filter fun s => x ∈ s
  let C := fun a => S.filter fun s => a = s ∨ ShareTriangle a s
  have mem (a s : Cell) : s ∈ C a ↔ s ∈ ts ∧ x ∈ s ∧ (a = s ∨ ShareTriangle a s) := by
    simp [C,S,and_assoc]
  have size (a : Cell) (ha : a ∈ ts) (hxa : x ∈ a) : 2 < (C a).card := by
    have hat := hm.1 _ ha
    obtain ⟨p,hp,hout⟩ := exists_mem_notMem_of_card_lt_card
      (show ({q,x} : Cell).card < a.card by
        rw [hat.2.1]
        exact lt_of_le_of_lt Finset.card_le_two (by decide))
    obtain ⟨r,hr,hout'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({q,x,p} : Cell).card < a.card by
        rw [hat.2.1]
        exact lt_of_le_of_lt Finset.card_le_three (by decide))
    simp only [mem_insert,mem_singleton,not_or] at hout hout'
    obtain ⟨b,hb,hab,hpb⟩ := extra_port hm hpull hn ha hxa hp hout.1 hout.2
    obtain ⟨c,hc,hac,hrc⟩ := extra_port hm hpull hn ha hxa hr hout'.1 hout'.2.1
    have hxb := shared_face hat hab hp hpb (mem_erase.mpr ⟨Ne.symm hout.2,hxa⟩)
    have hxc := shared_face hat hac hr hrc (mem_erase.mpr ⟨Ne.symm hout'.2.1,hxa⟩)
    have hrb := shared_face hat hab hp hpb (mem_erase.mpr ⟨hout'.2.2,hr⟩)
    exact Finset.two_lt_card.mpr ⟨a,(mem _ _).mpr ⟨ha,hxa,.inl rfl⟩,
      b,(mem _ _).mpr ⟨hb,hxb,.inr hab⟩,c,(mem _ _).mpr ⟨hc,hxc,.inr hac⟩,
      fun e => hpb (e ▸ hp),fun e => hrc (e ▸ hr), fun e => hrc (e ▸ hrb)⟩
  have hnd : ¬ Disjoint (C t) (C u) := by
    intro h
    have hl := card_le_card (show C t ∪ C u ⊆ S from
      Finset.union_subset (filter_subset _ _) (filter_subset _ _))
    rw [Finset.card_union_of_disjoint h] at hl
    have h1 := size t ht hxt
    have h2 := size u hu hxu
    change S.card ≤ 5 at hs
    omega
  obtain ⟨w,h1,h2⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨hw,hxw,htw⟩ := (mem _ _).mp h1
  exact ⟨w,hw,hxw,htw,((mem _ _).mp h2).2.2⟩

/- Mark all cells sharing a non-apex site with one component of
   the inside. Every marked cell of degree three either belongs
   to the component or touches it by a full triangle. -/
lemma high_closure {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlen : ∀ p ∈ F, (ts.toFinset.filter fun t => p ∈ t).card ≤ 3)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    (hval : ∀ x ∈ V.erase q, ∀ u ∈ ts, x ∈ u → (∃ p ∈ F, p ∈ u) →
      (ts.toFinset.filter fun s => x ∈ s).card ≤ 5)
    {B : Cell → Prop}
    (hclosed : ∀ v ∈ W, ∀ w ∈ W, B v → ShareTriangle v w → B w)
    {t v : Cell} {x : Point} (ht : t ∈ ts) (htg : 2 < (G t).card)
    (hvw : v ∈ W) (hbv : B v) (hxq : x ≠ q) (hxt : x ∈ t) (hxv : x ∈ v) :
    ∃ w ∈ W, B w ∧ (w = t ∨ ShareTriangle w t) := by
  obtain ⟨hv',hvn⟩ := (hW _).mp hvw
  have hx := (hm.1 _ ht).1 hxt
  by_cases h0 : ∀ s ∈ ts, x ∈ s → s ∈ W
  · have htw := h0 t ht hxt
    refine ⟨t,htw,?_,.inl rfl⟩
    by_contra hnt
    obtain ⟨a,ha,b,hu,hba,hbu,hab,hxa,hxu⟩ := star_cut hm B hv' ht hbv hnt
      (subset_convexHull ℝ _ hxv) (subset_convexHull ℝ _ hxt)
    exact hbu (hclosed a (h0 _ ha (vertex_in_face hv (hm.1 _ ha).1 hx hxa))
      b (h0 _ hu (vertex_in_face hv (hm.1 _ hu).1 hx hxu)) hba hab)
  push Not at h0
  obtain ⟨s,hs,hxs,hsn⟩ := h0
  have he : x ∈ V.erase q := mem_erase.mpr ⟨hxq,hx⟩
  have hs5 := hval x he s hs hxs (by
    by_contra h
    exact hsn ((hW _).mpr ⟨hs,h⟩))
  have hn : ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g x = 0 ∧ ∀ y ∈ V, 0 ≤ g y :=
    fun h => hvn ⟨x,(hF _).mpr ⟨he,h⟩,hxv⟩
  obtain ⟨w,hw,_,hvw',htw⟩ := close_sector hm hpull hn hs5 hv' hxv ht hxt
  rcases hvw' with e|hvw'
  · subst w
    exact ⟨v,hvw,hbv,htw.elim (fun e => .inl e.symm) (fun h => .inr (share_symm h))⟩
  rcases htw with e|htw
  · exact ⟨v,hvw,hbv,.inr (e.symm ▸ hvw')⟩
  by_cases hww : w ∈ W
  · exact ⟨w,hww,hclosed v hvw w hww hbv hvw',.inr (share_symm htw)⟩
  obtain ⟨p,hp,hpw⟩ : ∃ p ∈ F, p ∈ w := by
    by_contra h
    exact hww ((hW _).mpr ⟨hw,h⟩)
  have hwg := strip_high hm hpull hcontact hG hF hW hvw hw hp hpw hvw'
  have htw' : w ≠ t := fun e => not_self (hm.1 _ ht) (e ▸ htw)
  have hpv : p ∉ v := fun h => hvn ⟨p,hp,h⟩
  by_cases hpt : p ∈ t
  · exact (htg.not_ge (opposite_rim hv hm hpull hcontact hG hF hlen
      hw ht htw' hwg hp hpw hpt).1).elim
  have heq := unique_port hm hw hv' ht (fun e => hpv (e ▸ hpw)) htw' hpw
    (shared_face (hm.1 _ hw) (share_symm hvw') hpw hpv)
    (shared_face (hm.1 _ hw) (share_symm htw) hpw hpt)
  exact ⟨v,hvw,hbv,.inl heq⟩

/- The marks propagate across the entire mesh. In a low cell
   the witness site cannot be lost, and in a high cell one takes
   a witness in the intersection of two triangular faces. -/
lemma deep_cut {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlen : ∀ p ∈ F, (ts.toFinset.filter fun t => p ∈ t).card ≤ 3)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    (hval : ∀ x ∈ V.erase q, ∀ u ∈ ts, x ∈ u → (∃ p ∈ F, p ∈ u) →
      (ts.toFinset.filter fun s => x ∈ s).card ≤ 5) :
    ∀ B : Cell → Prop, ∀ t ∈ W, B t → ∀ u ∈ W, ¬ B u →
      ∃ x ∈ W, ∃ y ∈ W, B x ∧ ¬ B y ∧ ShareTriangle x y := by
  intro B t ht hbt u hu hnu
  by_contra h
  have cl (v : Cell) (hv' : v ∈ W) (w : Cell) (hw : w ∈ W)
      (hbv : B v) (hs : ShareTriangle v w) : B w := by
    by_contra hn
    exact h ⟨v,hv',w,hw,hbv,hn,hs⟩
  let P := fun s : Cell => ∃ v ∈ W, B v ∧ ∃ x ∈ v, x ≠ q ∧ x ∈ s
  have ht' := ((hW _).mp ht).1
  have hu' := ((hW _).mp hu).1
  have hpt : P t := by
    obtain ⟨x,hx,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({q} : Cell).card < t.card by
        rw [Finset.card_singleton,(hm.1 _ ht').2.1];decide)
    exact ⟨t,ht,hbt,x,hx,by simpa using hne,hx⟩
  have high (s : Cell) (hs : s ∈ ts) (hg : 2 < (G s).card) (hps : P s) :
      ∃ w ∈ W, B w ∧ (w = s ∨ ShareTriangle w s) := by
    obtain ⟨v,hvw,hbv,x,hxv,hxq,hxs⟩ := hps
    exact high_closure hv hm hpull hcontact hG hF hlen hW hval cl hs hg hvw hbv hxq hxs hxv
  have hpu : ¬ P u := by
    intro hp
    have hg : 2 < (G u).card := by
      rw [inside_full hm hpull hcontact hG hF hW hu,card_erase_of_mem
        (hpull _ hu'),(hm.1 _ hu').2.1]; decide
    obtain ⟨w,hw,hbw,hwu⟩ := high u hu' hg hp
    exact hnu (hwu.elim (fun e => e ▸ hbw) (cl w hw u hu hbw))
  obtain ⟨a,ha,b,hb,hpa,hpb,hab,_⟩ := star_cut hm P ht' hu' hpt hpu
    (subset_convexHull ℝ _ (hpull _ ht')) (subset_convexHull ℝ _ (hpull _ hu'))
  apply hpb
  by_cases hg : (G a).card ≤ 2
  · obtain ⟨v,hvw,hbv,x,hxv,hxq,hxa⟩ := hpa
    refine ⟨v,hvw,hbv,x,hxv,hxq,?_⟩
    by_contra hxb
    have hx := (rim_edge hm hpull hcontact hG hF ha hg
      ((hG a x).mpr ⟨hxa,b,hb,hab,hxb⟩)).1
    exact ((hW _).mp hvw).2 ⟨x,hx,hxv⟩
  obtain ⟨w,hw,hbw,hwa⟩ := high a ha (lt_of_not_ge hg) hpa
  obtain ⟨r,hr⟩ : ∃ r : Point, a.erase r ⊆ w := by
    rcases hwa with e|e
    · exact ⟨q,by rw [e]; exact erase_subset _ _⟩
    obtain ⟨r,hr,hrw⟩ := shared_omit (hm.1 _ ha) (share_symm e)
    exact ⟨r,shared_face (hm.1 _ ha) (share_symm e) hr hrw⟩
  obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({q,r} : Cell).card < (a ∩ b).card by
      rw [show (a ∩ b).card = 3 from hab]
      exact lt_of_le_of_lt Finset.card_le_two (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hout
  obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
  exact ⟨w,hw,hbw,x,hr (mem_erase.mpr ⟨hout.2,hxa⟩),hout.1,hxb⟩

lemma clean_pairs {V : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hnar : ∀ t ∈ ts, 2 < (G t).card → ∀ p ∈ F, p ∈ t → ∀ r ∈ F, r ∈ t → p = r)
    {t : Cell} (ht : t ∈ ts) (hsite : ∃ p ∈ F, p ∈ t) :
    ((G t).filter fun a => ∃ p ∈ F, p ∈ t ∧ p ≠ a).card = 2 := by
  by_cases h3 : 2 < (G t).card
  · obtain ⟨p,hp,hpt⟩ := hsite
    have hn {z : Point} := hnar t ht h3 p hp hpt z
    have hpq := (mem_erase.mp ((hF p).mp hp).1).1
    have he : G t = t.erase q := eq_of_subset_of_card_le (labels_erase hpull hG _)
      (by rw [card_erase_of_mem (hpull _ ht),(hm.1 _ ht).2.1]; exact h3)
    have he' : ((G t).filter fun a => ∃ p ∈ F, p ∈ t ∧ p ≠ a) = (t.erase q).erase p := by
      ext a
      rw [mem_filter,he,show a ∈ (t.erase q).erase p ↔ a ≠ p ∧ a ∈ t.erase q from mem_erase,and_comm]
      apply and_congr_left
      intro _
      constructor
      · rintro ⟨r,hr,hrt,hra⟩ e
        exact hra ((hn hr hrt).symm.trans e.symm)
      intro hap
      exact ⟨p,hp,hpt,Ne.symm hap⟩
    rw [he',card_erase_of_mem (mem_erase.mpr ⟨hpq,hpt⟩),
      card_erase_of_mem (hpull _ ht),(hm.1 _ ht).2.1]
  have he : ((G t).filter fun a => ∃ p ∈ F, p ∈ t ∧ p ≠ a) = G t := by
    apply Finset.filter_true_of_mem
    intro a ha
    obtain ⟨_,r,hr,hra,hgr,_⟩ := rim_edge hm hpull hcontact hG hF ht (le_of_not_gt h3) ha
    exact ⟨r,hr,((hG _ _).mp hgr).1,hra⟩
  obtain ⟨u,hu,w,hw,hne,eu,ew⟩ := two_contacts hm hcontact ht
  rw [he]
  exact le_antisymm (le_of_not_gt h3) (degree_labels hm hG ht [u,w]
    (by simp [hne]) (by simp [hu,hw,eu,ew]))

lemma clean_cycle {V : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hnar : ∀ t ∈ ts, 2 < (G t).card → ∀ p ∈ F, p ∈ t → ∀ r ∈ F, r ∈ t → p = r) :
    let C := ts.toFinset.filter fun t => ∃ p ∈ F, p ∈ t
    let A := fun t u : Cell => ShareTriangle t u ∧ ∃ p ∈ F, p ∈ t ∧ p ∈ u
    (∀ x ∈ C, ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ A x u ∧ A x v ∧
      ∀ y ∈ C, A x y → y = u ∨ y = v) := by
  intro C A t ht
  obtain ⟨hts,hsite⟩ := mem_filter.mp ht
  have ht' := mem_toFinset.mp hts
  let S := ((G t).filter fun a => ∃ p ∈ F, p ∈ t ∧ p ≠ a)
  have h2 : S.card = 2 := clean_pairs hm hpull hcontact hG hF hnar ht' hsite
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp h2
  have port (z : Point) (hz : z ∈ S) :
      z ∈ t ∧ ∃ u ∈ C, A t u ∧ z ∉ u ∧ t.erase z ⊆ u := by
    obtain ⟨hz',p,hp,hpt,hpz⟩ := mem_filter.mp hz
    obtain ⟨hzt,u,hu,htu,hzu⟩ := (hG _ _).mp hz'
    have he := shared_face (hm.1 _ ht') htu hzt hzu
    have hpu := he (mem_erase.mpr ⟨hpz,hpt⟩)
    exact ⟨hzt,u,mem_filter.mpr ⟨mem_toFinset.mpr hu,p,hp,hpu⟩,
      ⟨htu,p,hp,hpt,hpu⟩,hzu,he⟩
  obtain ⟨hat,u,hu,htu,hau,hsub⟩ := port a (by simp [hs])
  obtain ⟨hbt,v,hv',htv,hbv,_⟩ := port b (by simp [hs])
  refine ⟨u,hu,v,hv',fun e => hbv (e ▸ hsub (mem_erase.mpr ⟨Ne.symm hab,hbt⟩)),
    htu,htv,?_⟩
  have hmem (x : Cell) (hx : x ∈ C) := mem_toFinset.mp (mem_filter.mp hx).1
  rintro y hy ⟨hty,p,hp,hpt,hpy⟩
  obtain ⟨z,hzt,hzy⟩ := shared_omit (hm.1 _ ht') hty
  have hz : z ∈ S := mem_filter.mpr
    ⟨(hG _ _).mpr ⟨hzt,y,hmem _ hy,hty,hzy⟩,p,hp,hpt,by rintro rfl; exact hzy hpy⟩
  rw [hs,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact Or.inl (unique_port hm ht' (hmem _ hy) (hmem _ hu)
      (by rintro rfl; exact hzy hzt) (by rintro rfl; exact hau hzt)
      hzt (shared_face (hm.1 _ ht') hty hzt hzy) hsub)
  exact Or.inr (unique_port hm ht' (hmem _ hy) (hmem _ hv')
    (by rintro rfl; exact hzy hzt) (by rintro rfl; exact hbv hzt)
    hzt (shared_face (hm.1 _ ht') hty hzt hzy)
    (shared_face (hm.1 _ ht') htv.1 hzt hbv))

/- Order the outer strip from any cell and the inside from its
   point of attachment. The two paths join across that triangle. -/
theorem join_strip {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hd : ts.Nodup)
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    (hfn : F.Nonempty)
    (hnar : ∀ t ∈ ts, 2 < (G t).card → ∀ p ∈ F, p ∈ t → ∀ r ∈ F, r ∈ t → p = r)
    (hmode : ((∀ p ∈ F, (ts.toFinset.filter fun t => p ∈ t).card ≤ 3) ∧
        (∀ x ∈ V.erase q, ∀ u ∈ ts, x ∈ u → (∃ p ∈ F, p ∈ u) →
          (ts.toFinset.filter fun s => x ∈ s).card ≤ 5)) ∨
      (∃ z ∈ V.erase q, ∀ t ∈ ts, (¬ ∃ p ∈ F, p ∈ t) ↔ z ∈ t)) :
    ∃ L : List Cell, L.Perm ts ∧ L.IsChain ShareTriangle := by
  let D := fun t : Cell => ∃ p ∈ F, p ∈ t
  let U := ts.filter fun t => decide (D t)
  let W := ts.filter fun t => !decide (D t)
  let A := fun t u : Cell => ShareTriangle t u ∧ ∃ p ∈ F, p ∈ t ∧ p ∈ u
  have hperm : (U ++ W).Perm ts := List.filter_append_perm _ _
  have hd' := hperm.nodup_iff.mpr hd
  have he : U.toFinset = (ts.toFinset.filter D) := by ext; simp [U]
  have horder (t : Cell) (ht : t ∈ U) :
      ∃ l, (t :: l).Perm U ∧ (t :: l).IsChain ShareTriangle := by
    have hc := clean_cycle hm hpull hcontact hG hF hnar
    have hcut := rim_sweep_cut hv hm hpull hcontact hG hF
    have hsyn {a b : Cell} : A a b → A b a := by
      rintro ⟨hab,p,hp,hpa,hpb⟩
      exact ⟨share_symm hab,p,hp,hpb,hpa⟩
    have h0 (u : Cell) (hu : u ∈ U.toFinset) : ¬A u u := fun h =>
      not_self (hm.1 _ (List.mem_filter.mp (mem_toFinset.mp hu)).1) h.1
    obtain ⟨l,hp,hc'⟩ := two_regular_order (A := A) hsyn hd'.of_append_left h0
      (by rw [he]; exact hc) (by rw [he]; exact hcut) ht
    exact ⟨l,hp,hc'.imp (fun _ _ h => h.1)⟩
  obtain ⟨p,hp⟩ := hfn
  have hpv := (mem_erase.mp ((hF _).mp hp).1).2
  obtain ⟨r,hr,hpr⟩ := (hm.2.1 p).mp (subset_convexHull ℝ _ hpv)
  have hdr : D r := ⟨p,hp,vertex_in_face hv (hm.1 _ hr).1 hpv hpr⟩
  have hur : r ∈ U := List.mem_filter.mpr ⟨hr,decide_eq_true hdr⟩
  have hu : U ≠ [] := by rintro hh; rw [hh] at hur; exact not_mem_nil hur
  by_cases hw : W = []
  · obtain ⟨l,hp,hc⟩ := horder _ hur
    exact ⟨_,hp.trans (by simpa [hw] using hperm),hc⟩
  have hW (t : Cell) : t ∈ W.toFinset ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t := by
    simp [W,D]
  let J : Cell → Cell := fun t => t.filter fun a =>
    ∃ v ∈ ts, (∃ p ∈ F, p ∈ v) ∧ ShareTriangle t v ∧ a ∉ v
  have hJ : ∀ t a, a ∈ J t ↔ a ∈ t ∧ ∃ v ∈ ts, (∃ p ∈ F, p ∈ v) ∧
      ShareTriangle t v ∧ a ∉ v := fun _ _ => mem_filter
  have hpass (t : Cell) (ht : t ∈ W.toFinset) (u : Cell) (hu : u ∈ W.toFinset)
      (htu : ShareTriangle t u) : J t ⊆ J u := by
    rcases hmode with ⟨hlen,hval⟩|⟨z,hz,hmz⟩
    · exact inside_pass hv hm hpull hcontact hG hF hlen hW hval hJ ht hu htu
    obtain ⟨ht',hnt⟩ := (hW _).mp ht
    obtain ⟨hu',hnu⟩ := (hW _).mp hu
    intro a ha
    obtain ⟨hat,v,hv',hdv,htv,hav⟩ := (hJ _ _).mp ha
    have haz : a = z := by
      by_contra h
      exact ((hmz v hv').mpr (shared_face (hm.1 _ ht') htv hat hav
        (mem_erase.mpr ⟨Ne.symm h,(hmz _ ht').mp hnt⟩))) hdv
    subst a
    have hzg : z ∈ G u := by
      rw [inside_full hm hpull hcontact hG hF hW hu]
      exact mem_erase.mpr ⟨(mem_erase.mp hz).1,(hmz _ hu').mp hnu⟩
    obtain ⟨hzu,r,hr,hur,hzr⟩ := (hG _ _).mp hzg
    exact (hJ _ _).mpr ⟨hzu,r,hr,Classical.byContradiction
      (fun h => hzr ((hmz _ hr).mp h)),hur,hzr⟩
  have hcut : ∀ B : Cell → Prop, ∀ t ∈ W.toFinset, B t → ∀ u ∈ W.toFinset, ¬ B u →
      ∃ x ∈ W.toFinset, ∃ y ∈ W.toFinset, B x ∧ ¬ B y ∧ ShareTriangle x y := by
    rcases hmode with ⟨hlen,hval⟩|⟨z,hz,hmz⟩
    · exact deep_cut hv hm hpull hcontact hG hF hlen hW hval
    intro B t ht hbt u hu hnu
    obtain ⟨ht',hnt⟩ := (hW _).mp ht
    obtain ⟨hu',hnu'⟩ := (hW _).mp hu
    obtain ⟨x,hx,y,hy,hbx,hny,hxy,hzx,hzy⟩ := star_cut hm B ht' hu' hbt hnu
      (subset_convexHull ℝ _ ((hmz _ ht').mp hnt)) (subset_convexHull ℝ _ ((hmz _ hu').mp hnu'))
    have sub (a : Cell) (ha : a ∈ ts) (hza : z ∈ region a) : a ∈ W.toFinset :=
      (hW _).mpr ⟨ha,(hmz _ ha).mpr (vertex_in_face hv (hm.1 _ ha).1
        (mem_erase.mp hz).2 hza)⟩
    exact ⟨x,sub _ hx hzx,y,sub _ hy hzy,hbx,hny,hxy⟩
  have hb (t : Cell) (ht : t ∈ U) (u : Cell) (h : u ∈ W) (htu : ShareTriangle t u) :=
    And.intro (horder _ ht) (inside_order hm hpull hcontact hG hF
      (List.nodup_append.mp hd').2.1 hW hJ hpass hcut h (List.mem_filter.mp ht).1
      (of_decide_eq_true (List.mem_filter.mp ht).2) (share_symm htu))
  obtain ⟨L,hp,hc⟩ := two_blocks (mesh_perm hperm.symm hm) hd' hu hw hb
  exact ⟨L,hp.trans hperm,hc⟩

theorem long_strip {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hd : ts.Nodup)
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    (hlen : ∀ p ∈ F, (ts.toFinset.filter fun t => p ∈ t).card ≤ 3)
    (hfn : F.Nonempty)
    (hval : ∀ x ∈ V.erase q, ∀ u ∈ ts, x ∈ u → (∃ p ∈ F, p ∈ u) →
      (ts.toFinset.filter fun s => x ∈ s).card ≤ 5) :
    ∃ L : List Cell, L.Perm ts ∧ L.IsChain ShareTriangle := by
  let G := fun t : Cell => t.filter fun a => ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u
  have hG (t : Cell) (a : Point) : a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u :=
    mem_filter
  apply join_strip hv hd hm hpull hcontact hF hG hfn _ (.inl ⟨hlen,hval⟩)
  intro t ht ht3 p hp hpt r hr hrt
  exact narrow_corner hv hm hpull hcontact hG hF hlen ht ht3 hp hpt hr hrt

/- Only cofacial degrees within distance two of the apex are used. -/
lemma long_local {V : Cell} {q : Point} {ts : List Cell} (hv : IsVertexSet V) (hq : q ∈ V)
    (hm : IsTetrahedralization V ts) (hd : ts.Nodup) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    (h5 : let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
          ∀ p ∈ insert q (F q), ∀ x ∈ insert p (F p), x ≠ q → (F x).card ≤ 5) :
    ∃ L : List Cell, L.Perm ts ∧ L.IsChain ShareTriangle := by
  let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
  change ∀ p ∈ insert q (F q), ∀ x ∈ insert p (F p), x ≠ q → (F x).card ≤ 5 at h5
  let G := fun t : Cell => t.filter fun a => ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u
  have hG (t : Cell) (a : Point) : a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u :=
    mem_filter
  refine long_strip (F := F q) hv hd hm hpull hcontact (fun _ => mem_filter)
    ?_
    (pull_charges hv hq hm hd hpull).1 ?_
  · intro p hp
    have h := h5 p (mem_insert_of_mem hp) p (mem_insert_self _ _)
      (mem_erase.mp (mem_filter.mp hp).1).1
    have h' : (ts.toFinset.filter fun t => p ∈ t).card + 2 ≤ (F p).card :=
      rim_short hv hm hpull hcontact hG hp
    omega
  rintro x hx u hu hxu ⟨p,hp,hpu⟩
  have hxp : x ∈ insert p (F p) := by
    by_cases h : x = p
    · exact mem_insert.mpr (.inl h)
    obtain ⟨g,hgq,hg,hgV⟩ := outside_form hm hpull hu
    have hpq := (mem_erase.mp (mem_filter.mp hp).1).1
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨mem_erase.mpr ⟨h,(mem_erase.mp hx).2⟩,g,
        fun e => hgq.ne (by rw [e]; rfl),hg p hpu hpq,
          hg x hxu (mem_erase.mp hx).1,hgV⟩)
  exact (pull_incidence hm hpull (mem_erase.mp hx).1).trans
    (Finset.card_erase_le.trans (h5 p (mem_insert_of_mem hp) x hxp (mem_erase.mp hx).1))

/- In the graph linking cofacial vertices, use a ball of radius two
   on which all degrees except possibly the degree at the center
   are at most five. The center can have arbitrarily many neighbors. -/
theorem punctured_radius {V : Cell} (hv : IsVertexSet V) {q : Point} (hq : q ∈ V)
    (h5 : let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
          ∀ p ∈ insert q (F q), ∀ x ∈ insert p (F p), x ≠ q → (F x).card ≤ 5) :
    ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have hcardlo := vertex_count hv
    by_cases hc : V.card = 4
    · exact ⟨[V],base_case _ hv hc,by simp,by simp,by simp⟩
    obtain ⟨ts,hm,he,hd,hp⟩ := pull_mesh hv hq
    by_cases hcon : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u
    · obtain ⟨L,hL,hc⟩ := long_local hv hq hm hd hp hcon h5
      exact ⟨L,mesh_perm hL.symm hm,fun e => he (hL.symm.trans (by rw [e])).eq_nil,
        hL.nodup_iff.mpr hd,hc⟩
    push Not at hcon
    obtain ⟨t,ht,p,hpt,hh⟩ := hcon
    have hpV := (hm.1 _ ht).1 hpt
    have hsolo (u : Cell) (hu : u ∈ ts) (hpu : p ∈ u) : u = t := by
      by_contra hne
      obtain ⟨v, _, w, hw, e, _, hsh, _, hpw⟩ :=
        star_cut hm (fun z => z = t) ht hu rfl hne
          (subset_convexHull ℝ _ hpt) (subset_convexHull ℝ _ hpu)
      exact hh w hw (e ▸ hsh) (vertex_in_face hv (hm.1 _ hw).1 hpV hpw)
    have hqp : q ≠ p := by
      intro e
      have hsub : V ⊆ t := by
        intro x hx
        obtain ⟨u, hu, hxu⟩ := (hm.2.1 x).mp (subset_convexHull ℝ _ hx)
        exact hsolo u hu (e ▸ hp u hu) ▸ vertex_in_face hv (hm.1 _ hu).1 hx hxu
      have hle := card_le_card hsub
      rw [(hm.1 _ ht).2.1] at hle
      omega
    have hF : t.erase p ⊆ V.erase p := Finset.erase_subset_erase _ (hm.1 _ ht).1
    have h3 : (t.erase p).card ≤ 3 := by rw [card_erase_of_mem hpt,(hm.1 _ ht).2.1]
    obtain ⟨hv',hjoin⟩ := remove_triangular_cap hv (by omega) hpV hF h3
      (solo_site hv hm ht hpt hsolo)
    have hqo := mem_erase.mpr ⟨hqp,hq⟩
    apply hjoin
    apply ih _ (Finset.erase_ssubset hpV) hv' hqo
    let C := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
    let D := fun z => (((V.erase p).erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ (V.erase p), 0 ≤ g y))
    have sub (a : Point) (ha : a ∈ V.erase p) : D a ⊆ C a :=
      cap_cofacial hv (by omega) hpV hF h3 (solo_site hv hm ht hpt hsolo) ha
    have lift (a : Point) (ha : a ∈ V.erase p) (x : Point) (hx : x ∈ insert a (D a)) :
        x ∈ V.erase p ∧ x ∈ insert a (C a) := by
      refine ⟨?_,Finset.insert_subset_insert a (sub a ha) hx⟩
      rcases mem_insert.mp hx with rfl|h
      · exact ha
      exact (mem_erase.mp (mem_filter.mp h).1).2
    change ∀ y ∈ insert q (D q), ∀ x ∈ insert y (D y), x ≠ q → (D x).card ≤ 5
    intro y hy x hx hxq
    obtain ⟨hy',hyc⟩ := lift _ hqo y hy
    obtain ⟨hx',hxc⟩ := lift _ hy' x hx
    exact (card_le_card (sub x hx')).trans (h5 y hyc x hxc hxq)

/- The high-degree pulls on ten and eleven sites need no enumeration. -/
theorem long_eleven {V : Cell} (hv : IsVertexSet V) (hc : V.card ≤ 11) :
    ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have hcardlo := vertex_count hv
    by_cases h9 : V.card = 4
    · exact ⟨[V],base_case _ hv h9,by simp,by simp,by simp⟩
    have ih' : ∀ W ⊂ V, IsVertexSet W → ∃ L : List Cell, IsTetrahedralization W L ∧ L ≠ [] ∧
        L.Nodup ∧ L.IsChain ShareTriangle := fun W hw hv' =>
      ih W hw hv' ((Finset.card_lt_card hw).le.trans hc)
    by_contra hbad
    obtain ⟨h4,hfew⟩ := minimum_degree hv (by omega) ih' hbad
    let F := fun p => ((V.erase p).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g p = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
    obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image V (fun v => (F v).card)
      (card_pos.mp (by omega))
    have h6 : 6 ≤ (F q).card := by
      by_contra! h5
      have hmem (z : Point) (hz : z ∈ V) : insert z (F z) ⊆ V :=
        Finset.insert_subset hz ((filter_subset _ _).trans (erase_subset _ _))
      apply hbad
      apply punctured_radius hv hq
      intro _ a ha b hb _
      exact (hmax b (hmem a (hmem q hq ha) hb)).trans (by omega)
    obtain ⟨ts,hm,he,hd,hp⟩ := pull_mesh hv hq
    by_cases hn : ∀ q ∈ V, ∀ F ⊆ V.erase q, F.card ≤ 3 →
        ∃ y ∈ V.erase q, ∀ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q y r ∉ region F
    · have hcon := contact_at_each_site hv hm hn
      have hu : (F q).card + 4 ≤ V.card := hfew q hq
      have hlen : ts.length + (F q).card + 4 ≤ V.card*2 := (pull_charges hv hq hm hd hp).2
      have hcnt : ((V.erase q) \ F q).card = V.card - 1 - (F q).card := by
        rw [Finset.card_sdiff_of_subset (show F q ⊆ V.erase q from filter_subset _ _),
          card_erase_of_mem hq]
      have hpath : ∃ L : List Cell, L.Perm ts ∧ L.IsChain ShareTriangle := by
        apply four_inside hv hq hm he hd hp hcon h4
        · change ((V.erase q) \ F q).card ≤ 4
          omega
        · omega
        change ts.length < ((V.erase q) \ F q).card * 4
        omega
      obtain ⟨L,hl,hchain⟩ := hpath
      exact hbad ⟨L,mesh_perm hl.symm hm,fun e => he (hl.symm.trans (by rw [e])).eq_nil,
        hl.nodup_iff.mpr hd,hchain⟩
    push Not at hn
    obtain ⟨x,hx,S,hS,h3,hr⟩ := hn
    obtain ⟨hv',hjoin⟩ := remove_triangular_cap hv (by omega) hx hS h3 hr
    exact hbad (hjoin (ih' _ (Finset.erase_ssubset hx) hv'))

/-! ### Seven noncofacial sites and the exceptional incidence -/

/- At most seven sites away from the rim allow just one
   extra incidence beyond the degree-five lower bounds. -/
lemma pull_surplus {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hq : q ∈ V) (hd : ts.Nodup)
    (h5 : ∀ z ∈ V.erase q, 5 ≤ ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a)).card)
    (hs : V.card ≤ ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).card + 8) :
    let F := ((V.erase q).filter fun p => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
    (∃ L : List Cell, L.Perm ts ∧ L.IsChain ShareTriangle) ∨
    (V.card = F.card + 8 ∧ ts.toFinset.card = F.card + 12 ∧ ∃ e ∈ V.erase q,
      ∀ p ∈ V.erase q, (ts.toFinset.filter fun t => p ∈ t).card =
        (if p ∈ F then 3 else 5) + (if p = e then 1 else 0)) := by
  intro F
  let W := V.erase q
  have hp := hpull
  have hcharge : ts.length + F.card + 4 ≤ V.card * 2 := (pull_charges hv hq hm hd hp).2
  have hcard (t : Cell) (ht : t ∈ ts.toFinset) :
      (W.filter (fun p => p ∈ t)).card = 3 := by
    have ht' := mem_toFinset.mp ht
    have he : W.filter (fun p => p ∈ t) = t.erase q := by
      ext p
      constructor
      · intro h
        obtain ⟨hp',hpt⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨(mem_erase.mp hp').1,hpt⟩
      intro h
      exact mem_filter.mpr ⟨Finset.erase_subset_erase _ (hm.1 _ ht').1 h,
        (mem_erase.mp h).2⟩
    rw [he,card_erase_of_mem (hp _ ht'),(hm.1 _ ht').2.1]
  have h (p : Point) (hp' : p ∈ W) : 5 ≤
      (ts.toFinset.filter fun t => p ∈ t).card +
        ((if p ∈ F then 1 else 0) + (if p ∈ F then 1 else 0)) := by
    have h' := (h5 p hp').trans (one_degree hv hm hp hp')
    have hiff : p ∈ F ↔ (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y) := by
      unfold F
      rw [mem_filter]
      exact and_iff_right hp'
    simp only [hiff]
    split <;> rename_i e <;> simpa [e] using h'
  have hf : W.filter (fun p => p ∈ F) = F := by
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (filter_subset _ _)]
  have hw : W.card = V.card - 1 := card_erase_of_mem hq
  change V.card ≤ F.card + 8 at hs
  have hsum : (∑ p ∈ W, ((ts.toFinset.filter fun t => p ∈ t).card +
        ((if p ∈ F then 1 else 0) + (if p ∈ F then 1 else 0)))) = ts.length * 3 + (F.card + F.card) := by
    simp only [Finset.sum_add_distrib]
    rw [double_count W ts.toFinset (fun p t => p ∈ t),sum_const_nat hcard,
      List.toFinset_card_of_nodup hd, Finset.sum_boole (fun p => p ∈ F),hf,Nat.cast_id]
  have hlo := sum_le_sum h
  rw [hsum,sum_const_nat (m := 5) (fun _ _ => rfl)] at hlo
  let c := fun p => (ts.toFinset.filter fun t => p ∈ t).card +
        ((if p ∈ F then 1 else 0) + (if p ∈ F then 1 else 0))
  have sizes (p : Point) (hp' : p ∈ V.erase q) := h p hp'
  have hcon := full_contacts hv hm hpull (fun p hp' => by
    have x := sizes p hp'
    split_ifs at x <;> omega)
  by_cases he : ∀ p ∈ W, c p ≤ 5
  · left
    refine long_strip (F := F) hv hd hm hpull hcon (fun p => mem_filter)
      ?_ (pull_charges hv hq hm hd hpull).1 ?_
    · intro p hpf
      have y := he p (mem_filter.mp hpf).1
      simp only [c,hpf,↓reduceIte] at y
      omega
    intro p hp' _ _ _ _
    exact (Nat.le_add_right _ _).trans (he p hp')
  right
  push Not at he
  obtain ⟨e,he,hex⟩ := he
  have hlow (p : Point) (hp' : p ∈ W) : 5 + (if p = e then 1 else 0) ≤ c p := by
    split
    · subst p; omega
    exact h p hp'
  have heq : (∑ p ∈ W, (5 + (if p = e then 1 else 0))) = W.card * 5 + 1 := by
    rw [Finset.sum_add_distrib, sum_const_nat (m := 5) (fun _ _ => rfl)]
    simp [he]
  have ht : (∑ p ∈ W, c p) = ts.length * 3 + (F.card + F.card) := hsum
  have hle := sum_le_sum hlow
  rw [heq,ht] at hle
  refine ⟨by omega,by rw [List.toFinset_card_of_nodup hd];omega,e,he,?_⟩
  intro p hpm
  have hh := (Finset.sum_eq_sum_iff_of_le hlow).mp (by rw [heq,ht];omega) p hpm
  unfold c at hh
  split <;> rename_i i <;> simp only [i,↓reduceIte] at hh <;> omega

/- A four-site budget for sites whose whole star is in W.
   Count incidences once by sites and once by ordered pairs. -/
lemma deep_budget {D : Cell} {W : Finset Cell} (hl : D.card ≤ 4)
    (hb : W.card ≤ 5 + D.card)
    (h3 : ∀ t ∈ W, (D.filter fun x => x ∈ t).card ≤ 3)
    (h5 : ∀ x ∈ D, 5 ≤ (W.filter fun t => x ∈ t).card)
    (h2 : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (W.filter fun t => x ∈ t ∧ y ∈ t).card ≤ 2) :
    D.card ≤ 1 := by
  let U := fun t : Cell => D.filter fun x => x ∈ t
  have hsum := sum_le_sum h5
  rw [sum_const_nat (m := 5) (fun _ _ => rfl),double_count D W (fun x t => x ∈ t)] at hsum
  have ho (p : Point × Point) (hp : p ∈ D.offDiag) :
      (W.filter fun t => p.1 ∈ t ∧ p.2 ∈ t).card ≤ 2 := by
    obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp hp
    exact h2 _ hx _ hy hxy
  have he (t : Cell) :
      (D.offDiag.filter fun p => p.1 ∈ t ∧ p.2 ∈ t) = (U t).offDiag := by
    ext p
    simp only [U,mem_filter,Finset.mem_offDiag]
    tauto
  have hsum' := sum_le_sum ho
  rw [sum_const_nat (m := 2) (fun _ _ => rfl),
    double_count D.offDiag W (fun p t => p.1 ∈ t ∧ p.2 ∈ t)] at hsum'
  simp only [he] at hsum'
  have costs (k b : ℕ) (h : k = 2 ∧ b = 2 ∨ k = 4 ∧ b = 6) :
      k * (D.card * 5) ≤ W.card * b + D.offDiag.card * 2 := by
    have ht (t : Cell) (ht : t ∈ W) : k * (U t).card ≤ b + (U t).offDiag.card := by
      rw [Finset.offDiag_card]
      have := h3 t ht
      change (U t).card ≤ 3 at this
      have hh : (U t).card = 0 ∨ (U t).card = 1 ∨ (U t).card = 2 ∨ (U t).card = 3 := by omega
      rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
        rcases hh with h|h|h|h <;> rw [h] <;> decide
    have hc := sum_le_sum ht
    rw [← Finset.mul_sum,Finset.sum_add_distrib,sum_const_nat (m := b) (fun _ _ => rfl)] at hc
    exact (Nat.mul_le_mul_left k hsum).trans (hc.trans (Nat.add_le_add_left hsum' _))
  have a := costs 2 2 (.inl ⟨rfl,rfl⟩)
  have b := costs 4 6 (.inr ⟨rfl,rfl⟩)
  rw [Finset.offDiag_card] at a b
  by_contra! hn
  have h : D.card = 2 ∨ D.card = 3 ∨ D.card = 4 := by omega
  rcases h with h|h|h <;> rw [h] at a b hb <;> omega

/- Six rim sites use at most nineteen incidences. At least six
   are second incidences in low cells. In the tight case no high
   cell can touch the rim in two sites. -/
lemma rim_budget {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    {e : Point} (hval : ∀ p ∈ V.erase q, (ts.toFinset.filter fun t => p ∈ t).card =
      (if p ∈ F then 3 else 5) + (if p = e then 1 else 0))
    (hm6 : F.card = 6) (ht18 : ts.toFinset.card = 18) :
    5 ≤ W.card ∧ (W.card = 5 → ∀ t ∈ ts, 2 < (G t).card →
      ∀ p ∈ F, p ∈ t → ∀ r ∈ F, r ∈ t → p = r) := by
  let T := ts.toFinset
  let L := T.filter fun t => (G t).card ≤ 2
  let R := fun t : Cell => F.filter fun p => p ∈ t
  have eq : F = ((V.erase q).filter fun p =>
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y) := by
    ext p; rw [hF,mem_filter]
  have hl : 6 ≤ L.card :=
    hm6 ▸ (show F.card ≤ L.card by rw [eq]; exact many_boundary hv hm hpull hcontact hG)
  have sr : ∑ t ∈ T, (R t).card ≤ 19 := by
    unfold R
    rw [← double_count F T (fun p t => p ∈ t)]
    have eq' (p : Point) (hp : p ∈ F) :
        (T.filter fun t => p ∈ t).card = 3 + (if p = e then 1 else 0) := by
      rw [show T = ts.toFinset from rfl,hval p ((hF _).mp hp).1,if_pos hp]
    rw [Finset.sum_congr rfl eq',Finset.sum_add_distrib,
      sum_const_nat (m := 3) (fun _ _ => rfl),hm6]
    by_cases h : e ∈ F <;> simp [h]
  have ct (t : Cell) (ht : t ∈ T) :
      1 + (if t ∈ L then 1 else 0) ≤ (R t).card + (if t ∈ W then 1 else 0) := by
    have hts := mem_toFinset.mp ht
    split
    next h =>
      have hg := (mem_filter.mp h).2
      obtain ⟨u,hu,_,_,_,htu,_⟩ := two_contacts hm hcontact hts
      obtain ⟨p,hp,hpu⟩ := shared_omit (hm.1 _ hts) htu
      obtain ⟨hpf,r,hr,hrp,hrg,_⟩ := rim_edge hm hpull hcontact hG hF hts hg
        ((hG _ _).mpr ⟨hp,u,hu,htu,hpu⟩)
      have h2 : 1 < (R t).card := Finset.one_lt_card.mpr
        ⟨r,mem_filter.mpr ⟨hr,((hG _ _).mp hrg).1⟩,p,
          mem_filter.mpr ⟨hpf,hp⟩,hrp⟩
      omega
    next =>
      by_cases h : t ∈ W
      · rw [if_pos h];omega
      have hh : ∃ p ∈ F, p ∈ t := by
        by_contra hn
        exact h ((hW _).mpr ⟨hts,hn⟩)
      obtain ⟨p,hp,hpt⟩ := hh
      have h1 : 0 < (R t).card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hpt⟩⟩
      omega
  have sb : W ⊆ T := fun _ h => mem_toFinset.mpr ((hW _).mp h).1
  have el : ∑ t ∈ T, (1 + (if t ∈ L then 1 else 0)) = 18 + L.card := by
    rw [Finset.sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),
      Nat.mul_one,Finset.sum_boole,Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (show L ⊆ T from filter_subset _ _)]
    simp [T,ht18]
  have er : ∑ t ∈ T, ((R t).card + (if t ∈ W then 1 else 0)) =
      (∑ t ∈ T, (R t).card) + W.card := by
    rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sb]
    simp
  have hsum := sum_le_sum ct
  rw [el,er] at hsum
  refine ⟨by omega,?_⟩
  intro hc t ht h3 p hp hpt r hr hrt
  have he := (Finset.sum_eq_sum_iff_of_le ct).mp (by rw [el,er];omega) t
    (mem_toFinset.mpr ht)
  rw [if_neg (show t ∉ L from fun h => h3.not_ge (mem_filter.mp h).2)] at he
  exact Finset.card_le_one.mp (show (R t).card ≤ 1 by omega)
    p (mem_filter.mpr ⟨hp,hpt⟩) r (mem_filter.mpr ⟨hr,hrt⟩)

lemma two_label_unique {V : Cell} {ts : List Cell} {q x p r : Point} {S : Finset Cell}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (low : 1 < S.card) (xq : x ≠ q) (pq : p ≠ q) (rq : r ≠ q) (px : p ≠ x) (rx : r ≠ x)
    (hit : ∀ t ∈ S, t ∈ ts ∧ x ∈ t ∧ p ∈ t ∧ r ∈ t) : p = r := by
  by_contra hrp
  obtain ⟨a,ha,b,hb,hne⟩ := Finset.one_lt_card.mp low
  have eq (t : Cell) (ht : t ∈ S) : ({q,x,p,r} : Cell) = t := by
    obtain ⟨hts,hxt,hpt,hrt⟩ := hit _ ht
    apply eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,hpull _ hts,hxt,hpt,hrt]
    have h4 : ({q,x,p,r} : Cell).card = 4 := Finset.card_eq_four.mpr
      ⟨q,x,p,r,Ne.symm xq,Ne.symm pq,Ne.symm rq,Ne.symm px,Ne.symm rx,hrp,rfl⟩
    rw [(hm.1 _ hts).2.1,h4]
  exact hne ((eq _ ha).symm.trans (eq _ hb))

/- Except at one site, each non-deep star contains at most
   two inner cells. Two occurrences at the rim alone force the
   very same two high cells through the exceptional rim site. -/
lemma one_exception {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    (hcontact : ∀ t ∈ ts, ∀ p ∈ t, ∃ u ∈ ts, ShareTriangle t u ∧ p ∈ u)
    {G : Cell → Cell} (hG : ∀ t a, a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    {X : Cell} (hX : ∀ x, x ∈ X ↔ x ∈ V.erase q ∧ x ∉ F)
    {D : Cell} (hD : ∀ x, x ∈ D ↔ x ∈ X ∧ ∀ t ∈ ts, x ∈ t → t ∈ W)
    {e : Point} (hval : ∀ p ∈ V.erase q, (ts.toFinset.filter fun t => p ∈ t).card =
      (if p ∈ F then 3 else 5) + (if p = e then 1 else 0))
    (hxn : X.Nonempty) :
    ∃ b ∈ X, (e ∈ X → e = b) ∧ ∀ x ∈ X, (W.filter fun t => x ∈ t).card ≤
      2 + (if x ∈ D then 3 else 0) + (if x = b then 1 else 0) := by
  let S := fun x : Point => ts.toFinset.filter fun t => x ∈ t
  let U := fun x : Point => S x \ W
  let H := fun p : Point => (S p).filter fun t => 2 < (G t).card
  have isU (x : Point) (t : Cell) : t ∈ U x ↔
      (t ∈ ts ∧ x ∈ t) ∧ ∃ p ∈ F, p ∈ t := by
    simp only [U,S,Finset.mem_sdiff,mem_filter,mem_toFinset,hW]
    exact ⟨fun h => ⟨h.1,Classical.byContradiction fun hn => h.2 ⟨h.1.1,hn⟩⟩,
      fun h => ⟨h.1,fun hn => hn.2 h.2⟩⟩
  have bound (p : Point) (hp : p ∈ F) : (H p).card + 2 ≤ (S p).card := by
    have hbb := (hF _).mp hp
    have low := boundary_twice hv hm hpull hcontact hG hbb.1 hbb.2
    let R := (ts.toFinset.filter fun t => (G t).card ≤ 2).filter fun t => p ∈ G t
    have hdis : Disjoint (H p) R := by
      apply Finset.disjoint_left.mpr
      exact fun t ht hr => (mem_filter.mp ht).2.not_ge
        (mem_filter.mp (mem_filter.mp hr).1).2
    have sub : H p ∪ R ⊆ S p := by
      refine Finset.union_subset (filter_subset _ _) ?_
      intro t ht
      obtain ⟨h,hp'⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,((hG _ _).mp hp').1⟩
    have h := card_le_card sub
    rw [Finset.card_union_of_disjoint hdis] at h
    exact le_trans (Nat.add_le_add_left low _) h
  have pair (x : Point) (hx : x ∈ X) (hn : x ∉ D) :
      2 ≤ (U x).card ∧ ((U x).card = 2 → e ∈ F ∧ H e = U x) := by
    obtain ⟨hxq,hxf⟩ := (hX _).mp hx
    have xq := (mem_erase.mp hxq).1
    have nx : ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g x = 0 ∧ ∀ y ∈ V, 0 ≤ g y :=
      fun h => hxf ((hF _).mpr ⟨hxq,h⟩)
    have un : (U x).Nonempty := by
      by_contra! h
      apply hn
      refine (hD _).mpr ⟨hx,fun t ht hxt => ?_⟩
      by_contra hh
      exact (Finset.eq_empty_iff_forall_notMem.mp h t)
        (Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_toFinset.mpr ht,hxt⟩,hh⟩)
    obtain ⟨t,ht⟩ := un
    obtain ⟨⟨hts,hxt⟩,p,hp,hpt⟩ := (isU _ _).mp ht
    have pq := (mem_erase.mp ((hF _).mp hp).1).1
    have px : p ≠ x := fun h => hxf (h ▸ hp)
    have key (r : Point) (hr : r ∈ F) (a : Cell) (ha : a ∈ U x) (hra : r ∈ a) :
        1 < ((U x).filter fun u => r ∈ u).card := by
      obtain ⟨⟨has,hxa⟩,_⟩ := (isU _ _).mp ha
      obtain ⟨v,hv',hne,_,hxv,hrv⟩ := radial_mate hm hpull xq
        (mem_erase.mp ((hF _).mp hr).1).1 (fun h => hxf (h ▸ hr)) nx has hxa hra
      exact Finset.one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,hra⟩,v,
        mem_filter.mpr ⟨(isU _ _).mpr ⟨⟨hv',hxv⟩,r,hr,hrv⟩,hrv⟩,hne⟩
    have low : 1 < (U x).card := lt_of_lt_of_le (key p hp t ht hpt)
      (Finset.card_filter_le _ _)
    refine ⟨low,?_⟩
    intro hc
    have every (r : Point) (hr : r ∈ F) (a : Cell) (ha : a ∈ U x) (hra : r ∈ a) :
        ∀ u ∈ U x, r ∈ u := by
      have h := key r hr a ha hra
      have he : (U x).filter (fun u => r ∈ u) = U x :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      exact fun u hu => (mem_filter.mp (show u ∈ (U x).filter fun v => r ∈ v by rw [he];exact hu)).2
    have allp := every p hp t ht hpt
    have sub : U x ⊆ H p := by
      intro a ha
      obtain ⟨⟨has,hxa⟩,_⟩ := (isU _ _).mp ha
      have hpa := allp _ ha
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_toFinset.mpr has,hpa⟩,?_⟩
      by_contra! hl
      obtain ⟨v,hv',hav,hpv⟩ := extra_port hm hpull nx has hxa hpa pq px
      obtain ⟨_,r,hr,hrp,hrg,_⟩ := rim_edge hm hpull hcontact hG hF has hl
        ((hG _ _).mpr ⟨hpa,v,hv',hav,hpv⟩)
      have er := every r hr a ha ((hG _ _).mp hrg).1
      apply hrp
      exact two_label_unique hm hpull low xq
        (mem_erase.mp ((hF _).mp hr).1).1 pq (fun h => hxf (h ▸ hr)) px
        (fun u hu => ⟨((isU _ _).mp hu).1.1,((isU _ _).mp hu).1.2,er _ hu,allp _ hu⟩)
    have c := bound p hp
    have hh := card_le_card sub
    have hpv : (S p).card = 3 + (if p = e then 1 else 0) :=
      (hval p ((hF _).mp hp).1).trans (by rw [if_pos hp])
    have he : p = e := by by_contra h; rw [if_neg h] at hpv; omega
    subst p
    rw [if_pos rfl] at hpv
    exact ⟨hp,(eq_of_subset_of_card_le sub (by omega)).symm⟩
  have site : ∃ b ∈ X, (e ∈ X → e = b) ∧
      ∀ x ∈ X, x ∉ D → (U x).card = 2 → x = b := by
    by_cases h : ∃ x ∈ X, x ∉ D ∧ (U x).card = 2
    · obtain ⟨b,hb,hn,hc⟩ := h
      obtain ⟨he,heq⟩ := (pair b hb hn).2 hc
      have hb' := (hX _).mp hb
      refine ⟨b,hb,fun h => False.elim (((hX _).mp h).2 he),?_⟩
      intro x hx hx' hc'
      obtain ⟨_,heq'⟩ := (pair x hx hx').2 hc'
      obtain ⟨hxv,hxf⟩ := (hX _).mp hx
      have same : U b = U x := heq.symm.trans heq'
      apply two_label_unique (S := U b) hm hpull (by omega)
        (mem_erase.mp ((hF _).mp he).1).1 (mem_erase.mp hxv).1
        (mem_erase.mp hb'.1).1 (fun eq => hxf (eq.symm ▸ he))
        (fun eq => hb'.2 (eq.symm ▸ he))
      intro t ht
      have hh := ((isU _ _).mp ht).1
      exact ⟨hh.1,(mem_filter.mp (mem_filter.mp
        (show t ∈ H e by rw [heq];exact ht)).1).2,
        ((isU _ _).mp (show t ∈ U x by rw [← same];exact ht)).1.2,hh.2⟩
    have hnone (x : Point) (hx : x ∈ X) (hn : x ∉ D) (hc : (U x).card = 2) :=
      h ⟨x,hx,hn,hc⟩
    by_cases he : e ∈ X
    · exact ⟨e,he,fun _ => rfl,fun _ hx hn hc => False.elim (hnone _ hx hn hc)⟩
    obtain ⟨b,hb⟩ := hxn
    exact ⟨b,hb,fun h => False.elim (he h),fun _ hx hn hc => False.elim (hnone _ hx hn hc)⟩
  obtain ⟨b,hb,hbe,hb'⟩ := site
  refine ⟨b,hb,hbe,?_⟩
  intro x hx
  obtain ⟨hxv,hxf⟩ := (hX _).mp hx
  have hs : (S x).card = 5 + (if x = e then 1 else 0) :=
    (hval x hxv).trans (by rw [if_neg hxf])
  have hcut : (U x).card + (W.filter fun t => x ∈ t).card = (S x).card := by
    have h : W.filter (fun t => x ∈ t) = S x ∩ W := by
      ext t
      simp only [mem_inter,S,mem_filter,mem_toFinset,hW]
      tauto
    rw [h]
    exact Finset.card_sdiff_add_card_inter _ _
  have hx' : x = e → x = b := by rintro rfl; exact hbe hx
  by_cases hd : x ∈ D
  · rw [if_pos hd]
    by_cases he : x = e
    · rw [if_pos he] at hs
      rw [if_pos (hx' he)]
      omega
    rw [if_neg he] at hs
    omega
  rw [if_neg hd]
  have hl := (pair x hx hd).1
  by_cases hh : (U x).card = 2
  · have hn : x ≠ e := fun h => hxf (h.symm ▸ ((pair x hx hd).2 hh).1)
    rw [if_pos (hb' x hx hd hh)]
    rw [if_neg hn] at hs
    omega
  by_cases he : x = e
  · rw [if_pos he] at hs
    rw [if_pos (hx' he)]
    omega
  rw [if_neg he] at hs
  omega

lemma inner_sites {V : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts)
    {F : Cell} {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    {X : Cell} (hX : ∀ x, x ∈ X ↔ x ∈ V.erase q ∧ x ∉ F)
    {t : Cell} (ht : t ∈ W) : X.filter (fun x => x ∈ t) = t.erase q := by
  obtain ⟨ht',hn⟩ := (hW _).mp ht
  ext x
  rw [mem_filter,hX,mem_erase,mem_erase]
  exact ⟨fun h => ⟨h.1.1.1,h.2⟩,fun h => ⟨⟨⟨h.1,(hm.1 _ ht').1 h.2⟩,
    fun he => hn ⟨x,he,h.2⟩⟩,h.2⟩⟩

/- The interface of the inner and outer cells uses at least three
   sites. Transfer the cut once more around either shared spoke. -/
lemma deep_count {V : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    {X : Cell} (hX : ∀ x, x ∈ X ↔ x ∈ V.erase q ∧ x ∉ F)
    {D : Cell} (hD : ∀ x, x ∈ D ↔ x ∈ X ∧ ∀ t ∈ ts, x ∈ t → t ∈ W)
    {e : Point} (hval : ∀ p ∈ V.erase q, (ts.toFinset.filter fun t => p ∈ t).card =
      (if p ∈ F then 3 else 5) + (if p = e then 1 else 0))
    (h7 : X.card = 7) (h5 : 5 ≤ W.card)
    {b : Point} (hb : b ∈ X) (bu : ∀ x ∈ X, (W.filter fun t => x ∈ t).card ≤
      2 + (if x ∈ D then 3 else 0) + (if x = b then 1 else 0))
    (hfn : F.Nonempty) :
    D.card ≤ 1 ∧ (D.card = 0 → ∀ x ∈ X, x ≠ b → (W.filter fun t => x ∈ t).card = 2) := by
  have sd : D ⊆ X := fun x hx => ((hD _).mp hx).1
  have h3 (t : Cell) (ht : t ∈ W) : (X.filter fun x => x ∈ t).card = 3 := by
    have ht' := ((hW _).mp ht).1
    rw [inner_sites hm hW hX ht,card_erase_of_mem (hpull _ ht'),(hm.1 _ ht').2.1]
  have he : ∑ x ∈ X, (W.filter fun t => x ∈ t).card = W.card * 3 := by
    rw [double_count X W (fun x t => x ∈ t),sum_const_nat h3]
  have hsum : (∑ x ∈ X, (2 + (if x ∈ D then 3 else 0) + (if x = b then 1 else 0) : ℕ)) =
      15 + D.card * 3 := by
    have hf : X.filter (fun x => x ∈ D) = D := by
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨sd h,h⟩⟩
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.sum_filter,← Finset.sum_filter,hf,sum_const_nat (m := 2) (fun _ _ => rfl),
      sum_const_nat (m := 3) (fun _ _ => rfl),Finset.filter_eq' _ b,if_pos hb,h7]
    simp only [Finset.sum_singleton]; omega
  have hle := sum_le_sum bu
  rw [he,hsum] at hle
  refine ⟨?_,?_⟩
  · have hl : D.card ≤ 4 := by
      obtain ⟨p,hp⟩ := hfn
      obtain ⟨c,hc⟩ := card_pos.mp
        (show 0 < (ts.toFinset.filter fun t => p ∈ t).card by
          rw [hval _ ((hF _).mp hp).1,if_pos hp]; omega)
      obtain ⟨hc,hpc⟩ := mem_filter.mp hc
      have hc' := mem_toFinset.mp hc
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < W.card by omega)
      have ha' := ((hW _).mp ha).1
      obtain ⟨t,ht,u,hu,htw,hun,hs,_⟩ := star_cut hm (fun t => t ∈ W) ha' hc' ha
        (fun h => ((hW _).mp h).2 ⟨p,hp,hpc⟩)
        (subset_convexHull ℝ _ (hpull _ ha')) (subset_convexHull ℝ _ (hpull _ hc'))
      have low : 1 < ((t ∩ u).erase q).card := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hpull _ ht,hpull _ hu⟩),
          show (t ∩ u).card = 3 from hs]; decide
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp low
      simp only [mem_erase,mem_inter] at hx hy
      have nd {v w : Cell} {r : Point} (hr : r ≠ q) (hv : v ∈ W) (hw : w ∈ ts)
          (hn : w ∉ W) (hrv : r ∈ v) (hrw : r ∈ w) : r ∈ X \ D := by
        apply Finset.mem_sdiff.mpr
        exact ⟨(hX _).mpr ⟨mem_erase.mpr ⟨hr,(hm.1 _ ((hW _).mp hv).1).1 hrv⟩,
          fun h => ((hW _).mp hv).2 ⟨r,h,hrv⟩⟩,fun h => hn (((hD _).mp h).2 _ hw hrw)⟩
      have nx := nd hx.1 htw hu hun hx.2.1 hx.2.2
      have ny := nd hy.1 htw hu hun hy.2.1 hy.2.2
      have h := (hX _).mp (Finset.mem_sdiff.mp nx).1
      obtain ⟨z,hzy,hzq,hzx,v,_,w,hw,hvw,hwn,_,_,_,hzv,hzw⟩ :=
        radial_again hm hpull hx.1 hy.1 (Ne.symm hxy) (fun he => h.2 ((hF _).mpr ⟨h.1,he⟩))
          (B := fun t => t ∈ W) ht hx.2.1 hy.2.1 htw hu hx.2.2 hy.2.2 hun
      have low' : 2 < (X \ D).card := Finset.two_lt_card.mpr
        ⟨z,nd hzq hvw hw hwn hzv hzw,x,nx,y,ny,hzx,hzy,hxy⟩
      rw [Finset.card_sdiff_of_subset sd] at low'
      omega
    apply deep_budget (D := D) (W := W) hl (by omega)
    · intro t ht
      exact (card_le_card (Finset.filter_subset_filter _ sd)).trans (h3 _ ht).le
    · intro x hx
      obtain ⟨hxv,hxf⟩ := (hX _).mp (sd hx)
      have hh : 5 ≤ (ts.toFinset.filter fun t => x ∈ t).card := by
        rw [hval _ hxv,if_neg hxf]; omega
      apply hh.trans
      apply card_le_card
      intro t ht
      obtain ⟨ht,hxt⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨((hD _).mp hx).2 _ (mem_toFinset.mp ht) hxt,hxt⟩
    intro x hx y hy hxy
    apply two_tips hm (mem_erase.mp ((hX _).mp (sd hx)).1).1
      (mem_erase.mp ((hX _).mp (sd hy)).1).1 (Ne.symm hxy)
    intro t ht
    obtain ⟨ht,hxt,hyt⟩ := mem_filter.mp ht
    have ht' := ((hW _).mp ht).1
    exact ⟨ht',hpull _ ht',hxt,hyt⟩
  intro h x hx hxb
  have heq := (Finset.sum_eq_sum_iff_of_le bu).mp (by rw [he,hsum]; omega)
  have hxn : x ∉ D := by rw [Finset.card_eq_zero.mp h];simp
  simpa [hxn,hxb] using heq x hx

/- With no deep site, the three sectors of an inner triangle
   avoiding the exceptional label would all require neighbors,
   but two neighbors already overspend their common corner. -/
lemma deep_positive {V : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    {X : Cell} (hX : ∀ x, x ∈ X ↔ x ∈ V.erase q ∧ x ∉ F)
    {D : Cell} (hD : ∀ x, x ∈ D ↔ x ∈ X ∧ ∀ t ∈ ts, x ∈ t → t ∈ W)
    {e : Point} (hval : ∀ p ∈ V.erase q, (ts.toFinset.filter fun t => p ∈ t).card =
      (if p ∈ F then 3 else 5) + (if p = e then 1 else 0))
    (h7 : X.card = 7) (h5 : 5 ≤ W.card)
    {b : Point} (hb : b ∈ X) (bu : ∀ x ∈ X, (W.filter fun t => x ∈ t).card ≤
      2 + (if x ∈ D then 3 else 0) + (if x = b then 1 else 0))
    (hbe : e ∈ X → e = b) (hfn : F.Nonempty) : D.card = 1 := by
  obtain ⟨hle,he⟩ := deep_count hm hpull hF hW hX hD hval h7 h5 hb bu hfn
  by_contra hn
  have he0 : D.card = 0 := by omega
  have h2 := he he0
  have hb3 := bu b hb
  rw [Finset.card_eq_zero.mp he0,if_neg (Finset.notMem_empty _),if_pos rfl] at hb3
  obtain ⟨t,ht,hb'⟩ := exists_mem_notMem_of_card_lt_card
    (show (W.filter fun t => b ∈ t).card < W.card by omega)
  have hnb (x : Point) (hx : x ∈ t) : x ≠ b := by
    rintro rfl
    exact hb' (mem_filter.mpr ⟨ht,hx⟩)
  have ht' := ((hW _).mp ht).1
  have hx' (x : Point) (hx : x ∈ t) (hxq : x ≠ q) : x ∈ X :=
    (mem_filter.mp (show x ∈ X.filter fun y => y ∈ t by
      rw [inner_sites hm hW hX ht]; exact mem_erase.mpr ⟨hxq,hx⟩)).1
  have another (x : Point) (hxt : x ∈ t) (hxq : x ≠ q) :
      ∃ u ∈ W, t ≠ u ∧ x ∈ u ∧ ShareTriangle t u := by
    have hx := hx' x hxt hxq
    have hc := h2 x hx (hnb _ hxt)
    obtain ⟨u,hu,hut⟩ := Finset.exists_mem_ne
      (show 1 < (W.filter fun s => x ∈ s).card by omega) t
    obtain ⟨hu,hxu⟩ := mem_filter.mp hu
    obtain ⟨hu',hn'⟩ := (hW _).mp hu
    obtain ⟨hxv,hxf⟩ := (hX _).mp hx
    have hn : ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g x = 0 ∧ ∀ y ∈ V, 0 ≤ g y :=
      fun h => hxf ((hF _).mpr ⟨hxv,h⟩)
    have hxe : x ≠ e := by rintro rfl; exact hnb _ hxt (hbe hx)
    have hs : (ts.toFinset.filter fun s => x ∈ s).card ≤ 5 := by
      rw [hval _ hxv,if_neg hxf,if_neg hxe]
    refine ⟨u,hu,Ne.symm hut,hxu,?_⟩
    obtain ⟨w,hw,hxw,h1,h2'⟩ := close_sector hm hpull hn hs ht' hxt hu' hxu
    rcases h1 with e|h1
    · subst w
      exact share_symm (h2'.resolve_left hut)
    rcases h2' with e|h2'
    · exact e.symm ▸ h1
    by_cases hi : w ∈ W
    · apply False.elim
      exact hc.le.not_gt (Finset.two_lt_card.mpr ⟨u,mem_filter.mpr ⟨hu,hxu⟩,
        t,mem_filter.mpr ⟨ht,hxt⟩,w,mem_filter.mpr ⟨hi,hxw⟩,hut,
        fun e => not_self (hm.1 _ hw) (e ▸ h2'),fun e => not_self (hm.1 _ hw) (e ▸ h1)⟩)
    obtain ⟨p,hp,hpw⟩ : ∃ p ∈ F, p ∈ w := by
      by_contra h
      exact hi ((hW _).mpr ⟨hw,h⟩)
    have hpt : p ∉ t := fun h => ((hW _).mp ht).2 ⟨p,hp,h⟩
    have hpu : p ∉ u := fun h => hn' ⟨p,hp,h⟩
    exact False.elim (hut (unique_port hm hw hu' ht' (fun e => hpu (e ▸ hpw))
      (fun e => hpt (e ▸ hpw)) hpw (shared_face (hm.1 _ hw) (share_symm h2') hpw hpu)
      (shared_face (hm.1 _ hw) (share_symm h1) hpw hpt)))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (t.erase q).card by
    rw [card_erase_of_mem (hpull _ ht'),(hm.1 _ ht').2.1];decide)
  obtain ⟨hxq,hxt⟩ := mem_erase.mp hx
  obtain ⟨u,hu,htu,_,hsu⟩ := another x hxt hxq
  obtain ⟨a,ha,hau⟩ := shared_omit (hm.1 _ ht') hsu
  have haq : a ≠ q := fun h => hau (h.symm ▸ hpull _ ((hW _).mp hu).1)
  obtain ⟨v,hv',htv,hav,hsv⟩ := another a ha haq
  have huv : u ≠ v := fun e => hau (e.symm ▸ hav)
  obtain ⟨b,hb,hbv⟩ := shared_omit (hm.1 _ ht') hsv
  obtain ⟨r,hr,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({q,a,b} : Cell).card < t.card by
      rw [(hm.1 _ ht').2.1]
      exact lt_of_le_of_lt Finset.card_le_three (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hout
  have hru := shared_face (hm.1 _ ht') hsu ha hau (mem_erase.mpr ⟨hout.2.1,hr⟩)
  have hrv := shared_face (hm.1 _ ht') hsv hb hbv (mem_erase.mpr ⟨hout.2.2,hr⟩)
  apply (h2 _ (hx' r hr hout.1) (hnb r hr)).le.not_gt
  exact Finset.two_lt_card.mpr ⟨t,mem_filter.mpr ⟨ht,hr⟩,u,mem_filter.mpr ⟨hu,hru⟩,
    v,mem_filter.mpr ⟨hv',hrv⟩,htu,htv,huv⟩

/- Every inner cell contains the unique deep site. Otherwise
   its other labels would leave at most four positions available
   for the link of the deep spoke, which has length at least five. -/
lemma deep_ring {V : Cell} {ts : List Cell} {q : Point}
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {W : Finset Cell} (hW : ∀ t, t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t)
    {X : Cell} (hX : ∀ x, x ∈ X ↔ x ∈ V.erase q ∧ x ∉ F)
    {D : Cell} (hD : ∀ x, x ∈ D ↔ x ∈ X ∧ ∀ t ∈ ts, x ∈ t → t ∈ W)
    {e : Point} (hval : ∀ p ∈ V.erase q, (ts.toFinset.filter fun t => p ∈ t).card =
      (if p ∈ F then 3 else 5) + (if p = e then 1 else 0))
    (h7 : X.card = 7) {b : Point} (bu : ∀ x ∈ X, (W.filter fun t => x ∈ t).card ≤
      2 + (if x ∈ D then 3 else 0) + (if x = b then 1 else 0))
    (hc : D.card = 1) :
    ∃ z ∈ X, ∀ t ∈ ts, t ∈ W ↔ z ∈ t := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨hzx,hd⟩ := (hD _).mp hz
  obtain ⟨hzv,hzf⟩ := (hX _).mp hzx
  have hzq := (mem_erase.mp hzv).1
  have hn : ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g z = 0 ∧ ∀ y ∈ V, 0 ≤ g y :=
    fun h => hzf ((hF _).mpr ⟨hzv,h⟩)
  refine ⟨z,hzx,fun t ht => ⟨?_,hd _ ht⟩⟩
  intro hw
  by_contra hzt
  let B := (t.erase q).erase b
  let Y := X.erase z \ B
  let S := ts.toFinset.filter fun u => z ∈ u
  have hS : 5 ≤ S.card := by
    unfold S
    rw [hval _ hzv,if_neg hzf]; omega
  have sub : B ⊆ X.erase z := by
    intro x hx
    have h := (mem_erase.mp hx).2
    refine mem_erase.mpr ⟨fun e => hzt (e ▸ (mem_erase.mp h).2),?_⟩
    rw [← inner_sites hm hW hX hw] at h
    exact (mem_filter.mp h).1
  have low : 2 ≤ B.card := by
    have h : (t.erase q).card = 3 := by
      rw [card_erase_of_mem (hpull _ ht),(hm.1 _ ht).2.1]
    unfold B
    by_cases hb : b ∈ t.erase q
    · rw [card_erase_of_mem hb,h]
    rw [Finset.erase_eq_of_notMem hb,h];decide
  have hy4 : Y.card ≤ 4 := by
    rw [show Y = X.erase z \ B by rfl,Finset.card_sdiff_of_subset sub,card_erase_of_mem hzx]
    omega
  have two (x : Point) (hx : x ∈ Y) : (S.filter fun u => x ∈ u).card ≤ 2 := by
    obtain ⟨hxz,hxx⟩ := mem_erase.mp (Finset.mem_sdiff.mp hx).1
    apply two_tips hm hzq (mem_erase.mp ((hX _).mp hxx).1).1 hxz
    intro u hu
    obtain ⟨hu,hxu⟩ := mem_filter.mp hu
    obtain ⟨hu,hzu⟩ := mem_filter.mp hu
    have hu' := mem_toFinset.mp hu
    exact ⟨hu',hpull _ hu',hzu,hxu⟩
  have lo (u : Cell) (hu : u ∈ S) : 2 ≤ (Y.filter fun x => x ∈ u).card := by
    obtain ⟨hu,hzu⟩ := mem_filter.mp hu
    have hu' := mem_toFinset.mp hu
    have huw := hd _ hu' hzu
    have h2 : ((u.erase q).erase z).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hzq,hzu⟩),
        card_erase_of_mem (hpull _ hu'),(hm.1 _ hu').2.1]
    refine h2.ge.trans (card_le_card ?_)
    intro x hx
    obtain ⟨hxz,hx⟩ := mem_erase.mp hx
    obtain ⟨hxq,hxu⟩ := mem_erase.mp hx
    rw [← inner_sites hm hW hX huw] at hx
    have hxx := (mem_filter.mp hx).1
    refine mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxz,hxx⟩,?_⟩,hxu⟩
    intro hxb
    obtain ⟨hxb,hxt⟩ := mem_erase.mp hxb
    have hxt' := (mem_erase.mp hxt).2
    have hxd : x ∉ D := fun h => hxz (Finset.card_le_one.mp hc.le _ h _ hz)
    have hh := bu x hxx
    rw [if_neg hxd,if_neg hxb] at hh
    obtain ⟨v,hv,hne,_,hzv,hxv⟩ := radial_mate hm hpull hzq hxq hxz hn hu' hzu hxu
    exact hh.not_gt (Finset.two_lt_card.mpr ⟨u,mem_filter.mpr ⟨huw,hxu⟩,
      v,mem_filter.mpr ⟨hd _ hv hzv,hxv⟩,t,mem_filter.mpr ⟨hw,hxt'⟩,hne,
      fun e => hzt (e ▸ hzu),fun e => hzt (e ▸ hzv)⟩)
  have he := sum_le_sum lo
  have he' := sum_le_sum two
  rw [sum_const_nat (m := 2) (fun _ _ => rfl),double_count S Y (fun u x => x ∈ u)] at he
  rw [sum_const_nat (m := 2) (fun _ _ => rfl)] at he'
  omega

/- The exceptional incidence may be either on the rim or in
   its complement. Both force a single link as the inner part. -/
lemma seven_pull {V : Cell} {ts : List Cell} {q : Point}
    (hv : IsVertexSet V) (hd : ts.Nodup)
    (hm : IsTetrahedralization V ts) (hpull : ∀ t ∈ ts, q ∈ t)
    {F : Cell} (hF : ∀ p, p ∈ F ↔ p ∈ V.erase q ∧
      ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g p = 0 ∧ ∀ y ∈ V, 0 ≤ g y)
    {e : Point} (hval : ∀ p ∈ V.erase q, (ts.toFinset.filter fun t => p ∈ t).card =
      (if p ∈ F then 3 else 5) + (if p = e then 1 else 0))
    (h6 : F.card = 6) (h18 : ts.toFinset.card = 18) (h7 : (V.erase q \ F).card = 7) :
    ∃ L : List Cell, L.Perm ts ∧ L.IsChain ShareTriangle := by
  let X := V.erase q \ F
  let G := fun t : Cell => t.filter fun a => ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u
  let W := ts.toFinset.filter fun t => ¬ ∃ p ∈ F, p ∈ t
  let D := X.filter fun x => ∀ t ∈ ts, x ∈ t → t ∈ W
  have hG (t : Cell) (a : Point) : a ∈ G t ↔ a ∈ t ∧ ∃ u ∈ ts, ShareTriangle t u ∧ a ∉ u :=
    mem_filter
  have hW (t : Cell) : t ∈ W ↔ t ∈ ts ∧ ¬ ∃ p ∈ F, p ∈ t := by simp [W]
  have hX (x : Point) : x ∈ X ↔ x ∈ V.erase q ∧ x ∉ F := Finset.mem_sdiff
  have hD (x : Point) : x ∈ D ↔ x ∈ X ∧ ∀ t ∈ ts, x ∈ t → t ∈ W := mem_filter
  have hcon := full_contacts hv hm hpull (fun p hp => by rw [hval _ hp]; split <;> omega)
  have hfn := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨h5,hclean⟩ := rim_budget hv hm hpull hcon hG hF hW hval h6 h18
  obtain ⟨b,hb,hbe,bu⟩ := one_exception hv hm hpull hcon hG hF hW hX hD hval
    (card_pos.mp (show 0 < (V.erase q \ F).card by omega))
  have hc := deep_positive hm hpull hF hW hX hD hval h7 h5 hb bu hbe hfn
  obtain ⟨z,hz,hw⟩ := deep_ring hm hpull hF hW hX hD hval h7 bu hc
  obtain ⟨hzv,hzf⟩ := (hX _).mp hz
  refine join_strip hv hd hm hpull hcon hF hG hfn ?_ (.inr ⟨z,hzv,?_⟩)
  · by_cases he : z = e
    · have hlen (p : Point) (hp : p ∈ F) : (ts.toFinset.filter fun t => p ∈ t).card ≤ 3 := by
        have hpe : p ≠ e := fun h => hzf ((h.trans he.symm) ▸ hp)
        rw [hval _ ((hF _).mp hp).1,if_pos hp,if_neg hpe]
      exact fun t ht hh p hp hpt r hr hrt =>
        narrow_corner hv hm hpull hcon hG hF hlen ht hh hp hpt hr hrt
    have eq : W = ts.toFinset.filter fun t => z ∈ t := by
      ext t
      rw [hW,mem_filter,mem_toFinset]
      exact ⟨fun h => ⟨h.1,(hw _ h.1).mp ((hW _).mpr h)⟩,
        fun h => (hW _).mp ((hw _ h.1).mpr h.2)⟩
    apply hclean
    rw [eq,hval z hzv,if_neg hzf,if_neg he]
  exact fun t ht => ⟨fun hn => (hw _ ht).mp ((hW _).mpr ⟨ht,hn⟩),
    fun h => ((hW _).mp ((hw _ ht).mpr h)).2⟩

/-! ### The three remaining questions

In all questions E lists true edge neighbors. The first bound on the
number of cofacial partners excludes the cases with at most two noncofacial partners.
In the two degree-five questions at least seven noncofacial partners
are required at every vertex.
Every vertex must lie at distance one or two from a different site with
at least six cofacial partners in this same cofacial graph. P is the part covered by a path, and L is the list of missing
cells. Each missing cell is a cone at q over a triangle strictly visible
in the deletion. Three obstacles must be present simultaneously.

* Even after reordering P, no contact is available at an end.
* Two paths partitioning P cannot end at contacts of the same
  missing cell or of two neighboring missing cells.
* In every cross face an interior diagonal meets the triangle
  on the three complementary vertices of the incident pair.

For a double omission, and for any degree-four case, the cells
of P incident with q can be required to lie on just five sites.
They all contain the same segment qs, which is not a polytope
edge. No two contacts on one missing cell share a triangle,
and different missing cells have disjoint sets of contacts in P.
Each component of omissions has a cell with a stronger property.
There is an interior edge J in its base such that for every further
site z around J the triangle on z and the opposite edge meets J.
The general component lemma works with arbitrary omission counts.
The condition for a single omission also uses cofaciality in place
of true adjacency. It applies whenever all three other vertices are
cofacial with a vertex opposite a contact.
A reconfiguration may change the whole mesh and path. -/

/- Choose a degree-four vertex and release a single missing cell. It suffices to obtain a one-cell
   omission with a usable end, an unobstructed cross face or a
   violation of the link condition above. The missing cell can change. -/

def H1 : Prop :=
  ∀ V : Cell, IsVertexSet V → 12 ≤ V.card →
  let E := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a))
  let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
  (∀ z ∈ V, (F z).card + 4 ≤ V.card) →
  (∀ z ∈ V, ∃ a ∈ insert z (F z), ∃ b ∈ insert a (F a), b ≠ z ∧ 6 ≤ (F b).card) →
  (∀ z ∈ V, 4 ≤ (E z).card) →
  (∃ z ∈ V, (E z).card = 4) → ∃ q ∈ V, (E q).card = 4 ∧
  let N := fun (P : List Cell) v => P.toFinset.filter (ShareTriangle v)
  let I := fun J : Cell => ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p
  let B := fun (P : List Cell) v =>
    (∀ t ∈ N P v, ∃ J ⊆ v ∩ t, J.card = 2 ∧ I J ∧ (region J ∩ region ((v ∪ t) \ J)).Nonempty) ∧
    ((N P v).card = 2 ∨ (∃ a ∈ v, v.erase a ⊆ F a ∧ ∃ t ∈ N P v, a ∉ t) →
      ∃ J ⊆ v, J.card = 2 ∧ I J ∧ ∀ r ∈ P, J ⊆ r → ∀ z ∈ r, z ∉ v →
        (region J ∩ region (insert z (v \ J))).Nonempty)
  ∀ (P : List Cell) (v : Cell),
  let n := (N P v).card
  n = 2 →
  (∀ x ∈ P, ∀ y ∈ P, ShareTriangle x v → ShareTriangle y v → ¬ ShareTriangle x y) →
  (∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ E q ∧
      ∀ y ∈ P, q ∈ y → s ∈ y ∧ y ⊆ insert q t) →
  IsTetrahedralization V (P ++ [v]) → (P ++ [v]).Nodup → P.IsChain ShareTriangle →
  q ∈ v → v.erase q ⊆ E q →
  (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p) →
  (∀ K : List Cell, K.Perm P → K.IsChain ShareTriangle →
    ∀ t ∈ K.head?, ¬ ShareTriangle t v) →
  (∀ x y : Cell, ShareTriangle x v → ShareTriangle y v →
    ∀ A D : List Cell, (A ++ x :: y :: D).Perm P →
      (A ++ [x]).IsChain ShareTriangle → (y :: D).IsChain ShareTriangle → False) →
  B P v →
  ∃ (K : List Cell) (x : Cell), IsTetrahedralization V (K ++ [x]) ∧
    (K ++ [x]).Nodup ∧ K.IsChain ShareTriangle ∧
    ((∃ t ∈ K.head?, ShareTriangle t x) ∨ ¬ B K x)

/- Release one missing cell at a degree-five site in the absence
   of degree-four sites. The local star may be much larger. -/

def H2 : Prop :=
  ∀ V : Cell, IsVertexSet V → 15 ≤ V.card →
  let E := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a))
  let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
  (∀ z ∈ V, (F z).card + 8 ≤ V.card) →
  (∀ z ∈ V, ∃ a ∈ insert z (F z), ∃ b ∈ insert a (F a), b ≠ z ∧ 6 ≤ (F b).card) →
  (∀ z ∈ V, 5 ≤ (E z).card) → 12 ≤ (V.filter fun z => (E z).card = 5).card →
  ∀ q ∈ V, (E q).card = 5 →
  let N := fun (P : List Cell) v => P.toFinset.filter (ShareTriangle v)
  let I := fun J : Cell => ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p
  let B := fun (P : List Cell) v =>
    (∀ t ∈ N P v, ∃ J ⊆ v ∩ t, J.card = 2 ∧ I J ∧ (region J ∩ region ((v ∪ t) \ J)).Nonempty) ∧
    ((N P v).card = 2 ∨ (∃ a ∈ v, v.erase a ⊆ F a ∧ ∃ t ∈ N P v, a ∉ t) →
      ∃ J ⊆ v, J.card = 2 ∧ I J ∧ ∀ r ∈ P, J ⊆ r → ∀ z ∈ r, z ∉ v →
        (region J ∩ region (insert z (v \ J))).Nonempty)
  ∀ (P : List Cell) (v : Cell),
  let n := (N P v).card
  2 ≤ n → n ≤ 3 →
  IsTetrahedralization V (P ++ [v]) → (P ++ [v]).Nodup → P.IsChain ShareTriangle →
  q ∈ v → v.erase q ⊆ E q →
  (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p) →
  (∀ K : List Cell, K.Perm P → K.IsChain ShareTriangle →
    ∀ t ∈ K.head?, ¬ ShareTriangle t v) →
  (∀ x y : Cell, ShareTriangle x v → ShareTriangle y v →
    ∀ A D : List Cell, (A ++ x :: y :: D).Perm P →
      (A ++ [x]).IsChain ShareTriangle → (y :: D).IsChain ShareTriangle → False) →
  B P v →
  ∃ (K : List Cell) (x : Cell), IsTetrahedralization V (K ++ [x]) ∧
    (K ++ [x]).Nodup ∧ K.IsChain ShareTriangle ∧
    ((∃ t ∈ K.head?, ShareTriangle t x) ∨ ¬ B K x)

/- Reduce a two-cell omission. All true degrees are at least five
   in this question. One may pick any favorable degree-five vertex
   among at least twelve candidates. The two possible contact
   counts depend on whether the missing cells share a triangle.
   The new missing list may be empty or keep either cell. -/

def H3 : Prop :=
  ∀ V : Cell, IsVertexSet V → 15 ≤ V.card →
  let E := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a))
  let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
  (∀ z ∈ V, (F z).card + 8 ≤ V.card) →
  (∀ z ∈ V, ∃ a ∈ insert z (F z), ∃ b ∈ insert a (F a), b ≠ z ∧ 6 ≤ (F b).card) →
  (∀ z ∈ V, 5 ≤ (E z).card) → 12 ≤ (V.filter fun z => (E z).card = 5).card →
  ∃ q ∈ V, (E q).card = 5 ∧ ∀ (P : List Cell) (v w : Cell),
  let L := [v,w]
  let T := ShareTriangle
  let c := fun s => (P.toFinset.filter (T s)).card
  (if T v w then c v + c w = 3 else c v = 2 ∧ c w = 2) →
  (∀ v ∈ L, ∀ w ∈ L, ∀ x ∈ P, T x v → T x w → v = w) →
  (∀ v ∈ L, ∀ x ∈ P, ∀ y ∈ P, T x v → T y v → ¬ T x y) →
  (∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ E q ∧
      ∀ y ∈ P, q ∈ y → s ∈ y ∧ y ⊆ insert q t) →
  IsTetrahedralization V (P ++ L) → (P ++ L).Nodup → P.IsChain T →
  (∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ E q ∧
    (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p)) →
  (∀ K : List Cell, K.Perm P → K.IsChain T →
    ∀ t ∈ K.head?, ∀ v ∈ L, ¬ T t v) →
  (∀ x y : Cell, ∀ v ∈ L, ∀ w ∈ L, T x v → T y w →
      (v = w ∨ T v w) → ∀ A B : List Cell, (A ++ x :: y :: B).Perm P →
        (A ++ [x]).IsChain T → (y :: B).IsChain T → False) →
  (∀ v ∈ L, ∀ t ∈ P, T v t → ∃ J ⊆ v ∩ t, J.card = 2 ∧
      (region J ∩ region ((v ∪ t) \ J)).Nonempty ∧
      (¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p)) →
  (∀ u ∈ L, ∃ v ∈ L, (u = v ∨ T u v) ∧ ∃ J ⊆ v.erase q, J.card = 2 ∧
    (¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p) ∧
    ∀ r ∈ P ++ L, J ⊆ r → ∀ z ∈ r, z ∉ v → (region J ∩ region (insert z (v \ J))).Nonempty) →
  ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain T ∧ R.Sublist L ∧ R.length < L.length

lemma nearby_six {V : Cell} (hv : IsVertexSet V)
    (hbad : ¬ ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle) :
    let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
    ∀ z ∈ V, ∃ a ∈ insert z (F z), ∃ b ∈ insert a (F a), b ≠ z ∧ 6 ≤ (F b).card := by
  intro F z hz
  by_contra! h
  apply hbad
  apply punctured_radius hv hz
  change ∀ a ∈ insert z (F z), ∀ b ∈ insert a (F a), b ≠ z → (F b).card ≤ 5
  intro a ha b hb hn
  have := h a ha b hb hn
  omega

lemma wide_horizon {V : Cell} (hv : IsVertexSet V)
    (hbad : ¬ ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle)
    (h5 : ∀ z ∈ V, 5 ≤ ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a)).card) :
    15 ≤ V.card ∧ ∀ z ∈ V, ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y)).card + 8 ≤ V.card := by
  let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
  have hi (z : Point) (hz : z ∈ V) : (F z).card + 8 ≤ V.card ∧
      ((F z).card = 6 → 15 ≤ V.card) := by
    by_cases h : V.card ≤ (F z).card + 8
    · obtain ⟨ts,hm,he,hd,hp⟩ := pull_mesh hv hz
      have hn (hl : ∃ L : List Cell, L.Perm ts ∧ L.IsChain ShareTriangle) : False := by
        obtain ⟨L,hl,hc⟩ := hl
        exact hbad ⟨L,mesh_perm hl.symm hm,fun e => he (hl.symm.trans (by rw [e])).eq_nil,
          hl.nodup_iff.mpr hd,hc⟩
      obtain ⟨hn',ht,e,_,hval⟩ := (pull_surplus hv hm hp hz hd
        (fun _ h => h5 _ (mem_erase.mp h).2) h).resolve_left hn
      change V.card = (F z).card + 8 at hn'
      change ts.toFinset.card = (F z).card + 12 at ht
      refine ⟨hn'.ge,fun h6 => False.elim (hn ?_)⟩
      apply seven_pull (F := F z) (e := e) hv hd hm hp (fun _ => mem_filter)
        hval h6 (by omega)
      rw [Finset.card_sdiff_of_subset (show F z ⊆ V.erase z from filter_subset _ _),
        card_erase_of_mem hz]
      omega
    omega
  have hmem (p : Point) (hp : p ∈ V) : insert p (F p) ⊆ V :=
    Finset.insert_subset hp ((filter_subset _ _).trans (erase_subset _ _))
  obtain ⟨q,hq⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < 4 by decide) (vertex_count hv))
  obtain ⟨a,ha,b,hb,_,hb6⟩ := nearby_six hv hbad q hq
  have hb' : b ∈ V := hmem a (hmem q hq ha) hb
  change 6 ≤ (F b).card at hb6
  obtain ⟨hb8,hb15⟩ := hi b hb'
  exact ⟨by omega,fun z hz => (hi z hz).1⟩

lemma two_remain {V : Cell} (hV : IsVertexSet V) (h12 : 12 ≤ V.card)
    (ih : ∀ W ⊂ V, IsVertexSet W → ∃ L : List Cell, IsTetrahedralization W L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle)
    (hbad : ¬ ∃ L : List Cell, IsTetrahedralization V L ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain ShareTriangle)
    {q : Point} (hq : q ∈ V) (hdeg : ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)).card ≤ 5)
    (hsingle :
     let E := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a))
     let F := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ y ∈ V, 0 ≤ g y))
     let N := fun (P : List Cell) v => P.toFinset.filter (ShareTriangle v)
     let I := fun J : Cell => ¬ ∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ (∀ p ∈ J, g p = 0) ∧ ∀ p ∈ V, 0 ≤ g p
     let B := fun (P : List Cell) v =>
       (∀ t ∈ N P v, ∃ J ⊆ v ∩ t, J.card = 2 ∧ I J ∧ (region J ∩ region ((v ∪ t) \ J)).Nonempty) ∧
       ((N P v).card = 2 ∨ (∃ a ∈ v, v.erase a ⊆ F a ∧ ∃ t ∈ N P v, a ∉ t) →
         ∃ J ⊆ v, J.card = 2 ∧ I J ∧ ∀ r ∈ P, J ⊆ r → ∀ z ∈ r, z ∉ v →
           (region J ∩ region (insert z (v \ J))).Nonempty)
     ∀ (P : List Cell) (v : Cell),
     let n := (N P v).card
     2 ≤ n → n ≤ 3 →
     ((E q).card = 4 → n = 2 ∧
         (∀ x ∈ P, ∀ y ∈ P, ShareTriangle x v → ShareTriangle y v → ¬ ShareTriangle x y) ∧
         ∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ E q ∧
         ∀ y ∈ P, q ∈ y → s ∈ y ∧ y ⊆ insert q t) →
     IsTetrahedralization V (P ++ [v]) → (P ++ [v]).Nodup → P.IsChain ShareTriangle →
     q ∈ v → v.erase q ⊆ E q →
     (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p) →
     (∀ K : List Cell, K.Perm P → K.IsChain ShareTriangle →
       ∀ t ∈ K.head?, ¬ ShareTriangle t v) →
     (∀ x y : Cell, ShareTriangle x v → ShareTriangle y v →
       ∀ A D : List Cell, (A ++ x :: y :: D).Perm P →
         (A ++ [x]).IsChain ShareTriangle → (y :: D).IsChain ShareTriangle → False) →
     B P v →
     ∃ (K : List Cell) (x : Cell), IsTetrahedralization V (K ++ [x]) ∧
       (K ++ [x]).Nodup ∧ K.IsChain ShareTriangle ∧
       ((∃ t ∈ K.head?, ShareTriangle t x) ∨ ¬ B K x)) :
    ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)).card = 5 ∧ ∃ (P : List Cell) (v w : Cell),
    let L := [v,w]
    (if ShareTriangle v w then
      (P.toFinset.filter fun t => ShareTriangle v t).card + (P.toFinset.filter fun t => ShareTriangle w t).card = 3
    else (P.toFinset.filter fun t => ShareTriangle v t).card = 2 ∧ (P.toFinset.filter fun t => ShareTriangle w t).card = 2) ∧
    (∀ v ∈ L, ∀ w ∈ L, ∀ x ∈ P, ShareTriangle x v → ShareTriangle x w → v = w) ∧
    (∀ v ∈ L, ∀ x ∈ P, ∀ y ∈ P, ShareTriangle x v → ShareTriangle y v → ¬ ShareTriangle x y) ∧
    (∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
          ∀ y ∈ P, q ∈ y → s ∈ y ∧ y ⊆ insert q t) ∧
    IsTetrahedralization V (P ++ L) ∧ (P ++ L).Nodup ∧
      P ≠ [] ∧ P.IsChain ShareTriangle ∧
    (∀ v ∈ L, q ∈ v ∧ v.erase q ⊆ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
        (∃ f : Point →ᵃ[ℝ] ℝ, f q < 0 ∧ (∀ p ∈ v.erase q, f p = 0) ∧ ∀ p ∈ V.erase q, 0 ≤ f p)) ∧
    (¬ ∃ K R : List Cell, IsTetrahedralization V (K ++ R) ∧ (K ++ R).Nodup ∧
      K ≠ [] ∧ K.IsChain ShareTriangle ∧ R.Sublist L ∧ R.length < L.length) := by
  have hW := full_deletion hV hq (by omega)
  obtain ⟨B,U,P,L,hm₀,hout,hle,ho₀,hm,hd,hpn,hc,hL,hless,hsmall,hmin⟩ :=
    minimal_corner hV hq (ih _ (Finset.erase_ssubset hq) hW)
  have hp (v : Cell) (hv : v ∈ U) := (ho₀ _ hv).1
  have ho (v : Cell) (hv : v ∈ L) := ho₀ _ (hL.subset hv)
  have h3 : U.length ≤ 3 := by omega
  cases L with
  | nil =>
    rw [List.append_nil] at hm hd
    exact (hbad ⟨P,hm,hpn,hd,hc⟩).elim
  | cons v T =>
    cases T with
    | nil =>
      obtain ⟨ha,hb⟩ := one_profile hV hm₀ hout hm hd hL hp hc hmin hq hW ho h3 rfl
      have hs : ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)).card = 4 →
          (P.toFinset.filter fun t => ShareTriangle v t).card = 2 ∧
          (∀ x ∈ P, ∀ y ∈ P, ShareTriangle x v → ShareTriangle y v → ¬ ShareTriangle x y) ∧
          ∃ t : Cell, IsTet V t ∧ q ∉ t ∧ ∃ s ∈ t, s ∉ ((V.erase q).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g q = 0 ∧ g r = 0 ∧ ∀ z ∈ V, z ≠ q → z ≠ r → 0 < g z)) ∧
          ∀ y ∈ P, q ∈ y → s ∈ y ∧ y ⊆ insert q t := by
        intro h4
        have hl := (contact_bound hV hm₀ hout hm hd hL hp hc hmin hq hW ho
          (v := v) mem_cons_self).2.1
        simp only [List.length_singleton] at hless hl hsmall
        have hs := hsmall (by omega)
        have hj := separate_ports hV hm₀ hout hm hd hL hp hc hmin
          (fun _ h => (ho _ h).2.1) hs (by simp only [List.length_singleton]; omega)
        exact ⟨by omega,hj.2 v mem_cons_self,hs⟩
      obtain ⟨hv₀,hv₁,hv₂⟩ := ho v mem_cons_self
      obtain ⟨K,x,hk,hkd,hkc,hout'⟩ := hsingle P v ha hb hs hm hd hc hv₀ hv₁ hv₂
        (fun K hk hc' t ht => cannot_end hm hd hmin K hk hc' t ht v mem_cons_self)
        (fun x y hx hy => forbid_bridge hm hd hmin x y v mem_cons_self v mem_cons_self
          hx hy (.inl rfl))
        (link_requirement hV hm hd hc hmin)
      rcases hout' with ⟨t,ht,hx⟩|hn
      · exact ((locked_single hV hbad hk hkd hkc).1 t ht hx).elim
      refine (hn (link_requirement hV hk hkd hkc ?_)).elim
      rintro ⟨A,D,hm',hd',hn',hc',_,hd₀⟩
      have e : D = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_singleton] at hd₀
        omega)
      rw [e,List.append_nil] at hm' hd'
      exact hbad ⟨A,hm',hn',hd',hc'⟩
    | cons w S =>
      simp only [List.length_cons] at hless
      have he : S = [] := List.length_eq_zero_iff.mp (by omega)
      subst S
      have hprofile := two_profile hV hm₀ hout hm hd hL hp hc hmin hq hW ho
        (fun _ h => (ho₀ _ h).2.1) h3 rfl
      simp only [List.length_cons,List.length_nil] at hsmall hless
      have hs := hsmall (by omega)
      have hj := separate_ports hV hm₀ hout hm hd hL hp hc hmin
        (fun _ h => (ho _ h).2.1) hs (by simp only [List.length_cons,List.length_nil]; omega)
      refine ⟨by omega,P,v,w,?_,hj.1,hj.2,hs,hm,hd,hpn,hc,ho,hmin⟩
      by_cases h : ShareTriangle v w
      · rw [if_pos h] at hprofile ⊢
        exact hprofile.1
      rw [if_neg h] at hprofile ⊢
      exact hprofile

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_topp29_ham_tetra.main := by
  intro h1 h2 h3 V hV
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases h11 : V.card ≤ 11
    · exact long_eleven hV h11
    have h12 : 12 ≤ V.card := by omega
    by_contra hbad
    let E := fun z => ((V.erase z).filter fun r => (∃ g : Point →ᵃ[ℝ] ℝ, g ≠ 0 ∧ g z = 0 ∧ g r = 0 ∧ ∀ a ∈ V, a ≠ z → a ≠ r → 0 < g a))
    obtain ⟨hd4,hfew⟩ := minimum_degree hV (by omega) ih hbad
    have h5 : ∀ z ∈ V, 5 ≤ (E z).card := by
      by_contra! h
      obtain ⟨a,ha,ha5⟩ := h
      have ha4 : 4 ≤ (E a).card := hd4 a ha
      obtain ⟨q,hq,hq4,hq'⟩ := h1 V hV h12 hfew (nearby_six hV hbad) hd4 ⟨a,ha,by
        change (E a).card = 4
        omega⟩
      have hd : (E q).card = 4 := hq4
      have he : (E q).card = 5 := (two_remain hV h12 ih hbad hq
        (show (E q).card ≤ 5 by omega) (by
          intro E' F' N I C P v n _ _ hs
          obtain ⟨he,hsep,hstar⟩ := hs hq4
          exact hq' P v he hsep hstar)).1
      omega
    obtain ⟨h15,hfar⟩ := wide_horizon hV hbad h5
    obtain ⟨q,hq,hdeg,hq'⟩ := h3 V hV h15 hfar (nearby_six hV hbad) h5 (many_fives hV h5)
    obtain ⟨_,P,v,w,hprofile,hp₁,hp₂,hsmall,hm,hd,_,hc,ho,hmin⟩ :=
      two_remain hV h12 ih hbad hq hdeg.le (by
        intro E' F' N I C P v n ha hb _
        exact h2 V hV h15 hfar (nearby_six hV hbad) h5 (many_fives hV h5) q hq hdeg P v ha hb)
    refine hmin (hq' P v w hprofile hp₁ hp₂ hsmall hm hd hc ho (cannot_end hm hd hmin)
      (forbid_bridge hm hd hmin) (crossed_edge hV hm hd hc hmin) ?_)
    exact pair_link hV hm hd hc hmin hq (full_deletion hV hq (by omega)) ho

end OMA.R_e_topp29_ham_tetra_R1
