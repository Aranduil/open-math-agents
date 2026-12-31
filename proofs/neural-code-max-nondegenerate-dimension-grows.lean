import OMAStatements.S_neural_code_max_nondegenerate_dimension_grows
import Mathlib

-- Credit: @Qwert-ly

section
open Set Module Filter Topology
open scoped RealInnerProductSpace

abbrev Space (r : ℕ) := EuclideanSpace ℝ (Fin r)

namespace Sunflower

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type} [Fintype ι]

-- Maximize a slightly curved objective. Its linearization at a maximizer
-- exposes that point and still puts all the witnesses strictly beyond it.
private theorem expose {D : Set E} (hc : IsCompact D) (hne : D.Nonempty)
    (f : E →L[ℝ] ℝ) (a : ℝ) (hf : ∀ x ∈ D, f x ≤ a)
    (w : ι → E) (hw : ∀ i, a < f (w i)) :
    ∃ (g : E →L[ℝ] ℝ) (p : E), p ∈ D ∧
      (∀ x ∈ D, x ≠ p → g x < g p) ∧ ∀ i, g p < g (w i) := by
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ∀ x ∈ D,
      a < f (w i) + t * ⟪x, w i - x⟫ := by
    refine eventually_all.mpr fun i => ?_
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    refine hc.eventually_forall_of_forall_eventually ?_
    intro x _
    have ho : IsOpen {z : ℝ × E | a < f (w i) + z.1 * ⟪z.2, w i - z.2⟫} :=
      isOpen_lt continuous_const (by fun_prop)
    exact ho.mem_nhds (by simpa using hw i)
  obtain ⟨t, ht, ht0⟩ := (small.and (eventually_mem_nhdsWithin)).exists
  have ht' : 0 < t := ht0
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hne
    (f := fun x => f x + t / 2 * ‖x‖ ^ 2) (by fun_prop)
  let g := f + t • innerSL ℝ p
  have eval (x : E) : g x = f x + t * ⟪p, x⟫ := rfl
  refine ⟨g, p, hp, ?_, ?_⟩
  · intro x hx hne'
    have h₁ : f x + t / 2 * ‖x‖ ^ 2 ≤ f p + t / 2 * ‖p‖ ^ 2 := hmax hx
    have h₂ := mul_pos ht' (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne'.symm)))
    rw [norm_sub_sq_real] at h₂
    rw [eval, eval, real_inner_self_eq_norm_sq]
    linarith
  · intro i
    have h := ht i p hp
    rw [inner_sub_right, mul_sub] at h
    rw [eval, eval]
    linarith [hf p hp]

-- Near a uniquely exposed point, all points on the same level in D
-- are close in the direction measured by k.
private theorem cap {D : Set E} (hc : IsCompact D) (g k : E →L[ℝ] ℝ)
    (p : E) (h : ∀ x ∈ D, x ≠ p → g x < g p) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ y in 𝓝 p, ∀ x ∈ D, g x = g y → k x - k y < b := by
  have ho : IsOpen {z : E × E | g z.2 ≠ g z.1 ∨ k z.2 - k z.1 < b} :=
    (isClosed_eq (g.continuous.comp continuous_snd)
      (g.continuous.comp continuous_fst)).isOpen_compl.union
        (isOpen_lt ((k.continuous.comp continuous_snd).sub (k.continuous.comp continuous_fst))
          continuous_const)
  refine hc.eventually_forall_of_forall_eventually ?_
  intro x hx
  have hp : g x ≠ g p ∨ k x - k p < b :=
    (eq_or_ne x p).elim (fun e => Or.inr (by simpa [e] using hb))
      fun ne => Or.inl (h x hx ne).ne
  filter_upwards [ho.mem_nhds (x := (p,x)) hp] with z hz he
  exact Or.resolve_left hz (not_not.mpr he)

variable [FiniteDimensional ℝ E]

-- In dimension n + 1, a hyperplane through n given vectors leaves
-- at least two of the remaining three on one closed side.
private theorem chooseSide (n : ℕ) (hd : finrank ℝ E = n + 1)
    (hi : Fintype.card ι = n + 3) (q : ι → E) :
    ∃ (s : Finset ι) (v : E), s.card = n + 2 ∧ v ≠ 0 ∧
      ∀ i ∈ s, 0 ≤ ⟪v, q i⟫ := by
  classical
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq
    (show n ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ, hi]; omega)
  let W := Submodule.span ℝ (range fun i : t => q i)
  have hW : finrank ℝ W ≤ n := by
    have h := finrank_range_le_card (R := ℝ) (fun i : t => q i)
    rw [Fintype.card_coe, ht] at h
    exact h
  have hperp : Wᗮ ≠ ⊥ := by
    intro he
    have hh := W.finrank_add_finrank_orthogonal
    rw [he, finrank_bot, hd] at hh
    omega
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  let A := Finset.univ.filter fun i => 0 ≤ ⟪v, q i⟫
  let B := Finset.univ.filter fun i => ⟪v, q i⟫ ≤ 0
  have hu : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact le_total _ _
  have ht' : t ⊆ A ∩ B := by
    intro i h
    have hz : ⟪v, q i⟫ = 0 := (W.mem_orthogonal' v).mp hv _
      (Submodule.subset_span (mem_range_self (f := fun j : t => q j) ⟨i, h⟩))
    simp [A, B, hz]
  have hc := Finset.card_union_add_card_inter A B
  rw [hu, Finset.card_univ, hi] at hc
  have hl := Finset.card_le_card ht'
  by_cases ha : n + 2 ≤ A.card
  · obtain ⟨s, hs, hs'⟩ := Finset.exists_subset_card_eq ha
    exact ⟨s, v, hs', hne, fun _ h => (Finset.mem_filter.mp (hs h)).2⟩
  · obtain ⟨s, hs, hs'⟩ := Finset.exists_subset_card_eq (show n + 2 ≤ B.card by omega)
    refine ⟨s, -v, hs', neg_ne_zero.mpr hne, fun i h => ?_⟩
    rw [inner_neg_left, neg_nonneg]
    exact (Finset.mem_filter.mp (hs h)).2

-- Move the chosen witnesses a little in direction v, then translate
-- the slice through a nearby center point y. The new center lies below b.
omit [FiniteDimensional ℝ E] in
private theorem shiftSlice {C : Set E} (hc : IsCompact (closure C))
    (g : E →L[ℝ] ℝ) (p : E) (hp : p ∈ closure C)
    (hg : ∀ x ∈ closure C, x ≠ p → g x < g p)
    (K : Submodule ℝ E) (hK : ∀ z : K, g z = 0)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i))
    (q : ι → K) (hq : ∀ i, p + (q i : E) ∈ U i)
    (v : K) (hv : v ≠ 0) (hside : ∀ i, 0 ≤ ⟪v, q i⟫) :
    ∃ (y : E) (l : K →L[ℝ] ℝ) (b : ℝ) (w : ι → K), y ∈ C ∧
      (∀ z : K, y + (z : E) ∈ C → l z < b) ∧
      (∀ i, y + (w i : E) ∈ U i) ∧ ∀ i, b < l (w i) := by
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, p + ((q i + t • v : K) : E) ∈ U i := by
    refine eventually_all.mpr fun i => ?_
    have hct : Continuous fun t : ℝ => p + ((q i + t • v : K) : E) := by fun_prop
    exact hct.continuousWithinAt (s := Ioi 0) (x := 0) ((ho i).mem_nhds (by simpa using hq i))
  obtain ⟨t, ht, ht0⟩ := (ev.and eventually_mem_nhdsWithin).exists
  let w (i : ι) := q i + t • v
  let k := innerSL ℝ (v : E)
  let l := k.comp K.subtypeL
  let b := t * ‖v‖ ^ 2 / 2
  have hb : 0 < b := half_pos (mul_pos (show 0 < t from ht0)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)))
  have ev' : ∀ᶠ y in 𝓝 p, ∀ i, y + (w i : E) ∈ U i := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_id.add (continuous_const (y := (w i : E)))).continuousAt
      ((ho i).mem_nhds (ht i))
  obtain ⟨y, hy, hyu, hyc⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
    (ev'.and (cap hc g k p hg hb))).exists
  refine ⟨y, l, b, w, hy, ?_, hyu, ?_⟩
  · intro z hz
    have h := hyc _ (subset_closure hz) (by rw [map_add, hK, add_zero])
    rw [map_add, add_sub_cancel_left] at h
    exact h
  · intro i
    change b < ⟪v, q i + t • v⟫
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    unfold b at *
    linarith [hside i]

private theorem kerDim (f : E →L[ℝ] ℝ) {x y : E} (h : f x < f y) :
    finrank ℝ (LinearMap.ker f.toLinearMap) + 1 = finrank ℝ E := by
  apply Module.Dual.finrank_ker_add_one_of_ne_zero
  intro he
  change f.toLinearMap x < f.toLinearMap y at h
  rw [he] at h
  exact lt_irrefl _ h

private theorem sliceCompact {C : Set E} (hc : IsCompact (closure C))
    (K : Submodule ℝ E) (y : E) :
    IsCompact (closure ((fun z : K => y + (z : E)) ⁻¹' C)) := by
  obtain ⟨r, hr⟩ := hc.isBounded.subset_ball y
  apply Bornology.IsBounded.isCompact_closure
  apply (Metric.isBounded_iff_subset_ball (0 : K)).mpr
  refine ⟨r, fun z hz => ?_⟩
  have h := hr (subset_closure (show y + (z : E) ∈ C from hz))
  simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero,
    Submodule.norm_coe] using h

-- The induction needs only a common point, a bounded center and
-- strict separation of the witnesses. The center need not be open here.
theorem separated (n : ℕ) (hd : finrank ℝ E = n + 1)
    (hi : Fintype.card ι = n + 2)
    (U : ι → Set E) (C : Set E) (ho : ∀ i, IsOpen (U i))
    (hu : ∀ i, Convex ℝ (U i)) (hc : IsCompact (closure C)) (hn : C.Nonempty)
    (hs : ∀ i, C ⊆ U i) (hp : ∀ i j, i ≠ j → U i ∩ U j ⊆ C)
    (f : E →L[ℝ] ℝ) (a : ℝ) (w : ι → E) (hf : ∀ x ∈ C, f x < a)
    (hw : ∀ i, w i ∈ U i) (ha : ∀ i, a < f (w i)) : False := by
  classical
  induction n generalizing E ι a with
  | zero =>
    obtain ⟨c, hcc⟩ := hn
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have hdim := kerDim f ((hf c hcc).trans (ha i))
    let K := LinearMap.ker f.toLinearMap
    have : Subsingleton K := finrank_zero_iff.mp
      (show finrank ℝ K = 0 by unfold K; omega)
    have meet (k : ι) : ∃ x ∈ U k, f x = a :=
      (hu k).isPreconnected.intermediate_value (hs k hcc) (hw k)
        f.continuous.continuousOn ⟨(hf c hcc).le, (ha k).le⟩
    obtain ⟨x, hx, hfx⟩ := meet i
    obtain ⟨y, hy, hfy⟩ := meet j
    have hxy : x - y ∈ K := by
      change f (x - y) = 0
      rw [map_sub, hfx, hfy, sub_self]
    have he : x - y = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x - y, hxy⟩ : K) 0)
    have hxC := hp i j hij ⟨hx, (sub_eq_zero.mp he).symm ▸ hy⟩
    exact (hf x hxC).ne hfx
  | succ n ih =>
    obtain ⟨c, hcc⟩ := hn
    have hle : closure C ⊆ {x | f x ≤ a} :=
      closure_minimal (fun x hx => (hf x hx).le) (isClosed_le f.continuous continuous_const)
    obtain ⟨g, p, hpc, hmax, hgw⟩ := expose hc ⟨c, subset_closure hcc⟩ f a
      (fun _ hx => hle hx) w ha
    let K := LinearMap.ker g.toLinearMap
    have hdim : finrank ℝ K = n + 1 := by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
      exact Nat.add_right_cancel ((kerDim g (hgw i)).trans hd)
    have hgc : g c ≤ g p := by
      by_cases he : c = p
      · exact le_of_eq (congrArg g he)
      exact (hmax c (subset_closure hcc) he).le
    have meet (i : ι) : ∃ z : K, p + (z : E) ∈ U i := by
      obtain ⟨x, hx, he⟩ := (hu i).isPreconnected.intermediate_value
        (hs i hcc) (hw i) g.continuous.continuousOn
        (show g p ∈ Icc (g c) (g (w i)) from ⟨hgc, (hgw i).le⟩)
      have hxk : x - p ∈ K := by
        change g (x - p) = 0
        rw [map_sub, he, sub_self]
      refine ⟨⟨x - p, hxk⟩, ?_⟩
      change p + (x - p) ∈ U i
      rwa [add_comm, sub_add_cancel]
    choose q hq using meet
    obtain ⟨s, v, hcard, hv, hside⟩ := chooseSide n hdim hi q
    obtain ⟨y, l, b, u, hy, hl, hu', hb⟩ := shiftSlice hc g p hpc hmax K
      (fun z => z.property) (fun i : s => U i) (fun i => ho i)
      (fun i => q i) (fun i => hq i) v hv (fun i => hside i i.property)
    let T (z : K) := y + (z : E)
    refine ih hdim (ι := ↥s) (by rw [Fintype.card_coe, hcard])
      (fun i => T ⁻¹' U i) (T ⁻¹' C) ?_ ?_ (sliceCompact hc K y)
      ⟨0, ?_⟩ ?_ ?_ l b u hl hu' hb
    · exact fun i => (ho i).preimage (show Continuous T by unfold T; fun_prop)
    · exact fun i => ((hu i).translate_preimage_right y).linear_preimage K.subtype
    · simpa [T] using hy
    · exact fun i _ hz => hs i hz
    · intro i j hij z hz
      exact hp i j (fun he => hij (Subtype.ext he)) hz

end Sunflower

-- Separate first, then truncate all petals by one ball containing the
-- chosen witnesses and one point of the common center.
theorem sunflower_obstruction_general {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type} [Fintype ι]
    (hd : 1 ≤ finrank ℝ E) (hi : Fintype.card ι = finrank ℝ E + 1)
    (U : ι → Set E) (V C : Set E)
    (hUopen : ∀ i, IsOpen (U i)) (hUconv : ∀ i, Convex ℝ (U i))
    (hVopen : IsOpen V) (hVconv : Convex ℝ V)
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (hCnon : C.Nonempty)
    (hCsub : ∀ i, C ⊆ U i)
    (hpair : ∀ i j, i ≠ j → U i ∩ U j = C)
    (hVU : ∀ i, (V ∩ U i).Nonempty) (hVC : V ∩ C = ∅) : False := by
  obtain ⟨f, a, hf, ha⟩ := geometric_hahn_banach_open_open hCconv hCopen hVconv hVopen
    (disjoint_iff_inter_eq_empty.mpr hVC).symm
  obtain ⟨c, hc⟩ := hCnon
  choose w hw using hVU
  obtain ⟨R, hR⟩ := ((finite_range w).insert c).isCompact.isBounded.subset_ball (0 : E)
  let B := Metric.ball (0 : E) R
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show finrank ℝ E ≠ 0 by omega)
  refine Sunflower.separated n hn (by omega : Fintype.card ι = n + 2)
    (fun i => U i ∩ B) (C ∩ B) (fun i => (hUopen i).inter Metric.isOpen_ball)
    (fun i => (hUconv i).inter (convex_ball _ _))
    (Metric.isBounded_ball.subset inter_subset_right |>.isCompact_closure)
    ⟨c, hc, hR (mem_insert _ _)⟩ (fun i _ hx => ⟨hCsub i hx.1, hx.2⟩)
    ?_ f a w (fun x hx => hf x hx.1)
    (fun i => ⟨(hw i).2, hR (mem_insert_of_mem _ (mem_range_self i))⟩)
    (fun i => ha _ (hw i).1)
  intro i j hij x hx
  exact ⟨(hpair i j hij) ▸ (show x ∈ U i ∩ U j from ⟨hx.1.1, hx.2.1⟩), hx.1.2⟩

theorem sunflower_obstruction (r : ℕ) (hr : 1 ≤ r)
    (U : Fin (r + 1) → Set (Space r)) (V C : Set (Space r))
    (hUopen : ∀ i, IsOpen (U i)) (hUconv : ∀ i, Convex ℝ (U i))
    (hVopen : IsOpen V) (hVconv : Convex ℝ V)
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (hCnon : C.Nonempty)
    (hCsub : ∀ i, C ⊆ U i)
    (hpair : ∀ i j, i ≠ j → U i ∩ U j = C)
    (hVU : ∀ i, (V ∩ U i).Nonempty) (hVC : V ∩ C = ∅) : False := by
  exact sunflower_obstruction_general (by simpa [Space] using hr) (by simp [Space])
    U V C hUopen hUconv hVopen hVconv hCopen hCconv hCnon hCsub hpair hVU hVC

end

namespace OMA.S_neural_code_max_nondegenerate_dimension_grows

open scoped RealInnerProductSpace
open Metric


variable {n r d : ℕ}

private theorem oldLabel {C : Set (Finset (Fin n))} {U : Fin n → Set (Space d)}
    (h : Codes C U) (x : Space d) :
    ∃ A ∈ C, ∀ i, x ∈ U i ↔ i ∈ A := by
  classical
  let A := Finset.univ.filter fun i => x ∈ U i
  have hx : ∀ i, x ∈ U i ↔ i ∈ A := by simp [A]
  exact ⟨A, (h A).mpr ⟨x, hx⟩, hx⟩

-- Interpolate on the coordinate vectors and the negative of the first one.
private theorem interpolateFull (hr : 2 ≤ r) (p : Fin (r + 1) → Space d) :
    ∃ F : Space r →ᵃ[ℝ] Space d, ∀ j, ∃ v, ‖v‖ = 1 ∧ F v = p j := by
  let a : Fin r := ⟨0, by omega⟩
  let b := (1 / 2 : ℝ) • (p a.castSucc + p (Fin.last r))
  let L : Space r →L[ℝ] Space d :=
    ∑ i : Fin r, (EuclideanSpace.proj i).smulRight (p i.castSucc - b)
  let e : Fin r → Space r := fun i => EuclideanSpace.single i 1
  have he (i : Fin r) : ‖e i‖ = 1 := by simp [e]
  have hL (i : Fin r) : L (e i) = p i.castSucc - b := by
    unfold L
    rw [sum_apply]
    change (∑ j : Fin r, e i j • (p j.castSucc - b)) = _
    simp [e, ite_smul]
  refine ⟨L.toLinearMap.toAffineMap + AffineMap.const ℝ (Space r) b, ?_⟩
  intro j
  induction j using Fin.lastCases with
  | last =>
    refine ⟨-e a, by rw [norm_neg, he], ?_⟩
    change L (-e a) + b = _
    rw [map_neg, hL]
    dsimp [b]
    module
  | cast i =>
    refine ⟨e i, he i, ?_⟩
    change L (e i) + b = _
    rw [hL, sub_add_cancel]

private theorem interpolate {I : Type} [Fintype I] (hr : 2 ≤ r)
    (hc : Fintype.card I ≤ r + 1) (p : I → Space d) :
    ∃ F : Space r →ᵃ[ℝ] Space d, ∀ j, ∃ v, ‖v‖ = 1 ∧ F v = p j := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (r + 1)) by simpa using hc)
  obtain ⟨F, hF⟩ := interpolateFull hr (Function.extend f p (fun _ => 0))
  refine ⟨F, fun j => ?_⟩
  simpa only [f.injective.extend_apply] using hF (f j)

private theorem freshPoint (hr : 2 ≤ r) {W : Set (Space r)} (ho : IsOpen W)
    (v : Space r) (hv : ‖v‖ = 1) (hw : v ∈ W) (s : Set (Space r)) (hs : s.Finite) :
    ∃ x : Space r, (‖x‖ = 1 ∧ x ∈ W) ∧ x ∉ s := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho v hw
  have hd : 0 < dist (-v) v := by
    apply dist_pos.mpr
    intro h
    have he : ⟪-v, v⟫ = ⟪v, v⟫ := by rw [h]
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hv] at he
    norm_num at he
  obtain ⟨t, ht, hts⟩ := (Set.Ioo_infinite (lt_min hε hd)).exists_notMem_finite
    (hs.image fun x => dist x v)
  have hrank : 1 < Module.rank ℝ (Space r) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa [Space] using (show 1 < r by omega)
  have hconn := isPreconnected_sphere hrank (0 : Space r) 1
  obtain ⟨x, hx, he⟩ := hconn.intermediate_value
    (show v ∈ sphere (0 : Space r) 1 by simpa using hv)
    (show -v ∈ sphere (0 : Space r) 1 by simpa using hv)
    (f := fun x => dist x v) (continuous_id.dist continuous_const).continuousOn
    (show t ∈ Set.Icc (dist v v) (dist (-v) v) from
      ⟨by simpa using ht.1.le, (lt_min_iff.mp ht.2).2.le⟩)
  exact ⟨x, ⟨by simpa using hx, hsub (mem_ball.mpr (he.trans_lt (lt_min_iff.mp ht.2).1))⟩,
    fun h => hts ⟨x, h, he⟩⟩

-- Choose each point outside the finite set of earlier choices.
private theorem selectDistinct {I : Type} [Finite I] (P : I → Space r → Prop)
    (fresh : ∀ i (s : Set (Space r)), s.Finite → ∃ x, P i x ∧ x ∉ s) :
    ∃ u : I → Space r, Function.Injective u ∧ ∀ i, P i (u i) := by
  classical
  have aux (s : Set I) (hs : s.Finite) :
      ∃ u : I → Space r, Set.InjOn u s ∧ ∀ i ∈ s, P i (u i) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i s hi hs ih =>
      obtain ⟨u, hin, hu⟩ := ih
      obtain ⟨x, hx, hxs⟩ := fresh i (u '' s) (hs.image u)
      let w := Function.update u i x
      have wi : w i = x := by simp [w]
      have ws {j} (hj : j ∈ s) : w j = u j :=
        Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
      refine ⟨w, ?_, ?_⟩
      · intro j hj k hk h
        rcases hj with rfl | hj <;> rcases hk with rfl | hk
        · rfl
        · exact (hxs ⟨_, hk, (ws hk).symm.trans (h.symm.trans wi)⟩).elim
        · exact (hxs ⟨_, hj, (ws hj).symm.trans (h.trans wi)⟩).elim
        · exact hin hj hk ((ws hj).symm.trans (h.trans (ws hk)))
      · intro j hj
        rcases hj with rfl | hj
        · rw [wi]
          exact hx
        · rw [ws hj]
          exact hu j hj
  obtain ⟨u, hin, hu⟩ := aux Set.univ (Set.finite_univ)
  exact ⟨u, Set.injOn_univ.mp hin, fun i => hu i trivial⟩

-- A supporting half-space cuts a nonempty cap inside any prescribed patch.
private theorem cutOne {W : Set (Space r)} {u : Space r} (hu : ‖u‖ = 1)
    (ho : IsOpen W) (hw : u ∈ W) :
    ∃ H : Set (Space r), IsOpen H ∧ Convex ℝ H ∧
      (∃ x ∈ ball (0 : Space r) 1, x ∉ closure H) ∧
      ∀ x ∈ closedBall (0 : Space r) 1, x ∉ H → x ∈ W := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp ho u hw
  obtain ⟨t, ht, hsmall⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 by norm_num) (show 0 < ρ ^ 2 / 2 by positivity))
  obtain ⟨ht1, htρ⟩ := lt_min_iff.mp hsmall
  let f : Space r →L[ℝ] ℝ := innerSL ℝ u
  refine ⟨{x | f x < 1 - t}, isOpen_lt f.continuous continuous_const,
    convex_halfSpace_lt f.isLinear _, ?_, ?_⟩
  · refine ⟨(1 - t/2) • u, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show 0 < 1 - t/2 by linarith), hu]
      linarith
    · intro hh
      have hh' := closure_minimal (show {x | f x < 1-t} ⊆ {x | f x ≤ 1-t} from fun x h => (show f x < 1-t from h).le) (isClosed_le f.continuous continuous_const) hh
      change ⟪u, (1 - t/2) • u⟫ ≤ 1 - t at hh'
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hh'
      linarith
  · intro x hx h
    rw [mem_closedBall, dist_zero_right] at hx
    have hc : 1 - t ≤ ⟪x, u⟫ := by
      rw [real_inner_comm]
      exact le_of_not_gt h
    have hd : ‖x - u‖ ^ 2 ≤ 2 * t := by
      rw [norm_sub_sq_real, hu]
      nlinarith [norm_nonneg x]
    apply hsub
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (x - u)]

private theorem cutFamily {I : Type} [Finite I] (hr : 2 ≤ r) (W : I → Set (Space r))
    (ho : ∀ i, IsOpen (W i)) (hv : ∀ i, ∃ v : Space r, ‖v‖ = 1 ∧ v ∈ W i) :
    ∃ H : I → Set (Space r), (∀ i, IsOpen (H i) ∧ Convex ℝ (H i)) ∧
      (∀ i, ∃ x ∈ ball (0 : Space r) 1, x ∉ closure (H i)) ∧
      ∀ i x, x ∈ closedBall (0 : Space r) 1 → x ∉ H i →
        x ∈ W i ∧ ∀ j, j ≠ i → x ∈ H j := by
  classical
  obtain ⟨u, hin, hu⟩ := selectDistinct (fun i x => ‖x‖ = 1 ∧ x ∈ W i) (by
    intro i s hs
    obtain ⟨v, h, h'⟩ := hv i
    exact freshPoint hr (ho i) v h h' s hs)
  let D := fun i => W i ∩ ⋂ j : {j : I // j ≠ i},
    {x | dist x (u i) < dist x (u j.val)}
  have hD (i : I) : IsOpen (D i) := by
    apply (ho i).inter
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have hmem (i : I) : u i ∈ D i := by
    refine ⟨(hu i).2, Set.mem_iInter.mpr fun j => ?_⟩
    change dist (u i) (u i) < dist (u i) (u j.val)
    rw [dist_self]
    exact dist_pos.mpr (hin.ne j.property.symm)
  choose H hO hC hhit hloc using fun i => cutOne (hu i).1 (hD i) (hmem i)
  refine ⟨H, fun i => ⟨hO i, hC i⟩, hhit, ?_⟩
  intro i x hx h
  obtain ⟨hw, hi⟩ := hloc i x hx h
  refine ⟨hw, fun j hji => ?_⟩
  by_contra hj
  exact lt_asymm (show dist x (u i) < dist x (u j) from
    Set.mem_iInter.mp hi ⟨j, hji⟩)
    (Set.mem_iInter.mp (hloc j x hx hj).2 ⟨i, hji.symm⟩)

open scoped Classical


private theorem segIn {S : Set (Space r)} (h : IsOpen S ∧ Convex ℝ S)
    {x y} (hx : x ∈ S) (hy : y ∈ closure S) : openSegment ℝ x y ⊆ S := by
  simpa only [h.1.interior_eq] using h.2.openSegment_interior_closure_subset_interior
    (show x ∈ interior S by rwa [h.1.interior_eq]) hy

private abbrev Words (C : Set (Finset (Fin n))) :=
  {A : Finset (Fin n) // A ∈ C ∧ A ≠ ∅}

private theorem pullback (C : Set (Finset (Fin n))) (hr : 2 ≤ r)
    (hc : (Finset.univ.filter (fun M : Finset (Fin n) =>
      M ∈ C ∧ ∀ N : Finset (Fin n), N ∈ C → M ⊆ N → N = M)).card ≤ r + 1)
    (hd : ∃ d, RealizableIn C d) :
    ∃ V : Fin n → Set (Space r), (∀ i, IsOpen (V i) ∧ Convex ℝ (V i)) ∧
      (∀ x, ∃ A ∈ C, ∀ i, x ∈ V i ↔ i ∈ A) ∧
      (∀ x, ∃ A ∈ C, ∀ i, x ∈ closure (V i) ↔ i ∈ A) ∧
      ∀ A : Words C, ∃ v : Space r, ‖v‖ = 1 ∧ ∀ i ∈ A.val, v ∈ V i := by
  obtain ⟨d, U, hU, hcl, hreg⟩ := hd
  let S := Finset.univ.filter (fun M : Finset (Fin n) =>
    M ∈ C ∧ ∀ N : Finset (Fin n), N ∈ C → M ⊆ N → N = M)
  have hs (M : ↥S) : M.val ∈ C := (Finset.mem_filter.mp M.property).2.1
  choose p hp using fun M : ↥S => (hU M.val).mp (hs M)
  have hcard : Fintype.card ↥S ≤ r + 1 := by
    rw [Fintype.card_coe]
    exact hc
  obtain ⟨F, hF⟩ := interpolate hr hcard p
  refine ⟨fun i => F ⁻¹' U i, fun i => ⟨(hreg i).1.preimage F.continuous_of_finiteDimensional,
    (hreg i).2.affine_preimage F⟩, fun x => oldLabel hU (F x), ?_, ?_⟩
  swap
  · intro A
    let T := Finset.univ.filter (fun N : Finset (Fin n) => N ∈ C)
    obtain ⟨M, hAM, hM⟩ := T.exists_le_maximal (a := A.val)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.property.1⟩)
    have hMS : M ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM.1).2, ?_⟩
      intro N hN hMN
      exact le_antisymm (hM.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩) hMN) hMN
    obtain ⟨v, hv, he⟩ := hF ⟨M, hMS⟩
    refine ⟨v, hv, fun i hi => ?_⟩
    change F v ∈ U i
    rw [he]
    exact (hp ⟨M, hMS⟩ i).mpr (hAM hi)
  · intro x
    obtain ⟨A, ha, hl⟩ := oldLabel hcl (F x)
    refine ⟨A, ha, fun i => Iff.trans ?_ (hl i)⟩
    constructor
    · intro h
      exact closure_minimal (show F ⁻¹' U i ⊆ F ⁻¹' closure (U i) from fun _ h => subset_closure h)
        (isClosed_closure.preimage F.continuous_of_finiteDimensional) h
    intro hx
    obtain ⟨M, hAM, hM⟩ := (Finset.univ.filter (fun N : Finset (Fin n) => N ∈ C)).exists_le_maximal
      (a := A) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    have hMS : M ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM.1).2, ?_⟩
      intro N hN hMN
      exact le_antisymm (hM.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩) hMN) hMN
    obtain ⟨v, _, he⟩ := hF ⟨M, hMS⟩
    have hv : F v ∈ U i := he.symm ▸ (hp ⟨M, hMS⟩ i).mpr (hAM ((hl i).mp hx))
    apply closure_mono (s := openSegment ℝ v x) _ (segment_subset_closure_openSegment (right_mem_segment ..))
    intro z hz
    apply segIn (hreg i) hv hx
    rw [← image_openSegment ℝ F]
    exact ⟨z, hz, rfl⟩

-- Shave the open ball as in Cruz et al., Theorem 1.3 (arXiv:1609.03502).
-- Containment of A in the old label suffices throughout its cap.
private theorem shave (C : Set (Finset (Fin n))) (hC : ∅ ∈ C) (hr : 2 ≤ r)
    (V : Fin n → Set (Space r)) (hV : ∀ i, IsOpen (V i) ∧ Convex ℝ (V i))
    (hold : ∀ x, ∃ A ∈ C, ∀ i, x ∈ V i ↔ i ∈ A)
    (hcl : ∀ x, ∃ A ∈ C, ∀ i, x ∈ closure (V i) ↔ i ∈ A)
    (hunit : ∀ A : Words C, ∃ v : Space r, ‖v‖ = 1 ∧ ∀ i ∈ A.val, v ∈ V i) :
    RealizableIn C r := by
  let B := ball (0 : Space r) 1
  let W := fun A : Words C => ⋂ i : ↥A.val, V i.val
  have ho (A : Words C) : IsOpen (W A) :=
    isOpen_iInter_of_finite fun i => (hV i.val).1
  have hw (A : Words C) : ∃ v : Space r, ‖v‖ = 1 ∧ v ∈ W A := by
    obtain ⟨v, hv, h⟩ := hunit A
    exact ⟨v, hv, Set.mem_iInter.mpr fun i => h i.val i.property⟩
  obtain ⟨H, hH, hhit, hloc⟩ := cutFamily hr W ho hw
  let U := fun i : Fin n => B ∩ V i ∩ ⋂ A : {A : Words C // i ∉ A.val}, H A.val
  have hcap (A : Words C) (x : Space r) (hx : x ∈ B) (ha : x ∉ H A) :
      ∀ i, x ∈ U i ↔ i ∈ A.val := by
    obtain ⟨hwx, hall⟩ := hloc A x (ball_subset_closedBall hx) ha
    intro i
    constructor
    · intro hi
      by_contra hn
      exact ha (Set.mem_iInter.mp hi.2 ⟨A, hn⟩)
    · intro hi
      refine ⟨⟨hx, Set.mem_iInter.mp hwx ⟨i, hi⟩⟩, Set.mem_iInter.mpr fun D => ?_⟩
      exact hall D.val (fun e => D.property (e.symm ▸ hi))
  have hout (x : Space r) (hx : x ∉ B) : ∀ i, x ∈ U i ↔ i ∈ (∅ : Finset (Fin n)) := by
    intro i
    simp only [Finset.notMem_empty, iff_false]
    exact fun h => hx h.1.1

  have hB (i) : closure (U i) ⊆ closedBall (0 : Space r) 1 :=
    closure_minimal (fun _ h => ball_subset_closedBall h.1.1) isClosed_closedBall
  have hcH (i) (A : Words C) (hi : i ∉ A.val) : closure (U i) ⊆ closure (H A) :=
    closure_mono fun _ h => Set.mem_iInter.mp h.2 ⟨A, hi⟩
  have join (x : Space r) (hb : x ∈ closedBall (0 : Space r) 1) (i)
      (hv : x ∈ closure (V i)) (hh : ∀ A : Words C, i ∉ A.val → x ∈ closure (H A)) :
      x ∈ closure (U i) := by
    obtain ⟨A, ha, hl⟩ := hcl x
    have hi := (hl i).mp hv
    let D : Words C := ⟨A, ha, Finset.ne_empty_of_mem hi⟩
    obtain ⟨y, hy, hn⟩ := hhit D
    have hyu := (hcap D y hy (fun h => hn (subset_closure h)) i).mpr hi
    have hb' : x ∈ closure B := by rwa [show closure B = _ from closure_ball (0 : Space r) one_ne_zero]
    refine closure_mono (s := openSegment ℝ y x) ?_ (segment_subset_closure_openSegment (right_mem_segment ..))
    intro z hz
    refine ⟨⟨segIn ⟨isOpen_ball, convex_ball _ _⟩ hy hb' hz,
      segIn (hV i) hyu.1.2 hv hz⟩, Set.mem_iInter.mpr fun E => ?_⟩
    exact segIn (hH E.val) (Set.mem_iInter.mp hyu.2 E) (hh E.val E.property) hz
  have capCl (A : Words C) (x : Space r) (hb : x ∈ closedBall (0 : Space r) 1)
      (hn : x ∉ closure (H A)) (i) : x ∈ closure (U i) ↔ i ∈ A.val := by
    obtain ⟨hwx, hall⟩ := hloc A x hb (fun h => hn (subset_closure h))
    refine ⟨fun h => Classical.byContradiction fun hi => hn (hcH i A hi h), fun hi => ?_⟩
    exact join x hb i (subset_closure (Set.mem_iInter.mp hwx ⟨i, hi⟩))
      fun D hd => subset_closure (hall D (fun e => hd (e.symm ▸ hi)))
  refine ⟨U, ?_, ?_, ?_⟩
  · intro σ
    constructor
    · intro hσ
      by_cases he : σ = ∅
      · subst σ
        let v : Space r := EuclideanSpace.single ⟨0, by omega⟩ 1
        exact ⟨v, hout v (by simp [B, v])⟩
      · let A : Words C := ⟨σ, hσ, he⟩
        obtain ⟨x, hx, ha⟩ := hhit A
        exact ⟨x, hcap A x hx (fun h => ha (subset_closure h))⟩
    · rintro ⟨x, hx⟩
      have mem (A : Finset (Fin n)) (hA : A ∈ C) (h : ∀ i, x ∈ U i ↔ i ∈ A) : σ ∈ C := by
        have he : σ = A := Finset.ext fun i => (hx i).symm.trans (h i)
        exact he.symm ▸ hA
      by_cases hb : x ∈ B
      · by_cases hall : ∀ A, x ∈ H A
        · obtain ⟨A, hA, hl⟩ := hold x
          apply mem A hA
          intro i
          exact Iff.trans ⟨fun h => h.1.2, fun h =>
            ⟨⟨hb, h⟩, Set.mem_iInter.mpr fun D => hall D.val⟩⟩ (hl i)
        · obtain ⟨A, ha⟩ := not_forall.mp hall
          exact mem A.val A.property.1 (hcap A x hb ha)
      · exact mem ∅ hC (hout x hb)

  · intro σ
    constructor
    · intro hσ
      by_cases he : σ = ∅
      · subst σ
        let v : Space r := EuclideanSpace.single ⟨0, by omega⟩ 2
        have hn : v ∉ closedBall (0 : Space r) 1 := by norm_num [v]
        exact ⟨v, fun i => iff_of_false (fun h => hn (hB i h)) (Finset.notMem_empty _)⟩
      let A : Words C := ⟨σ, hσ, he⟩
      obtain ⟨x, hx, ha⟩ := hhit A
      exact ⟨x, capCl A x (ball_subset_closedBall hx) ha⟩
    · rintro ⟨x, hx⟩
      have mem (A : Finset (Fin n)) (hA : A ∈ C) (h : ∀ i, x ∈ closure (U i) ↔ i ∈ A) : σ ∈ C := by
        have he : σ = A := Finset.ext fun i => (hx i).symm.trans (h i)
        exact he.symm ▸ hA
      by_cases hb : x ∈ closedBall (0 : Space r) 1
      · by_cases hall : ∀ A, x ∈ closure (H A)
        · obtain ⟨A, ha, hl⟩ := hcl x
          apply mem A ha
          intro i
          exact Iff.trans ⟨fun h => closure_mono (show U i ⊆ V i from fun _ t => t.1.2) h,
            fun h => join x hb i h fun D _ => hall D⟩ (hl i)
        obtain ⟨A, ha⟩ := not_forall.mp hall
        exact mem A.val A.property.1 (capCl A x hb ha)
      exact mem ∅ hC fun i => iff_of_false (fun h => hb (hB i h)) (Finset.notMem_empty _)
  · intro i
    exact ⟨(isOpen_ball.inter (hV i).1).inter
        (isOpen_iInter_of_finite fun A => (hH A.val).1),
      ((convex_ball _ _).inter (hV i).2).inter
        (convex_iInter fun A => (hH A.val).2)⟩

theorem upper_bound (n : Nat) (C : Set (Finset (Fin n))) (hC : (∅ : Finset (Fin n)) ∈ C)
    (k : Nat) (hk : k = (Finset.univ.filter (fun M : Finset (Fin n) =>
      M ∈ C ∧ forall N : Finset (Fin n), N ∈ C -> M ⊆ N -> N = M)).card)
    (hd : exists d, RealizableIn C d) :
    exists r, r <= max 2 (k - 1) ∧ RealizableIn C r := by
  let r := max 2 (k - 1)
  refine ⟨r, le_rfl, ?_⟩
  have hr : 2 ≤ r := le_max_left _ _
  have hk' : k ≤ r + 1 := by unfold r; omega
  obtain ⟨V, hV, hold, hcl, hunit⟩ := pullback C hr (by rw [← hk]; exact hk') hd
  exact shave C hC hr V hV hold hcl hunit

end OMA.S_neural_code_max_nondegenerate_dimension_grows

namespace OMA.S_neural_code_max_nondegenerate_dimension_grows

variable {n m q r : ℕ}

def liftApex (s : Finset (Fin n)) : Finset (Fin (n+1)) :=
  s.image Fin.castSucc

def withApex (s : Finset (Fin n)) : Finset (Fin (n+1)) :=
  insert (Fin.last n) (liftApex s)

@[simp] theorem cast_mem_lift {s : Finset (Fin n)} {i : Fin n} :
    i.castSucc ∈ liftApex s ↔ i ∈ s := by
  simp [liftApex]

@[simp] theorem last_not_mem_lift (s : Finset (Fin n)) :
    Fin.last n ∉ liftApex s := by
  simp [liftApex, Fin.castSucc_ne_last]

@[simp] theorem cast_mem_with {s : Finset (Fin n)} {i : Fin n} :
    i.castSucc ∈ withApex s ↔ i ∈ s := by
  simp [withApex, Fin.castSucc_ne_last]

@[simp] theorem last_mem_with (s : Finset (Fin n)) :
    Fin.last n ∈ withApex s := Finset.mem_insert_self _ _

variable (F : Fin m → Finset (Fin n))

-- Taking all subsets of the coned facets allows either choice of apex.
def SDeltaCode : Set (Finset (Fin (n+1))) :=
  {σ | (∃ j, σ ⊆ withApex (F j)) ∨ σ = liftApex Finset.univ}

abbrev SDelta := SDeltaCode F

def MW : Fin (m+1) → Finset (Fin (n+1)) :=
  Fin.lastCases (liftApex Finset.univ) (fun j => withApex (F j))

@[simp] theorem MW_last : MW F (Fin.last m) = liftApex Finset.univ := by
  simp [MW]

@[simp] theorem MW_cast (j : Fin m) : MW F j.castSucc = withApex (F j) := by
  simp [MW]

theorem SDelta_cover {σ : Finset (Fin (n+1))} (h : σ ∈ SDelta F) :
    ∃ a, σ ⊆ MW F a := by
  rcases h with ⟨j, hj⟩ | he
  · exact ⟨j.castSucc, by rwa [MW_cast]⟩
  · exact ⟨Fin.last m, by rw [MW_last, he]⟩

theorem SDelta_empty (hm : 2 ≤ m) : ∅ ∈ SDelta F :=
  Or.inl ⟨⟨0, by omega⟩, Finset.empty_subset _⟩

variable (hcard : ∀ j, (F j).card = q) (hinj : Function.Injective F)

include hcard hinj in
private theorem facet_eq {j k : Fin m} (h : F j ⊆ F k) : j = k :=
  hinj (Finset.eq_of_subset_of_card_le h (by rw [hcard, hcard]))

-- Each facet becomes active when its coordinate reaches t. The old word
-- becomes active when the coordinate sum is at most m*t.
private noncomputable def totalCoord (m : ℕ) : Space m →L[ℝ] ℝ :=
  ∑ j : Fin m, EuclideanSpace.proj j

private theorem totalCoord_apply (x : Space m) :
    totalCoord m x = ∑ j, x j := by
  unfold totalCoord
  rw [sum_apply]
  rfl

private def region (t b : ℝ) (i : Fin (n+1)) : Set (Space m) :=
  (⋂ j : Fin m, {x : Space m | i ∈ withApex (F j) ∨ x j < t}) ∩
    {x | i ∈ liftApex Finset.univ ∨ (m : ℝ) * b < totalCoord m x}

private theorem region_regular (t b : ℝ) (i : Fin (n+1)) :
    IsOpen (region F t b i) ∧ Convex ℝ (region F t b i) := by
  have ha (j : Fin m) :
      IsOpen {x : Space m | i ∈ withApex (F j) ∨ x j < t} ∧
      Convex ℝ {x : Space m | i ∈ withApex (F j) ∨ x j < t} := by
    by_cases h : i ∈ withApex (F j)
    · simp [h, isOpen_univ, convex_univ]
    simp only [h, false_or]
    let f : Space m →L[ℝ] ℝ := EuclideanSpace.proj j
    exact ⟨isOpen_lt f.continuous continuous_const, convex_halfSpace_lt f.isLinear _⟩
  have hb : IsOpen {x | i ∈ liftApex Finset.univ ∨ (m : ℝ) * b < totalCoord m x} ∧
      Convex ℝ {x | i ∈ liftApex Finset.univ ∨ (m : ℝ) * b < totalCoord m x} := by
    by_cases h : i ∈ liftApex Finset.univ
    · simp [h, isOpen_univ, convex_univ]
    simp only [h, false_or]
    exact ⟨isOpen_lt continuous_const (totalCoord m).continuous,
      convex_halfSpace_gt (totalCoord m).isLinear _⟩
  exact ⟨(isOpen_iInter_of_finite fun j => (ha j).1).inter hb.1,
    (convex_iInter fun j => (ha j).2).inter hb.2⟩

private theorem region_label (t b : ℝ) (htb : t < b) (x : Space m) :
    ∃ σ ∈ SDelta F, ∀ i, x ∈ region F t b i ↔ i ∈ σ := by
  classical
  by_cases h : ∃ j, t ≤ x j
  · obtain ⟨j, hj⟩ := h
    refine ⟨Finset.univ.filter (fun i => x ∈ region F t b i), Or.inl ⟨j, ?_⟩, by simp⟩
    intro i hi
    have hx : x ∈ region F t b i := (Finset.mem_filter.mp hi).2
    exact Or.resolve_right (Set.mem_iInter.mp hx.1 j) (not_lt.mpr hj)
  push Not at h
  have hs : totalCoord m x ≤ (m : ℝ) * b := by
    rw [totalCoord_apply]
    calc
      _ ≤ ∑ _j : Fin m, t := Finset.sum_le_sum fun j _ => (h j).le
      _ = (m : ℝ) * t := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left htb.le (by positivity)
  refine ⟨liftApex Finset.univ, Or.inr rfl, fun i => ?_⟩
  exact ⟨fun hi => Or.resolve_right hi.2 (not_lt.mpr hs),
    fun hi => ⟨Set.mem_iInter.mpr fun j => Or.inr (h j), Or.inl hi⟩⟩


private theorem region_cl (hm : 2 ≤ m) (t b : ℝ) (ht : 0 < t) (htb : t < b) (x : Space m) :
    ∃ σ ∈ SDelta F, ∀ i, x ∈ closure (region F t b i) ↔ i ∈ σ := by
  classical
  by_cases h : ∃ j, t < x j
  · obtain ⟨j, hj⟩ := h
    refine ⟨Finset.univ.filter (fun i => x ∈ closure (region F t b i)), Or.inl ⟨j, ?_⟩, by simp⟩
    intro i hi
    by_contra hn
    have sub : region F t b i ⊆ {y : Space m | y j ≤ t} :=
      fun y hy => (show y j ≤ t from (show y j < t from Or.resolve_left (Set.mem_iInter.mp hy.1 j) hn).le)
    exact hj.not_ge (closure_minimal sub
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const) (Finset.mem_filter.mp hi).2)
  push Not at h
  have hs : totalCoord m x < (m : ℝ) * b := by
    rw [totalCoord_apply]
    calc
      _ ≤ ∑ _j : Fin m, t := Finset.sum_le_sum fun j _ => h j
      _ = (m : ℝ) * t := by simp
      _ < _ := mul_lt_mul_of_pos_left htb (by exact_mod_cast (show 0 < m by omega))
  refine ⟨liftApex Finset.univ, Or.inr rfl, fun i => ?_⟩
  constructor
  · intro hi
    by_contra hn
    have sub : region F t b i ⊆ {y | (m : ℝ) * b ≤ totalCoord m y} :=
      fun y hy => (show (m : ℝ) * b ≤ totalCoord m y from (hy.2.resolve_left hn).le)
    exact hs.not_ge (closure_minimal sub (isClosed_le continuous_const (totalCoord m).continuous) hi)
  intro hi
  refine closure_mono (s := openSegment ℝ (0 : Space m) x) ?_
    (segment_subset_closure_openSegment (right_mem_segment ..))
  rintro _ ⟨a, c, ha, hc, he, rfl⟩
  refine ⟨Set.mem_iInter.mpr fun j => Or.inr ?_, Or.inl hi⟩
  simp only [smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul]
  nlinarith [h j, mul_pos ha ht, mul_le_mul_of_nonneg_left (h j) hc.le]

private theorem region_unit (hm : 2 ≤ m) {t b : ℝ} (ht : 0 < t)
    (hs : (m : ℝ) * b < 1) (a : Fin (m+1)) :
    ∃ v : Space m, ‖v‖ = 1 ∧ ∀ i ∈ MW F a, v ∈ region F t b i := by
  induction a using Fin.lastCases with
  | last =>
    let k : Fin m := ⟨0, by omega⟩
    refine ⟨-EuclideanSpace.single k 1, by simp, fun i hi => ?_⟩
    rw [MW_last] at hi
    refine ⟨Set.mem_iInter.mpr fun j => Or.inr ?_, Or.inl hi⟩
    by_cases h : j = k
    · subst j
      simp
      linarith
    · simpa [h, Ne.symm h] using ht
  | cast k =>
    refine ⟨EuclideanSpace.single k 1, by simp, fun i hi => ?_⟩
    rw [MW_cast] at hi
    refine ⟨Set.mem_iInter.mpr fun j => ?_, Or.inr ?_⟩
    · by_cases h : j = k
      · subst j
        exact Or.inl hi
      · exact Or.inr (by simpa [h, Ne.symm h] using ht)
    · rw [totalCoord_apply]
      simpa using hs

theorem SDelta_realizable (hm : 2 ≤ m) : RealizableIn (SDelta F) m := by
  let t : ℝ := 1 / ((m : ℝ) + 1)
  have ht : 0 < t := by unfold t; positivity
  have hs : (m : ℝ) * t < 1 := by
    unfold t
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
    linarith
  have ht2 : 0 < t/2 := by positivity
  have htb : t/2 < t := by linarith
  apply shave _ (SDelta_empty F hm) hm (region F (t/2) t) (region_regular F (t/2) t) (region_label F (t/2) t htb) (region_cl F hm (t/2) t ht2 htb)
  intro A
  obtain ⟨a, ha⟩ := SDelta_cover F A.property.1
  obtain ⟨v, hv, h⟩ := region_unit F hm ht2 hs a
  exact ⟨v, hv, fun i hi => h i (ha hi)⟩


-- The intersections belonging to the facets themselves form the required petals.
include hcard hinj in
theorem SDelta_lower (hm : 2 ≤ m) (hrlt : r < m) :
    ¬ RealizableIn (SDelta F) r := by
  classical
  rintro ⟨U, hc, _, ho⟩
  let P := fun j => ⋂ i : ↥(F j), U i.val.castSucc
  let A := U (Fin.last n)
  let C := ⋂ j, P j
  have po (j) : IsOpen (P j) := isOpen_iInter_of_finite fun _ => (ho _).1
  have pc (j) : Convex ℝ (P j) := convex_iInter fun _ => (ho _).2
  have hsub (j : Fin m) : C ⊆ P j := Set.iInter_subset P j
  have center (x) (hx : ∀ i, x ∈ U i ↔ i ∈ liftApex Finset.univ) : x ∈ C ∧ x ∉ A :=
    ⟨Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun i =>
      (hx _).mpr (cast_mem_lift.mpr (Finset.mem_univ _)),
      fun ha => last_not_mem_lift _ ((hx _).mp ha)⟩
  have hC : C.Nonempty := by
    obtain ⟨x,hx⟩ := (hc (liftApex Finset.univ)).mp (Or.inr rfl)
    exact ⟨x,(center x hx).1⟩
  have hhit (j : Fin m) : (A ∩ P j).Nonempty := by
    obtain ⟨x,hx⟩ := (hc (withApex (F j))).mp (Or.inl ⟨j,Finset.Subset.refl _⟩)
    exact ⟨x, (hx _).mpr (last_mem_with _), Set.mem_iInter.mpr fun i =>
      (hx _).mpr (cast_mem_with.mpr i.property)⟩
  have two {i j : Fin m} (hij : i ≠ j) {x : Space r} (hi : x ∈ P i) (hj : x ∈ P j) :
      x ∈ C ∧ x ∉ A := by
    obtain ⟨σ,hs,hx⟩ := oldLabel hc x
    rcases hs with ⟨k,hk⟩ | rfl
    · have uniq (l) (hl : x ∈ P l) : l = k := facet_eq F hcard hinj fun a ha =>
        cast_mem_with.mp (hk ((hx _).mp (Set.mem_iInter.mp hl ⟨a,ha⟩)))
      exact (hij ((uniq i hi).trans (uniq j hj).symm)).elim
    · exact center x hx
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  have hdis : A ∩ C = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact (two hab (hsub a hx.2) (hsub b hx.2)).2 hx.1
  by_cases hz : r = 0
  · subst r
    obtain ⟨x, hx⟩ := hC
    obtain ⟨y, hy⟩ := hhit a
    have he : x = y := by ext i; exact Fin.elim0 i
    exact Set.notMem_empty x (hdis ▸ (show x ∈ A ∩ C from ⟨he.symm ▸ hy.1, hx⟩))
  let e : Fin (r+1) ↪ Fin m := Fin.castLEEmb hrlt
  refine sunflower_obstruction r (by omega) (fun k => P (e k)) A C
    (fun k => po _) (fun k => pc _) (ho _).1 (ho _).2
    (isOpen_iInter_of_finite po) (convex_iInter pc)
    hC (fun k => hsub (e k)) ?_ (fun k => hhit (e k)) hdis
  intro k l hkl
  exact Set.Subset.antisymm (fun _ hx => (two (e.injective.ne hkl) hx.1 hx.2).1)
    (Set.subset_inter (hsub _) (hsub _))

include hcard hinj in
theorem SDelta_isLeast (hm : 2 ≤ m) :
    IsLeast {r : ℕ | RealizableIn (SDelta F) r} m := by
  refine ⟨SDelta_realizable F hm, ?_⟩
  intro r hr
  exact le_of_not_gt fun hlt => SDelta_lower F hcard hinj hm hlt hr

end OMA.S_neural_code_max_nondegenerate_dimension_grows

namespace OMA.S_neural_code_max_nondegenerate_dimension_grows

-- The left and right extensions give the singleton labels. The two intervals
-- overlap on (0, 1) exactly when the pair is a codeword.
private theorem two_intervals (C : Set (Finset (Fin 2))) (hC : ∅ ∈ C) :
    RealizableIn C 1 := by
  classical
  let f : Space 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let I := fun a b : ℝ => {x : Space 1 | a < f x ∧ f x < b}
  have reg (a b : ℝ) : IsOpen (I a b) ∧ Convex ℝ (I a b) :=
    ⟨(isOpen_lt continuous_const f.continuous).inter (isOpen_lt f.continuous continuous_const),
      (convex_halfSpace_gt f.isLinear a).inter (convex_halfSpace_lt f.isLinear b)⟩
  let U : Fin 2 → Set (Space 1) :=
    ![I (if {0} ∈ C then -2 else 0) (if {0, 1} ∈ C then 1 else 0),
      I (if {0, 1} ∈ C then 0 else 1) (if {1} ∈ C then 3 else 1)]
  have words : ∀ σ : Finset (Fin 2), σ = ∅ ∨ σ = {0} ∨ σ = {1} ∨ σ = {0, 1} := by
    decide
  let p := fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t
  have fp (t : ℝ) : f (p t) = t := by simp [f, p]

  have ci (a b : ℝ) (x : Space 1) : x ∈ closure (I a b) ↔ a < b ∧ a ≤ f x ∧ f x ≤ b := by
    constructor
    · intro hx
      have sub : I a b ⊆ {y | a ≤ f y} ∩ {y | f y ≤ b} := fun y h => ⟨h.1.le, h.2.le⟩
      refine ⟨?_, closure_minimal sub ((isClosed_le continuous_const f.continuous).inter
        (isClosed_le f.continuous continuous_const)) hx⟩
      obtain ⟨y, hy⟩ := closure_nonempty_iff.mp (show (closure (I a b)).Nonempty from ⟨x, hx⟩)
      exact hy.1.trans hy.2
    rintro ⟨hab, ha, hb⟩
    refine closure_mono (s := openSegment ℝ (p ((a+b)/2)) x) ?_
      (segment_subset_closure_openSegment (right_mem_segment ..))
    rintro _ ⟨u, v, hu, hv, he, rfl⟩
    change a < f _ ∧ f _ < b
    rw [map_add, map_smul, map_smul, fp, smul_eq_mul, smul_eq_mul]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha hv.le,
      mul_le_mul_of_nonneg_left hb hv.le, mul_lt_mul_of_pos_left hab hu, congrArg (fun z : ℝ => z * a) he, congrArg (fun z : ℝ => z * b) he]
  refine ⟨U, ?_, ?_, fun i => by fin_cases i <;> exact reg _ _⟩
  · intro σ
    constructor
    · intro hσ
      rcases words σ with rfl | rfl | rfl | rfl
      case' inl => refine ⟨p (-3), ?_⟩
      case' inr.inl => refine ⟨p (-1), ?_⟩
      case' inr.inr.inl => refine ⟨p 2, ?_⟩
      case' inr.inr.inr => refine ⟨p (1/2), ?_⟩
      all_goals
        intro i
        fin_cases i <;> norm_num [U, I, fp, hσ] <;> split_ifs <;> norm_num
    · rintro ⟨x, hx⟩
      have h0 := hx 0
      have h1 := hx 1
      rcases words σ with rfl | rfl | rfl | rfl
      · exact hC
      all_goals
        simp [U, I] at h0 h1
        grind
  · intro σ
    constructor
    · intro hσ
      rcases words σ with rfl | rfl | rfl | rfl
      case' inl => refine ⟨p (-3), ?_⟩
      case' inr.inl => refine ⟨p (-1), ?_⟩
      case' inr.inr.inl => refine ⟨p 2, ?_⟩
      case' inr.inr.inr => refine ⟨p (1/2), ?_⟩
      all_goals
        intro i
        fin_cases i <;> norm_num [U, ci, fp, hσ] <;> split_ifs <;> norm_num
    · rintro ⟨x, hx⟩
      have h0 := hx 0
      have h1 := hx 1
      rcases words σ with rfl | rfl | rfl | rfl
      · exact hC
      all_goals
        simp [U, ci] at h0 h1
        grind
/-- Every code on `n ≥ 2` neurons with a finite non-degenerate embedding dimension `d` is beaten by a code on `n + 1` neurons. -/
theorem main_proof (n : ℕ) (hn : 2 ≤ n) (C : Set (Finset (Fin n))) (hC : ∅ ∈ C) (d : ℕ)
    (hd : IsLeast {k | RealizableIn C k} d) :
    ∃ (D : Set (Finset (Fin (n + 1)))) (e : ℕ), ∅ ∈ D ∧ d < e ∧ IsLeast {k | RealizableIn D k} e := by
  classical
  let q := n / 2
  let m := n.choose q
  have hnm : n ≤ m := by
    simpa only [Nat.choose_one_right] using Nat.choose_le_middle 1 n
  have hm : 2 ≤ m := hn.trans hnm
  have hdm : d < m := by
    by_cases h2 : n = 2
    · subst n
      have hd1 : d ≤ 1 := hd.2 (show RealizableIn C 1 from two_intervals C hC)
      exact lt_of_lt_of_le (by omega : d < 2) hm
    let W := Finset.univ.filter fun M : Finset (Fin n) =>
      M ∈ C ∧ ∀ N : Finset (Fin n), N ∈ C → M ⊆ N → N = M
    have hW : IsAntichain (· ⊆ ·) (SetLike.coe W) := by
      intro M hM N hN hne hsub
      exact hne ((Finset.mem_filter.mp hM).2.2 N (Finset.mem_filter.mp hN).2.1 hsub).symm
    have hk : W.card ≤ m := by simpa only [Fintype.card_fin] using hW.sperner
    obtain ⟨r, hr, hR⟩ := upper_bound n C hC W.card rfl ⟨d, hd.1⟩
    have hdr : d ≤ r := hd.2 hR
    omega
  -- Index the entire middle layer, including the two singletons when n = 2.
  let L := Finset.powersetCard q (Finset.univ : Finset (Fin n))
  have hL : Fintype.card ↥L = m := by
    simp only [Fintype.card_coe, L, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, m]
  let e : Fin m ≃ ↥L := (Fintype.equivFinOfCardEq hL).symm
  let F := fun j => (e j).val
  have hcard (j : Fin m) : (F j).card = q :=
    (Finset.mem_powersetCard.mp (e j).property).2
  have hinj : Function.Injective F := fun _ _ h => e.injective (Subtype.ext h)
  exact ⟨SDelta F, m, SDelta_empty F hm, hdm, SDelta_isLeast F hcard hinj hm⟩

end OMA.S_neural_code_max_nondegenerate_dimension_grows

theorem OMA.solution : type_of% @OMA.S_neural_code_max_nondegenerate_dimension_grows.main :=
  @OMA.S_neural_code_max_nondegenerate_dimension_grows.main_proof
