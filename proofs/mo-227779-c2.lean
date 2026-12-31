import OMAStatements.S_mo_227779_c2
import Mathlib

namespace Q4A

open Geometry OMA.S_mo_227779_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- domination, which all three readings give -/
def Dom (U P : Set E) : Prop :=
  ∃ (i : C(U, P)) (j : C(P, U)), (j.comp i).Homotopic (ContinuousMap.id U)

/-- a subdivision of a finite complex is finite -/
lemma sub_finite {K K' : SimplicialComplex ℝ E} (hK : K.faces.Finite) (h : IsSubdivision K' K) :
    K'.faces.Finite := by
  classical
  choose! F hF1 hF2 using h.eq_union
  refine (hK.toFinset.biUnion fun t => (F t).biUnion Finset.powerset).finite_toSet.subset fun s hs => ?_
  obtain ⟨t, ht, hst⟩ := h.subset_simplex s hs
  have hne := K'.nonempty_of_mem_faces hs
  have hx := s.centroid_mem_convexHull (R := ℝ) hne
  rw [hF2 t ht] at hst
  obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.1 (hst hx)
  suffices s ⊆ u by simpa using ⟨t, ht, u, hu, this⟩
  intro y hy
  by_contra hyu
  have h2 := convexHull_subset_affineSpan _ (K'.inter_subset_convexHull hs (hF1 t ht u hu) ⟨hx, hxu⟩)
  rw [← s.centroid_univ ℝ, ← Subtype.image_preimage_coe] at h2
  have := (K'.indep hs).eq_zero_of_affineCombination_mem_affineSpan
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ ⟨⟨y, hy⟩, Finset.mem_univ _⟩)
    h2 (Finset.mem_univ ⟨y, hy⟩) hyu
  simp [hne.ne_empty] at this

/-- the bad open set -/
lemma bad (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : 1 < s.card) : ∃ U, IsOpenIn K U ∧ ∀ R ≤ Dom, ¬ Approximable R K U := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) (sub_ne_zero.2 hab.symm)
  -- the coordinate along the edge
  let c : E → ℝ := fun x => f (x - a)
  have hcc : Continuous c := by fun_prop
  let O : Set E := ⋃ n : ℕ, c ⁻¹' Set.Ioo ((n : ℝ) + 2)⁻¹ ((n : ℝ) + 1)⁻¹
  refine ⟨K.space ∩ O, ⟨O, isOpen_iUnion fun n => isOpen_Ioo.preimage hcc, rfl⟩, ?_⟩
  rintro R hR ⟨K', L, hsub, hL, hr⟩
  obtain ⟨i, j, ⟨H⟩⟩ := hR _ _ hr
  have : CompactSpace L.space := isCompact_iff_compactSpace.1 <|
    ((sub_finite hK hsub).subset hL).isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull ℝ
  have key : ∀ (n : ℕ) y, c y ∈ Set.Ioo ((n : ℝ) + 2)⁻¹ ((n : ℝ) + 1)⁻¹ → ⌊(c y)⁻¹⌋₊ = n + 1 := by
    rintro n y ⟨h1, h2⟩
    have h0 : 0 < c y := lt_trans (by positivity) h1
    rw [Nat.floor_eq_iff (inv_pos.2 h0).le]
    push_cast
    exact ⟨(lt_inv_of_lt_inv₀ h0 h2).le, (inv_lt_of_inv_lt₀ (by positivity) h1).trans_eq (by ring)⟩
  let g : C((K.space ∩ O : Set E), ℕ) := ⟨fun x => ⌊(c x)⁻¹⌋₊,
    IsLocallyConstant.continuous <| (IsLocallyConstant.iff_exists_open _).2 fun x => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 x.2.2
      exact ⟨_, isOpen_Ioo.preimage (hcc.comp continuous_subtype_val), hn,
        fun y hy => (key n y hy).trans (key n x hn).symm⟩⟩
  refine Set.infinite_of_injective_forall_mem (s := Set.range g) (add_left_injective 1) (fun n => ?_)
    ((isCompact_range (g.comp j).continuous).finite_of_discrete.subset ?_)
  · have hr : ((n : ℝ) + 3 / 2)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])⟩
    have hx : c (a + ((n : ℝ) + 3 / 2)⁻¹ • (b - a)) ∈ Set.Ioo ((n : ℝ) + 2)⁻¹ ((n : ℝ) + 1)⁻¹ := by
      simp only [c, add_sub_cancel_left, map_smul, hf, smul_eq_mul, mul_one]
      exact ⟨inv_strictAnti₀ (by positivity) (by linarith), inv_strictAnti₀ (by positivity) (by linarith)⟩
    exact ⟨⟨_, K.convexHull_subset_space hs ((convex_convexHull ℝ _).add_smul_sub_mem
      (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) hr), Set.mem_iUnion.2 ⟨n, hx⟩⟩, key n _ hx⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨i x, ?_⟩
    have hc : Continuous fun t => g (H (t, x)) := by fun_prop
    simpa using PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)

lemma char (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (R : Set E → Set E → Prop)
    (hR : ∀ U, R U U) (hR' : R ≤ Dom) :
    (∀ U, IsOpenIn K U → Approximable R K U) ↔ ∀ s ∈ K.faces, s.card ≤ 1 := by
  refine ⟨fun h s hs => le_of_not_gt fun hc => ?_, ?_⟩
  · obtain ⟨U, hU, hbad⟩ := bad K hK hs hc
    exact hbad R hR' (h U hU)
  rintro h _ ⟨O, -, rfl⟩
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ (s : Set E) ⊆ O}
      isRelLowerSet_faces := fun s hs => ⟨K.nonempty_of_mem_faces hs.1, fun t hts htn =>
        ⟨K.down_closed hs.1 hts htn, (Finset.coe_subset.2 hts).trans hs.2⟩⟩
      indep := fun hs => K.indep hs.1
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨K, L, ⟨fun s hs => ⟨s, hs, subset_rfl⟩, fun t ht => ⟨{t}, by simpa using ht, by simp⟩⟩,
    fun s hs => hs.1, ?_⟩
  have hv : ∀ M : SimplicialComplex ℝ E, M.faces ⊆ K.faces → M.space = M.vertices := fun M hM => by
    rw [M.vertices_eq]
    refine Set.iUnion₂_congr fun s hs => ?_
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (h s (hM hs)) (M.nonempty_of_mem_faces hs).card_pos)
    simp
  have : L.space = K.space ∩ O := by
    rw [hv L fun _ hs => hs.1, hv K subset_rfl]
    exact Set.ext fun x => and_congr_right fun _ => by simp
  rw [this]
  exact hR _

lemma refl_retract (U : Set E) : IsDeformationRetract U U :=
  ⟨subset_rfl, ⟨_, continuous_snd⟩, fun _ => rfl, fun x => x.2, fun _ _ => rfl⟩

lemma dom_literal : Literal ≤ (Dom : Set E → Set E → Prop) := by
  rintro U P ⟨hs, H, -, h1, h2⟩
  refine ⟨⟨_, continuous_inclusion hs⟩, ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩, ?_⟩
  convert ContinuousMap.Homotopic.refl (ContinuousMap.id U)
  ext x
  simp [h2 (Set.inclusion hs x) x.2]

lemma dom_inside : Inside ≤ (Dom : Set E → Set E → Prop) := by
  rintro U P ⟨hs, H, h0, h1, -⟩
  exact ⟨⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩, ⟨_, continuous_inclusion hs⟩,
    .symm ⟨⟨H, h0, fun _ => rfl⟩⟩⟩

lemma dom_homotopy : UpToHomotopy ≤ (Dom : Set E → Set E → Prop) :=
  fun _ _ ⟨e⟩ => ⟨_, _, e.left_inv⟩

end Q4A

theorem OMA.solution : type_of% @OMA.S_mo_227779_c2.main := by
  refine ⟨fun E _ _ K hK => ⟨Q4A.char K hK _ Q4A.refl_retract Q4A.dom_literal,
    Q4A.char K hK _ Q4A.refl_retract Q4A.dom_inside,
    Q4A.char K hK _ (fun _ => ⟨.refl _⟩) Q4A.dom_homotopy⟩, ?_⟩
  -- the unit interval as a complex
  have hind : AffineIndependent ℝ ((↑) : ({0, 1} : Finset ℝ) → ℝ) := by
    have h := (affineIndependent_of_ne ℝ (zero_ne_one' ℝ)).range
    rw [show Set.range ![(0 : ℝ), 1] = (({0, 1} : Finset ℝ) : Set ℝ) by
      simp [Matrix.range_cons, Set.pair_comm]] at h
    exact h
  let K := Geometry.SimplicialComplex.ofErase (𝕜 := ℝ) {s | s ⊆ ({0, 1} : Finset ℝ)}
    (fun s hs => hind.mono (Finset.coe_subset.2 hs)) (fun _ _ h hs => h.trans hs)
    fun s hs t ht => (hind.convexHull_inter hs ht).symm.subset
  have hK : K.faces.Finite := ({0, 1} : Finset ℝ).powerset.finite_toSet.subset
    fun s hs => Finset.mem_powerset.2 hs.1
  have hf : {0, 1} ∈ K.faces := ⟨fun _ => id, by simp⟩
  obtain ⟨U, hU, hbad⟩ := Q4A.bad K hK hf (by simp)
  refine ⟨K, hK, ?_, U, hU, hbad _ Q4A.dom_literal, hbad _ Q4A.dom_inside, hbad _ Q4A.dom_homotopy⟩
  have hI : convexHull ℝ (({0, 1} : Finset ℝ) : Set ℝ) = Set.Icc 0 1 := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc zero_le_one]
  rw [← hI]
  exact subset_antisymm (Set.iUnion₂_subset fun s hs => convexHull_mono (Finset.coe_subset.2 hs.1))
    (K.convexHull_subset_space hf)
