import OMAStatements.S_mo_499696

-- Credit: @Aranduil
open Set OMA.S_mo_499696
open scoped ENNReal

private theorem clopen_of_global {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {C : Set X} (h : GloballyConstructible C) : IsClopen C := by
  obtain ⟨n, U, V, hU, hV, rfl⟩ := h
  have hc {S : Set X} (hS : IsOpen S ∧ RetroCompact S) : IsClopen S := by
    have hk : IsCompact S := by simpa using hS.2 univ isOpen_univ isCompact_univ
    exact ⟨hk.isClosed, hS.1⟩
  apply isClopen_iUnion_of_finite
  intro i
  simpa only [← compl_eq_univ_sdiff] using (hc (hU i)).inter (hc (hV i)).compl

/-- A nonempty proper connected open set in a connected Hausdorff space is noncompact.
It therefore has no nonempty compact open subsets of its own. -/
private theorem local_closed {X : Type} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    {U C : Set X} (ho : IsOpen U) (hp : IsPreconnected U) (hne : U.Nonempty)
    (hu : U ≠ univ) (hc : IsClosed C) :
    GloballyConstructible ((Subtype.val : U → X) ⁻¹' C) := by
  have hncompact : ¬ IsCompact U := fun hk => hu ((IsClopen.eq_univ ⟨hk.isClosed, ho⟩) hne)
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hp
  have hretro (s : Set U) : RetroCompact s := by
    intro W hWo hWc
    rcases isClopen_iff.mp ⟨hWc.isClosed, hWo⟩ with rfl | rfl
    · simp
    · exact (hncompact (isCompact_iff_compactSpace.mpr (isCompact_univ_iff.mp hWc))).elim
  refine ⟨1, fun _ => univ, fun _ => ((Subtype.val : U → X) ⁻¹' C)ᶜ,
    fun _ => ⟨isOpen_univ, hretro _⟩,
    fun _ => ⟨(hc.preimage continuous_subtype_val).isOpen_compl, hretro _⟩, ?_⟩
  simp [iUnion_const]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro hall
  let : PreconnectedSpace ℝ≥0∞ := ⟨by
    simpa using (isPreconnected_Icc (a := (0 : ℝ≥0∞)) (b := ∞))⟩
  have hlocal : Constructible ({0} : Set ℝ≥0∞) := by
    intro x
    by_cases h : x < ∞
    · refine ⟨Iio ∞, isOpen_Iio, h, local_closed isOpen_Iio isPreconnected_Iio
        ⟨0, ENNReal.zero_lt_top⟩ ?_ isClosed_singleton⟩
      exact fun he => lt_irrefl ∞ (show ∞ ∈ Iio (∞ : ℝ≥0∞) from he ▸ mem_univ _)
    · have hx : x = ∞ := top_unique (le_of_not_gt h)
      refine ⟨Ioi 0, isOpen_Ioi, hx ▸ ENNReal.zero_lt_top, local_closed isOpen_Ioi
        isPreconnected_Ioi ⟨∞, ENNReal.zero_lt_top⟩ ?_ isClosed_singleton⟩
      exact fun he => lt_irrefl 0 (show (0 : ℝ≥0∞) ∈ Ioi 0 from he ▸ mem_univ _)
  have hopen := clopen_of_global ((hall ℝ≥0∞ inferInstance {0}).mp hlocal)
  have huniv := hopen.eq_univ (singleton_nonempty 0)
  have hbad : (∞ : ℝ≥0∞) ∈ ({0} : Set ℝ≥0∞) := huniv ▸ mem_univ _
  simp at hbad
