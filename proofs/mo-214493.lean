import OMAStatements.S_mo_214493

open OMA.S_mo_214493

private abbrev Face := Finset (Fin 8)

/-- The triangles of Lofano and Newman's complex $Y^2_8$, with vertices numbered from zero.
See Section 3.1 of https://arxiv.org/abs/1905.07329. -/
private def triangles : Finset Face :=
  {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 1, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5},
   {1, 2, 6}, {2, 3, 6}, {2, 4, 6}, {1, 5, 6}, {4, 5, 6}, {0, 2, 7}, {1, 4, 7},
   {2, 4, 7}, {3, 4, 7}, {0, 5, 7}, {3, 5, 7}, {0, 6, 7}, {1, 6, 7}, {3, 6, 7}}

private def counterexample : Finset Face :=
  triangles.biUnion fun t => t.powerset.erase ∅

private lemma mem_counterexample {s : Face} :
    s ∈ counterexample ↔ s.Nonempty ∧ ∃ t ∈ triangles, s ⊆ t := by
  simp only [counterexample, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset,
    Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨t, ht, hs, hst⟩
    exact ⟨hs, t, ht, hst⟩
  · rintro ⟨hs, t, ht, hst⟩
    exact ⟨t, ht, hs, hst⟩

private lemma counterexample_complex : IsSimplicialComplex counterexample := by
  constructor
  · exact fun _ hs => (mem_counterexample.mp hs).1
  · intro s hs r hr hrs
    obtain ⟨_, t, ht, hst⟩ := mem_counterexample.mp hs
    exact mem_counterexample.mpr ⟨hr, t, ht, hrs.trans hst⟩

private lemma small_faces :
    (Finset.univ : Face).powersetCard 1 ∪ (Finset.univ : Face).powersetCard 2 ⊆
      counterexample := by
  decide +kernel

/-- Every four vertices span at least two triangles absent from the complex. -/
private lemma missing_triangles :
    ∀ q ∈ (Finset.univ : Face).powersetCard 4,
      1 < (q.powersetCard 3 \ counterexample).card := by
  decide +kernel

/-- Collapse the triangles along free edges, then collapse the remaining tree to vertex 7. -/
private def collapsePairs : List (Face × Face) :=
  [({1, 3}, {1, 3, 5}),
   ({1, 4}, {1, 4, 7}),
   ({2, 5}, {2, 3, 5}),
   ({3, 5}, {3, 5, 7}),
   ({0, 6}, {0, 6, 7}),
   ({1, 7}, {1, 6, 7}),
   ({5, 7}, {0, 5, 7}),
   ({0, 7}, {0, 2, 7}),
   ({2, 7}, {2, 4, 7}),
   ({2, 4}, {2, 4, 6}),
   ({4, 6}, {4, 5, 6}),
   ({4, 5}, {0, 4, 5}),
   ({0, 4}, {0, 3, 4}),
   ({0, 3}, {0, 2, 3}),
   ({0, 2}, {0, 1, 2}),
   ({0, 1}, {0, 1, 5}),
   ({1, 2}, {1, 2, 6}),
   ({2, 3}, {2, 3, 6}),
   ({3, 4}, {3, 4, 7}),
   ({1, 5}, {1, 5, 6}),
   ({3, 6}, {3, 6, 7}),
   ({0}, {0, 5}),
   ({1}, {1, 6}),
   ({2}, {2, 6}),
   ({3}, {3, 7}),
   ({4}, {4, 7}),
   ({5}, {5, 6}),
   ({6}, {6, 7})]

private def validCollapse (K : Finset Face) (v : Fin 8) : List (Face × Face) → Bool
  | [] => decide (K = {{v}})
  | (s, t) :: rest =>
      decide (s ∈ K ∧ t ∈ K ∧ s ⊂ t ∧ t.card = s.card + 1 ∧
        ∀ r ∈ K, s ⊂ r → r = t) && validCollapse ((K.erase t).erase s) v rest

private lemma validCollapse_sound (K : Finset Face) (v : Fin 8) (pairs : List (Face × Face))
    (h : validCollapse K v pairs = true) : CollapsesTo K {{v}} := by
  induction pairs generalizing K with
  | nil =>
    have hK : K = {{v}} := of_decide_eq_true h
    subst K
    exact .refl
  | cons pair rest ih =>
    obtain ⟨s, t⟩ := pair
    rw [validCollapse, Bool.and_eq_true] at h
    obtain ⟨hs, ht, hst, hcard, hunique⟩ := of_decide_eq_true h.1
    exact (ih _ h.2).head ⟨s, t, hs, ht, hst, hcard, hunique, rfl⟩

private lemma counterexample_collapsible : IsCollapsible counterexample := by
  exact ⟨7, validCollapse_sound counterexample 7 collapsePairs (by decide +kernel)⟩

private lemma collapse_preserves_complex {n : ℕ} {K L : Finset (Finset (Fin (n + 1)))}
    (hK : IsSimplicialComplex K) (h : ElemCollapse K L) : IsSimplicialComplex L := by
  obtain ⟨s, t, _, _, hst, _, hunique, rfl⟩ := h
  constructor
  · intro r hr
    simp only [Finset.mem_erase] at hr
    exact hK.1 r hr.2.2
  · intro r hr q hq hqr
    simp only [Finset.mem_erase] at hr ⊢
    refine ⟨?_, ?_, hK.2 r hr.2.2 q hq hqr⟩
    · rintro rfl
      exact hr.2.1 (hunique r hr.2.2 (Finset.ssubset_iff_subset_ne.mpr ⟨hqr, hr.1.symm⟩))
    · rintro rfl
      exact hr.2.1 (hunique r hr.2.2 (lt_of_lt_of_le hst hqr))

/-- In a last collapse, the larger face would contain two missing triangles, each of which
would have to be the smaller face removed in that same step. -/
private lemma no_last_collapse {K : Finset Face} (hK : IsSimplicialComplex K)
    (h : ElemCollapse K counterexample) : False := by
  obtain ⟨s, t, hs, ht, _, hcard, _, hS⟩ := h
  have hspos := Finset.card_pos.mpr (hK.1 s hs)
  have hsnot : s ∉ counterexample := by simp [hS]
  have hslarge : 3 ≤ s.card := by
    by_contra! hsmall
    have hcards : s.card = 1 ∨ s.card = 2 := by omega
    exact hsnot (small_faces (by simpa using hcards))
  have htlarge : 4 ≤ t.card := by omega
  obtain ⟨q, hqt, hqcard⟩ := Finset.exists_subset_card_eq htlarge
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
    (missing_triangles q (by simp [hqcard]))
  have eq_small {r : Face} (hr : r ∈ q.powersetCard 3 \ counterexample) : r = s := by
    obtain ⟨hrq, hrcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hr).1
    have hrK := hK.2 t ht r (Finset.card_pos.mp (by omega)) (hrq.trans hqt)
    have hrt : r ≠ t := by
      intro heq
      rw [heq] at hrcard
      omega
    simpa [hS, hrt, hrK] using (Finset.mem_sdiff.mp hr).2
  exact hab ((eq_small ha).trans (eq_small hb).symm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214493.main) := by
  intro h
  have hfull : IsSimplicialComplex (fullSimplex 7) := by
    constructor
    · intro s hs
      exact (Finset.mem_filter.mp hs).2
    · intro _ _ s hs _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
  have hproper : fullSimplex 7 ≠ counterexample := by
    intro heq
    have hu : (Finset.univ : Face) ∈ fullSimplex 7 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩
    rw [heq] at hu
    exact (by decide +kernel : (Finset.univ : Face) ∉ counterexample) hu
  have hreachable {K : Finset Face} (hK : CollapsesTo (fullSimplex 7) K) :
      IsSimplicialComplex K ∧ K ≠ counterexample := by
    induction hK with
    | refl => exact ⟨hfull, hproper⟩
    | tail _ hstep ih =>
      refine ⟨collapse_preserves_complex ih.1 hstep, ?_⟩
      intro heq
      exact no_last_collapse ih.1 (heq ▸ hstep)
  exact (hreachable (h 7 counterexample counterexample_complex counterexample_collapsible)).2 rfl
