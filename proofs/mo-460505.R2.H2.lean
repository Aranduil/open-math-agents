import OMAReductions.R_mo_460505_R2

-- Credit: @Aranduil. Count the same pencil on two different subsets.
open Set OMA.S_mo_460505

/-- Count a set B away from x by its equal-sized traces on a family of lines through x. -/
private theorem count_traces {T : Type} [Fintype T] {L : Set (Set T)}
    (hl : IsLinearSpace L) {x : T} (B : Set T) (hx : x ∉ B)
    (J : Set (Set T)) (lines : ∀ A ∈ J, A ∈ L ∧ x ∈ A)
    (cover : ∀ y ∈ B, ∃ A ∈ J, y ∈ A)
    (r : ℕ) (size : ∀ A ∈ J, (A ∩ B).ncard = r) :
    B.ncard = r * J.ncard := by
  classical
  have eq : B = ⋃ A ∈ J, A ∩ B := by
    ext y
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hy
      obtain ⟨A, hA, hyA⟩ := cover y hy
      exact ⟨A, hA, hyA, hy⟩
    · rintro ⟨_, _, _, hy⟩
      exact hy
  have disj : J.PairwiseDisjoint (fun A => A ∩ B) := by
    intro A hA E hE hne
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨hyA, hy⟩ ⟨hyE, _⟩
    have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
    obtain ⟨_, _, unique⟩ := hl.2 x y hxy
    exact hne ((unique A ⟨(lines A hA).1, (lines A hA).2, hyA⟩).trans
      (unique E ⟨(lines E hE).1, (lines E hE).2, hyE⟩).symm)
  have fJ := Set.toFinite J
  calc
    B.ncard = (⋃ A ∈ J, A ∩ B).ncard := congrArg Set.ncard eq
    _ = ∑ᶠ A ∈ J, (A ∩ B).ncard := fJ.ncard_biUnion (fun _ _ => Set.toFinite _) disj
    _ = ∑ᶠ _A ∈ J, r := finsum_mem_congr rfl size
    _ = r * J.ncard := by
      rw [finsum_mem_eq_finite_toFinset_sum (fun _ => r) fJ, Finset.sum_const, smul_eq_mul,
        Set.ncard_eq_toFinset_card J fJ, Nat.mul_comm]

theorem OMA.solution : OMA.R_mo_460505_R2.H2 := by
  classical
  intro T _ L k hl hs C D hc hd hcd x hx
  let P := {A ∈ L | x ∈ A ∧ A ⊆ D}
  let V := {A ∈ L | x ∈ A ∧ A ⊆ D \ C}
  have pencil (y : T) (hy : y ∈ D) (hne : y ≠ x) : ∃ A ∈ P, y ∈ A := by
    obtain ⟨A, ⟨ha, hxA, hyA⟩, _⟩ := hl.2 x y hne.symm
    exact ⟨A, ⟨ha, hxA, hd A ha x hx.1 y hy hne.symm hxA hyA⟩, hyA⟩
  have all_lines : (D \ {x}).ncard = (k - 1) * P.ncard := by
    apply count_traces hl _ (show x ∉ D \ {x} by simp) P
      (fun _ h => ⟨h.1, h.2.1⟩) (fun y hy => pencil y hy.1 hy.2)
    intro A hA
    have he : A ∩ (D \ {x}) = A \ {x} :=
      Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hA.2.2 h.1, h.2⟩⟩
    rw [he, ncard_sdiff_singleton_of_mem hA.2.1, hs A hA.1]
  have meeting : C.ncard = 1 * (P \ V).ncard := by
    apply count_traces hl _ hx.2 (P \ V) (fun _ h => ⟨h.1.1, h.1.2.1⟩)
    · intro y hy
      obtain ⟨A, hA, hyA⟩ := pencil y (hcd hy) (fun e => hx.2 (e ▸ hy))
      exact ⟨A, ⟨hA, fun hv => (hv.2.2 hyA).2 hy⟩, hyA⟩
    · intro A hA
      obtain ⟨y, hyA, hy⟩ : ∃ y ∈ A, y ∈ C := by
        by_contra! h
        exact hA.2 ⟨hA.1.1, hA.1.2.1, fun z hz => ⟨hA.1.2.2 hz, h z hz⟩⟩
      refine Set.ncard_eq_one.mpr ⟨y, Set.ext fun z => ⟨?_, ?_⟩⟩
      · intro hz
        exact mem_singleton_iff.mpr (by
          by_contra hne
          exact hx.2 (hc A hA.1.1 z hz.2 y hy hne hz.1 hyA hA.1.2.1))
      · rintro rfl
        exact ⟨hyA, hy⟩
  have hv : V ⊆ P := fun _ h => ⟨h.1, h.2.1, fun _ hy => (h.2.2 hy).1⟩
  change D.ncard = 1 + (k - 1) * (C.ncard + V.ncard)
  rw [← ncard_sdiff_singleton_add_one hx.1, all_lines, meeting, one_mul,
    ncard_sdiff_add_ncard_of_subset hv, Nat.add_comm]

