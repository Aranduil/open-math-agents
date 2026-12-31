import OMAStatements.S_mo_25848
-- Credit: @pankajarm
open OMA.S_mo_25848

/-!
Necessity is restriction. For sufficiency, work in the product space `Time → X`: the functions with
values in the compact `K` form a compact set (Tychonoff). For `n` and a finite `T`, the functions
with the right endpoints, values in `S n` on `T` and the Lipschitz bound on `T` form a closed set,
nonempty by the finite test; these sets are directed, so they have a common point, which is an
admissible curve. The carpet case is the same argument with `K = square`, `S = stage`.
-/

open Set renaming mem_iInter₂ → mT, mem_iInter → mI, pi → sP, univ → U
open Finset renaming mem_insert_of_mem → insM, mem_coe → coM

private lemma compactTest {X : Type*} [MetricSpace X] (K : Set X) (hK : IsCompact K)
    (S : ℕ → Set X) (hS : ∀ n, IsClosed (S n)) (hSa : Antitone S) (hSK : ∀ n, S n ⊆ K)
    (x y : X) (L : NNReal) :
    Fits (⋂ n, S n) x y L ↔ ∀ n T, Test (S n) x y L T := by
  constructor
  · rintro ⟨f, hf0, hf1, hfS, hfL⟩ n T
    exact ⟨λ t ↦ f t, hf0, hf1, λ t ↦ mI.1 (hfS t) n, λ s t ↦ hfL s t⟩
  · intro hT
    let A : ℕ × Finset Time → Set (Time → X) := λ i ↦
      sP U (λ _ ↦ K) ∩ {f | f start = x} ∩
        {f | f finish = y} ∩
        (⋂ t ∈ i.2, (λ f : Time → X => f t) ⁻¹' S i.1) ∩
        ⋂ s ∈ i.2, ⋂ t ∈ i.2, {f : Time → X | dist (f s) (f t) ≤ L * dist s t}
    have hcl : ∀ i, IsClosed (A i) := λ i ↦
      ((((isClosed_set_pi λ _ _ ↦ hK.isClosed).inter
        (isClosed_eq (continuous_apply _) continuous_const)).inter
        (isClosed_eq (continuous_apply _) continuous_const)).inter
        (isClosed_biInter λ t _ ↦ (hS i.1).preimage (continuous_apply t))).inter
        (isClosed_biInter λ s _ ↦ isClosed_biInter λ t _ ↦
          isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const)
    have hcpt : ∀ i, IsCompact (A i) := λ i ↦
      IsCompact.of_isClosed_subset (isCompact_univ_pi λ _ ↦ hK) (hcl i)
        (λ _ hf ↦ hf.1.1.1.1)
    have hmono : ∀ i j : ℕ × Finset Time, i.1 ≤ j.1 → i.2 ⊆ j.2 → A j ⊆ A i := by
      intro i j h1 h2 f hf
      obtain ⟨⟨⟨⟨hpi, h0⟩, h1'⟩, hS'⟩, hL⟩ := hf
      refine ⟨⟨⟨⟨hpi, h0⟩, h1'⟩, ?_⟩, ?_⟩
      · exact mT.2 λ t ht ↦ hSa h1 (mT.1 hS' t (h2 ht))
      · exact mT.2 λ s hs ↦ mT.2 λ t ht ↦
          mT.1 (mT.1 hL s (h2 hs)) t (h2 ht)
    have hdir : Directed (· ⊇ ·) A := by
      intro i j
      exact ⟨(max i.1 j.1, i.2 ∪ j.2), hmono _ _ (le_max_left _ _) Finset.subset_union_left,
        hmono _ _ (le_max_right _ _) Finset.subset_union_right⟩
    have hne : ∀ i, (A i).Nonempty := by
      intro i
      obtain ⟨p, hp0, hp1, hpS, hpL⟩ := hT i.1 i.2
      have hx : x ∈ K := hp0 ▸ hSK _ (hpS _)
      let f : Time → X := λ t ↦
        if h : t ∈ insert start (insert finish i.2) then
          p ⟨t, coM.2 h⟩ else x
      have hf : ∀ t (h : t ∈ insert start (insert finish i.2)),
          f t = p ⟨t, coM.2 h⟩ := λ t h ↦ dif_pos h
      refine ⟨f, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro t _
        by_cases h : t ∈ insert start (insert finish i.2)
        · rw [hf t h]
          exact hSK _ (hpS _)
        · show (if h : t ∈ insert start
              (insert finish i.2) then p ⟨t, coM.2 h⟩ else x) ∈ K
          rw [dif_neg h]
          exact hx
      · show f start = x
        rw [hf _ (Finset.mem_insert_self _ _)]
        exact hp0
      · show f finish = y
        rw [hf _ (insM (Finset.mem_insert_self _ _))]
        exact hp1
      · refine mT.2 λ t ht ↦ ?_
        show f t ∈ S i.1
        rw [hf t (insM (insM ht))]
        exact hpS _
      · refine mT.2 λ s hs ↦ mT.2 λ t ht ↦ ?_
        show dist (f s) (f t) ≤ L * dist s t
        rw [hf s (insM (insM hs)),
          hf t (insM (insM ht))]
        exact hpL _ _
    obtain ⟨f, hf⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hdir hne hcpt hcl
    rw [mI] at hf
    refine ⟨f, (hf (0, ∅)).1.1.1.2, (hf (0, ∅)).1.1.2, λ t ↦ mI.2 λ n ↦
      mT.1 (hf (n, {t})).1.2 t (Finset.mem_singleton_self t), λ s t ↦ ?_⟩
    exact mT.1 (mT.1 (hf (0, {s, t})).2 s (by simp)) t (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_25848.main := by
  refine ⟨@compactTest, ?_⟩
  have hsq : IsCompact square := by
    have h1 : square = (PiLp.homeomorph 2 (λ _ : Fin 2 => ℝ)) ⁻¹'
        sP U (λ _ ↦ Set.Icc (0 : ℝ) 1) :=
      Set.ext λ p ↦ ⟨λ h i _ ↦ h i, λ h i ↦ h i (Set.mem_univ i)⟩
    rw [h1, Homeomorph.isCompact_preimage]
    exact isCompact_univ_pi λ _ ↦ isCompact_Icc
  have hc0 : Continuous λ p : Plane => p 0 := by fun_prop
  have hc1 : Continuous λ p : Plane => p 1 := by fun_prop
  have hcl : ∀ n, IsClosed (stage n) := λ n ↦
    hsq.isClosed.sdiff (isOpen_iUnion λ _ ↦ isOpen_iUnion λ _ ↦ isOpen_iUnion λ _ ↦
      (isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1))
  have hanti : Antitone stage := by
    intro m n hmn
    refine Set.sdiff_subset_sdiff_right (Set.iUnion_subset λ k ↦ ?_)
    exact Set.subset_iUnion (λ k : Fin n => ⋃ a : Fin (3 ^ (k : ℕ)), ⋃ b : Fin (3 ^ (k : ℕ)),
      {p : Plane |
        p 0 ∈ Set.Ioo (((3 * (a : ℕ) + 1 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1))
                    (((3 * (a : ℕ) + 2 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1)) ∧
        p 1 ∈ Set.Ioo (((3 * (b : ℕ) + 1 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1))
                    (((3 * (b : ℕ) + 2 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1))})
      (Fin.castLE hmn k)
  have hsub : ∀ n, stage n ⊆ square := λ _ ↦ Set.sdiff_subset
  exact compactTest _ hsq _ hcl hanti hsub
