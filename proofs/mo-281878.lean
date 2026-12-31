import OMAStatements.S_mo_281878

namespace OMA_mo_281878_Aux

open OMA.S_mo_281878

private lemma extreme_of_reachable (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ)
    (x : Option (Fin n) → ℝ)
    (hx : x ∈ DiffPolyhedron n E c)
    (hreach : ∀ i : Option (Fin n), Relation.ReflTransGen (TightAdj E c x) none i) :
    x ∈ (DiffPolyhedron n E c).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hdiff (u v : Option (Fin n)) (h : (u,v) ∈ E) (e : x u - x v = c u v) :
      x₁ u - x₁ v = c u v := by
    have h1 : x₁ u - x₁ v ≤ c u v := hx₁.2 (u,v) h
    have h2 : x₂ u - x₂ v ≤ c u v := hx₂.2 (u,v) h
    refine h1.eq_or_lt.resolve_right fun hlt => ?_
    have hu := congrFun hcomb u
    have hv := congrFun hcomb v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv
    linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left h2 hb.le,
      congrArg (fun t => t*c u v) hab]
  ext i
  induction hreach i with
  | refl => rw [hx₁.1, hx.1]
  | tail _ hadj ih =>
    rcases hadj with ⟨h,e⟩|⟨h,e⟩ <;> linarith [hdiff _ _ h e]

private lemma reachable_of_extreme (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ)
    (x : Option (Fin n) → ℝ)
    (hx : x ∈ (DiffPolyhedron n E c).extremePoints ℝ) :
    ∀ i : Option (Fin n), Relation.ReflTransGen (TightAdj E c x) none i := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  classical
  let S : Option (Fin n) → Prop := fun i => ¬ Relation.ReflTransGen (TightAdj E c x) none i
  have hS_none : ¬ S none := fun h => h Relation.ReflTransGen.refl
  let cross := E.filter (fun p => (S p.1 ∧ ¬ S p.2) ∨ (¬ S p.1 ∧ S p.2))
  have hcross_pos : ∀ p ∈ cross, 0 < c p.1 p.2 - (x p.1 - x p.2) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpE, hcross⟩
    have hle : x p.1 - x p.2 ≤ c p.1 p.2 := hx.1.2 p hpE
    have hne : x p.1 - x p.2 ≠ c p.1 p.2 := by
      intro heq
      rcases hcross with ⟨hS1, hnS2⟩ | ⟨hnS1, hS2⟩
      · exact hS1 ((not_not.mp hnS2).tail (Or.inr ⟨hpE,heq⟩))
      · exact hS2 ((not_not.mp hnS1).tail (Or.inl ⟨hpE,heq⟩))
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  obtain ⟨ε, hε, he⟩ : ∃ ε > 0, ∀ p ∈ cross, ε ≤ c p.1 p.2 - (x p.1 - x p.2) := by
    by_cases h : cross.Nonempty
    · exact ⟨cross.inf' h _, (Finset.lt_inf'_iff h).mpr hcross_pos,
        fun p hp => Finset.inf'_le _ hp⟩
    · exact ⟨1, one_pos, fun p hp => (h ⟨p,hp⟩).elim⟩
  let u (t : ℝ) (i : Option (Fin n)) := if S i then x i + t else x i
  have hu (t : ℝ) (ht : |t| ≤ ε) : u t ∈ DiffPolyhedron n E c := by
    refine ⟨by simp [u,hS_none,hx.1.1],fun p hp => ?_⟩
    rw [abs_le] at ht
    simp only [u]
    split_ifs with a b b
    · linarith [hx.1.2 p hp]
    · linarith [he p (Finset.mem_filter.mpr ⟨hp,Or.inl ⟨a,b⟩⟩)]
    · linarith [he p (Finset.mem_filter.mpr ⟨hp,Or.inr ⟨a,b⟩⟩)]
    · exact hx.1.2 p hp
  have hseg : x ∈ openSegment ℝ (u ε) (u (-ε)) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    by_cases h : S i <;> simp [u,h] <;> ring
  have heq := (mem_extremePoints_iff_left.mp hx).2 _ (hu ε (abs_of_pos hε).le)
    _ (hu (-ε) (by simp [abs_of_pos hε])) hseg
  have h0 := congrFun heq i₀
  simp [u, S, hi₀] at h0
  linarith

private lemma extreme_int (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ)
    (hc : ∀ p ∈ E, ∃ k : ℤ, c p.1 p.2 = k)
    (x : Option (Fin n) → ℝ)
    (hx : x ∈ (DiffPolyhedron n E c).extremePoints ℝ) :
    ∀ i : Option (Fin n), ∃ k : ℤ, x i = k := by
  have hreach := reachable_of_extreme n E c x hx
  intro i
  induction hreach i with
  | refl => exact ⟨0, by simp [hx.1.1]⟩
  | tail _ hadj ih =>
      rcases ih with ⟨k₁, hk₁⟩
      rcases hadj with ⟨hmem, heq⟩ | ⟨hmem, heq⟩
      · obtain ⟨k₂, hk₂⟩ := hc _ hmem
        exact ⟨k₁ - k₂, by push_cast; linarith⟩
      · obtain ⟨k₂, hk₂⟩ := hc _ hmem
        exact ⟨k₁ + k₂, by push_cast; linarith⟩

private lemma extreme_unique_of_tight (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ)
    (x y : Option (Fin n) → ℝ)
    (hx : x ∈ (DiffPolyhedron n E c).extremePoints ℝ)
    (hy : y ∈ (DiffPolyhedron n E c).extremePoints ℝ)
    (htight : ∀ p ∈ E, x p.1 - x p.2 = c p.1 p.2 ↔ y p.1 - y p.2 = c p.1 p.2) :
    x = y := by
  have hreach := reachable_of_extreme n E c x hx
  ext i
  induction hreach i with
  | refl => rw [hx.1.1, hy.1.1]
  | tail _ hadj ih =>
      rcases hadj with ⟨hmem, heq⟩ | ⟨hmem, heq⟩
      · have heqy : y _ - y _ = c _ _ := (htight _ hmem).mp heq
        linarith
      · have heqy : y _ - y _ = c _ _ := (htight _ hmem).mp heq
        linarith

private lemma extreme_finite (n : ℕ)
    (E : Finset (Option (Fin n) × Option (Fin n)))
    (c : Option (Fin n) → Option (Fin n) → ℝ) :
    ((DiffPolyhedron n E c).extremePoints ℝ).Finite := by
  classical
  let active : (Option (Fin n) → ℝ) → Finset (Option (Fin n) × Option (Fin n)) :=
    fun x => E.filter (fun p => x p.1 - x p.2 = c p.1 p.2)
  have hinj : Set.InjOn active ((DiffPolyhedron n E c).extremePoints ℝ) := by
    intro x hx y hy hxy
    refine extreme_unique_of_tight n E c x y hx hy fun p hp => ?_
    have h1 : p ∈ active x ↔ p ∈ active y := by rw [hxy]
    simpa [active, hp] using h1
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

end OMA_mo_281878_Aux

theorem OMA.solution : type_of% @OMA.S_mo_281878.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n E c x hx
    exact ⟨OMA_mo_281878_Aux.reachable_of_extreme n E c x,
      OMA_mo_281878_Aux.extreme_of_reachable n E c x hx⟩
  · exact OMA_mo_281878_Aux.extreme_int
  · intro n E c
    exact ⟨OMA_mo_281878_Aux.extreme_unique_of_tight n E c,
      OMA_mo_281878_Aux.extreme_finite n E c⟩
