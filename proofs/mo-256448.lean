import OMAStatements.S_mo_256448

open Order

/-- A proper principal ideal is contained in a prime ideal (adapted from `forward` in
proofs/mo-56416.lean). -/
private theorem exists_prime_containing {A : Type} [BooleanAlgebra A] {a : A}
    (ha : a ≠ ⊤) : ∃ J : Ideal A, J.IsPrime ∧ a ∈ J := by
  have hdisjoint : Disjoint (PFilter.principal (⊤ : A) : Set A) (Ideal.principal a : Set A) :=
    Set.disjoint_left.mpr fun _ ht hx => ha (top_le_iff.mp (le_trans ht hx))
  obtain ⟨J, hprime, hle, _⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisjoint
  exact ⟨J, hprime, hle Ideal.mem_principal_self⟩

theorem OMA.solution : type_of% @OMA.S_mo_256448.main := by
  intro A B _ _ _ h x y b
  constructor
  · rintro ⟨g, hxy, hb⟩
    have hzero : g (x \ y) = ⊥ := by
      rw [map_sdiff, sdiff_eq_bot_iff.mpr hxy]
    refine ⟨?_, ?_⟩
    · intro heq
      rw [heq, map_top] at hzero
      exact top_ne_bot hzero
    · simpa only [hzero, symmDiff_bot] using hb (x \ y)
  · rintro ⟨hproper, hb⟩
    obtain ⟨J, hprime, ha⟩ := exists_prime_containing hproper
    classical
    let d := h (x \ y)
    let k (z : A) : B := if z ∈ J then ⊥ else d
    have hk_le (z : A) : k z ≤ d := by
      by_cases hz : z ∈ J <;> simp [k, hz]
    have hk_sup (u v : A) : k (u ⊔ v) = k u ⊔ k v := by
      by_cases hu : u ∈ J <;> by_cases hv : v ∈ J <;>
        simp [k, Ideal.sup_mem_iff, hu, hv]
    have hmem_inf (u v : A) : u ⊓ v ∈ J ↔ u ∈ J ∨ v ∈ J :=
      ⟨hprime.mem_or_mem, fun huv =>
        huv.elim (J.lower inf_le_left) (J.lower inf_le_right)⟩
    have hk_inf (u v : A) : k (u ⊓ v) = k u ⊓ k v := by
      by_cases hu : u ∈ J <;> by_cases hv : v ∈ J <;>
        simp [k, hmem_inf, hu, hv]
    have hdisjoint (z : A) : Disjoint (k z) dᶜ :=
      disjoint_compl_right_iff.mpr (hk_le z)
    -- Keep the original values on the complement of d and use the prime ideal on d.
    let g : BoundedLatticeHom A B := {
      toFun := fun z => h z ⊓ dᶜ ⊔ k z
      map_sup' := fun u v => by
        rw [map_sup, inf_sup_right, hk_sup, sup_sup_sup_comm]
      map_inf' := fun u v => by
        have hleft : (h u ⊓ dᶜ) ⊓ k v = ⊥ :=
          ((hdisjoint v).symm.mono_left inf_le_right).eq_bot
        have hright : k u ⊓ (h v ⊓ dᶜ) = ⊥ :=
          ((hdisjoint u).mono_right inf_le_right).eq_bot
        simp only [map_inf, hk_inf, inf_sup_left, inf_sup_right, hleft, hright,
          sup_bot_eq, bot_sup_eq, inf_inf_inf_comm, inf_idem]
      map_top' := by
        change h ⊤ ⊓ dᶜ ⊔ k ⊤ = ⊤
        simp [k, hprime.toIsProper.top_notMem]
      map_bot' := by
        change h ⊥ ⊓ dᶜ ⊔ k ⊥ = ⊥
        simp [k, J.bot_mem] }
    have hzero : g (x \ y) = ⊥ := by
      change d ⊓ dᶜ ⊔ k (x \ y) = ⊥
      simp [k, ha]
    refine ⟨g, sdiff_eq_bot_iff.mp ((map_sdiff g x y).symm.trans hzero), ?_⟩
    intro z
    have hcut : g z ⊓ dᶜ = h z ⊓ dᶜ := by
      change (h z ⊓ dᶜ ⊔ k z) ⊓ dᶜ = h z ⊓ dᶜ
      rw [inf_sup_right, inf_assoc, inf_idem, (hdisjoint z).eq_bot, sup_bot_eq]
    have hbound : symmDiff (h z) (g z) ≤ d := by
      apply disjoint_compl_right_iff.mp
      rw [disjoint_iff, inf_symmDiff_distrib_right, hcut, symmDiff_self]
    exact hbound.trans hb
