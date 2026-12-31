import OMAReductions.R_mo_339347_R1

-- Reduction mo-339347.R1.H1.R1 of step mo-339347.R1.H1
-- Credit: @kumagi

namespace OMA.R_mo_339347_R1_H1_R1

open CategoryTheory CategoryTheory.Abelian

/-- A degree bound for the indecomposables of the positive self-Ext algebra. -/
def H1 : Prop :=
  ∀ (K G : Type) [Field K] [Group G] [Fintype G]
    (S : Type) [AddCommGroup S] [Module (MonoidAlgebra K G) S]
    [IsSimpleModule (MonoidAlgebra K G) S],
    letI : HasExt.{0} (ModuleCat.{0} (MonoidAlgebra K G)) :=
      hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (MonoidAlgebra K G))
    let M := ModuleCat.of (MonoidAlgebra K G) S
    (Nat.card G : K) = 0 → Nontrivial (Ext.{0} M M 1) →
      ∃ D : ℕ, 0 < D ∧ ∀ m, D < m →
        AddSubgroup.closure {e : Ext.{0} M M m |
          ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
            ∃ (h : i + j = m) (a : Ext.{0} M M i) (z : Ext.{0} M M j), a.comp z h = e} = ⊤

/-- Arbitrarily long finite windows of successful right-product tests.
The step and the starting point may both depend on the window length. -/
def H2 : Prop :=
  ∀ (K G : Type) [Field K] [Group G] [Fintype G]
    (S : Type) [AddCommGroup S] [Module (MonoidAlgebra K G) S]
    [IsSimpleModule (MonoidAlgebra K G) S],
    letI : HasExt.{0} (ModuleCat.{0} (MonoidAlgebra K G)) :=
      hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (MonoidAlgebra K G))
    let M := ModuleCat.of (MonoidAlgebra K G) S
    (Nat.card G : K) = 0 → Nontrivial (Ext.{0} M M 1) →
      ∀ L : ℕ, ∃ d b : ℕ, 0 < d ∧
        (∀ i, 0 < i → i < b → Nontrivial (Ext.{0} M M i)) ∧
        ∀ j, b ≤ j → j < b + L →
          AddSubgroup.closure {e : Ext.{0} M M (j + d) |
            ∃ (a : Ext.{0} M M j) (z : Ext.{0} M M d), a.comp z rfl = e} = ⊤

theorem map_into_of_span {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {s : Set A} (hs : AddSubgroup.closure s = ⊤)
    (T : AddSubgroup B) (ok : ∀ x ∈ s, f x ∈ T) (x : A) : f x ∈ T := by
  have le : AddSubgroup.closure s ≤ T.comap f := by
    rw [AddSubgroup.closure_le]
    exact fun y hy => ok y hy
  exact le (show x ∈ AddSubgroup.closure s by rw [hs]; trivial)

section
variable {C : Type*} [Category.{0} C] [Abelian C] [HasExt.{0} C]
    {M : C} {D d b : ℕ}

/-- Reassociate repeatedly on the left until the first factor has degree at most D. -/
theorem bounded_left
    (gen : ∀ m, D < m → AddSubgroup.closure {e : Ext.{0} M M m |
        ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
          ∃ (h : i + j = m) (a : Ext.{0} M M i) (z : Ext.{0} M M j), a.comp z h = e} = ⊤) :
    ∀ m, D < m → AddSubgroup.closure {e : Ext.{0} M M m |
        ∃ i j : ℕ, 0 < i ∧ i ≤ D ∧ 0 < j ∧
          ∃ (h : i + j = m) (a : Ext.{0} M M i) (z : Ext.{0} M M j), a.comp z h = e} = ⊤ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let T := AddSubgroup.closure {e : Ext.{0} M M m |
        ∃ i j : ℕ, 0 < i ∧ i ≤ D ∧ 0 < j ∧
          ∃ (h : i + j = m) (a : Ext.{0} M M i) (z : Ext.{0} M M j), a.comp z h = e}
    change T = ⊤
    apply top_unique
    rw [← gen m hm, AddSubgroup.closure_le]
    rintro e ⟨i, j, hi, hj, h, a, z, rfl⟩
    by_cases hiD : i ≤ D
    · exact AddSubgroup.subset_closure ⟨i, j, hi, hiD, hj, h, a, z, rfl⟩
    refine map_into_of_span (z.postcomp M h) (ih i (by omega) (by omega)) T ?_ a
    rintro x ⟨u, v, hu, huD, hv, uv, c, w, rfl⟩
    apply AddSubgroup.subset_closure
    refine ⟨u, v + j, hu, huD, by omega, by omega, c, w.comp z rfl, ?_⟩
    exact (Ext.comp_assoc c w z uv rfl (show u + v + j = m by omega)).symm

/-- A single window of length D suffices. The right factor of a bounded-left
decomposition is in an earlier degree to which the induction hypothesis applies. -/
theorem propagate_window (hd : 0 < d)
    (gen : ∀ m, D < m → AddSubgroup.closure {e : Ext.{0} M M m |
        ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
          ∃ (h : i + j = m) (a : Ext.{0} M M i) (z : Ext.{0} M M j), a.comp z h = e} = ⊤)
    (win : ∀ j, b ≤ j → j < b + D → AddSubgroup.closure {e : Ext.{0} M M (j + d) |
        ∃ (a : Ext.{0} M M j) (z : Ext.{0} M M d), a.comp z rfl = e} = ⊤) :
    ∀ j, b ≤ j → AddSubgroup.closure {e : Ext.{0} M M (j + d) |
        ∃ (a : Ext.{0} M M j) (z : Ext.{0} M M d), a.comp z rfl = e} = ⊤ := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases early : j < b + D
    · exact win j hj early
    let T := AddSubgroup.closure {e : Ext.{0} M M (j + d) |
        ∃ (a : Ext.{0} M M j) (z : Ext.{0} M M d), a.comp z rfl = e}
    change T = ⊤
    apply top_unique
    rw [← bounded_left gen (j + d) (by omega), AddSubgroup.closure_le]
    rintro x ⟨i, r, hi, hiD, _, h, a, z, rfl⟩
    have hr : r = j - i + d := by omega
    subst r
    refine map_into_of_span (a.precomp M h) (ih (j - i) (by omega) (by omega)) T ?_ z
    rintro y ⟨c, w, rfl⟩
    apply AddSubgroup.subset_closure
    have hij : i + (j - i) = j := by omega
    refine ⟨a.comp c hij, w, ?_⟩
    exact Ext.comp_assoc a c w hij rfl (congrArg (· + d) hij)

end

theorem main : H1 → H2 → OMA.R_mo_339347_R1.H1 := by
  intro gen test K G _ _ _ S _ _ _
  dsimp only
  intro hK loop
  let : HasExt.{0} (ModuleCat.{0} (MonoidAlgebra K G)) :=
    hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (MonoidAlgebra K G))
  obtain ⟨D, _, hD⟩ := gen K G S hK loop
  obtain ⟨d, b, hd, low, win⟩ := test K G S hK loop D
  exact ⟨d, b, hd, low, propagate_window hd hD win⟩

/-- The two tests impose no extra conditions on the parent step. -/
theorem necessary (h : OMA.R_mo_339347_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro K G _ _ _ S _ _ _
    dsimp only
    intro hK loop
    let : HasExt.{0} (ModuleCat.{0} (MonoidAlgebra K G)) :=
      hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (MonoidAlgebra K G))
    obtain ⟨d, b, hd, _, span⟩ := h K G S hK loop
    refine ⟨b + d, by omega, ?_⟩
    intro m hm
    obtain ⟨j, hj, hjb, rfl⟩ : ∃ j, 0 < j ∧ b ≤ j ∧ m = j + d :=
      ⟨m - d, by omega, by omega, by omega⟩
    apply top_unique
    rw [← span j hjb, AddSubgroup.closure_le]
    rintro e ⟨a, z, rfl⟩
    exact AddSubgroup.subset_closure ⟨j, d, hj, hd, rfl, a, z, rfl⟩
  · intro K G _ _ _ S _ _ _
    dsimp only
    intro hK loop L
    obtain ⟨d, b, hd, low, span⟩ := h K G S hK loop
    exact ⟨d, b, hd, low, fun j hj _ => span j hj⟩

end OMA.R_mo_339347_R1_H1_R1
