import OMAStatements.S_mo_232975
import Mathlib.GroupTheory.Solvable

-- Reduction mo-232975.R1 of Galois extensions inside a division ring
-- Credit: @para1lel
-- The subgroup criterion is due to Motiee, Corollary 2.3 of
-- *On normalizers of maximal subfields of division algebras* (2017).

namespace OMA.R_mo_232975_R1

open scoped commutatorElement

/-- Two terms before the derived series first reaches the trivial subgroup,
the subgroup is nonabelian and its second derived subgroup is trivial. -/
private theorem exists_nonabelian_metabelian (G : Type*) [Group G] [Group.IsSolvable G]
    (hnc : ∃ x y : G, x * y ≠ y * x) :
    ∃ H : Subgroup G, (∃ x y : H, x * y ≠ y * x) ∧ derivedSeries H 2 = ⊥ := by
  classical
  have h : ∃ m, derivedSeries G m = ⊥ := Group.IsSolvable.solvable
  have hfirst : derivedSeries G 1 ≠ ⊥ := by
    obtain ⟨x, y, hxy⟩ := hnc
    intro hbot
    have hmem : ⁅x, y⁆ ∈ derivedSeries G 1 :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [hbot] at hmem
    exact hxy (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hmem))
  have hlarge : 2 ≤ Nat.find h := by
    by_contra! hlt
    have hle := derivedSeries_antitone G (show Nat.find h ≤ 1 by omega)
    exact hfirst (le_bot_iff.mp (hle.trans (Nat.find_spec h).le))
  obtain ⟨n, hn⟩ : ∃ n, Nat.find h = n + 2 := ⟨Nat.find h - 2, by omega⟩
  let H := derivedSeries G n
  refine ⟨H, ?_, ?_⟩
  · by_contra! hab
    apply Nat.find_min h (show n + 1 < Nat.find h by omega)
    apply le_bot_iff.mp
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (congrArg Subtype.val (hab ⟨x, hx⟩ ⟨y, hy⟩)))
  · have hmap0 : (derivedSeries H 0).map H.subtype = derivedSeries G n := by
      rw [derivedSeries_zero, ← H.subtype.range_eq_map, H.range_subtype]
    have hmap1 : (derivedSeries H 1).map H.subtype = derivedSeries G (n + 1) := by
      rw [derivedSeries_succ, Subgroup.map_commutator, hmap0, derivedSeries_succ]
    have hmap2 : (derivedSeries H 2).map H.subtype = derivedSeries G (n + 2) := by
      rw [derivedSeries_succ, Subgroup.map_commutator, hmap1, ← derivedSeries_succ]
    rw [← Subgroup.map_eq_bot_iff_of_injective (derivedSeries H 2) H.subtype_injective,
      hmap2, ← hn]
    exact Nat.find_spec h

/-- The multiplicative group of a noncommutative division algebra contains a
nonabelian solvable subgroup. -/
def H1 : Prop :=
  ∀ (F D : Type) [Field F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [Module.Finite F D], (∃ x y : D, x * y ≠ y * x) →
    ∃ H : Subgroup Dˣ, Group.IsSolvable H ∧ ∃ x y : H, x * y ≠ y * x

/-- A nonabelian metabelian subgroup of the unit group suffices for the
existence of a maximal subfield with a nonidentity automorphism over the center. -/
def H2 : Prop :=
  ∀ (F D : Type) [Field F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [Module.Finite F D] (H : Subgroup Dˣ),
    (∃ x y : H, x * y ≠ y * x) → derivedSeries H 2 = ⊥ →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (ι : K →ₐ[F] D),
      Set.range ι = {x : D | ∀ k : K, x * ι k = ι k * x} ∧
        ∃ σ : K ≃ₐ[F] K, ∃ k : K, σ k ≠ k

/-- Skolem–Noether for two embeddings of a field into a finite-dimensional
division algebra over its center. -/
def H3 : Prop :=
  ∀ (F D K : Type) [Field F] [DivisionRing D] [Field K] [Algebra F D] [Algebra F K]
    [Algebra.IsCentral F D] [Module.Finite F D] (ι ι' : K →ₐ[F] D),
    ∃ u : Dˣ, ∀ k : K, ι' k = (u : D) * ι k * (↑(u⁻¹) : D)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_232975.main := by
  intro h1 h2 h3 F D _ _ _ _ _ hnc
  obtain ⟨G, hsol, hnoncomm⟩ := h1 F D hnc
  let _ : Group.IsSolvable G := hsol
  obtain ⟨L, hLnc, hLmet⟩ := exists_nonabelian_metabelian G hnoncomm
  let H := L.map G.subtype
  have e : L ≃* H := L.equivMapOfInjective G.subtype G.subtype_injective
  have hHnc : ∃ x y : H, x * y ≠ y * x := by
    obtain ⟨x, y, hxy⟩ := hLnc
    exact ⟨e x, e y, fun he => hxy (e.injective (by simpa only [map_mul] using he))⟩
  have hHmet : derivedSeries H 2 = ⊥ := by
    rw [← map_derivedSeries_eq (f := e.toMonoidHom) e.surjective, hLmet, Subgroup.map_bot]
  obtain ⟨K, _, _, ι, hcentral, σ, k, hk⟩ := h2 F D H hHnc hHmet
  obtain ⟨u, hu⟩ := h3 F D K ι (ι.comp σ.toAlgHom)
  have hconj (z : K) : ι (σ z) = (u : D) * ι z * (↑(u⁻¹) : D) := hu z
  refine ⟨K, inferInstance, inferInstance, ι, u, hcentral, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have hcomm : (u : D) * ι k = ι k * (u : D) := by
      rw [← ha, ← map_mul, ← map_mul, mul_comm a k]
    apply hk (ι.injective ((hconj k).trans ?_))
    rw [hcomm, mul_assoc]
    simp
  · intro x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨σ z, hconj z⟩
    · rintro ⟨z, hz⟩
      have heq := hconj (σ.symm z)
      rw [AlgEquiv.apply_symm_apply, hz] at heq
      exact ⟨σ.symm z, mul_left_cancel₀ u.ne_zero (mul_right_cancel₀ (u⁻¹).ne_zero heq.symm)⟩

end OMA.R_mo_232975_R1
