import OMAStatements.S_mo_191485
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic

/-!
Credit: @bigdegenenergy

For a subgroup K of a group with a finite-index lattice L, the pullback
of L to K has finite index. The PID submodule theorem gives it a finite
ℤ-basis. It is thus a complete-graph RAAG, which acts on the full Cayley
vertex set with the identity as its sole orbit representative.

Both hypotheses use groups in Type 0. This loses no generality for the
combination: an ambient virtually compact special group is small, as its
underlying type is equivalent to a finite coset space times a subgroup
that embeds in a small RAAG. We split on the lattice condition in the
small model and transport the centralizer result back.
-/

namespace OMA.R_mo_191485_R1

open OMA.S_mo_191485 (VirtuallyCompactSpecial)

private theorem vcss_small {G : Type*} [Group G] (h : VirtuallyCompactSpecial G) :
    Small.{0} G := by
  obtain ⟨L, hL, _, _, φ, hφ, _⟩ := h
  let _ : L.FiniteIndex := hL
  letI := Fintype.ofFinite (G ⧸ L)
  let e := L.groupEquivQuotientProdSubgroup
  let q := Fintype.equivFin (G ⧸ L)
  apply small_of_injective (f := fun x : G => (q (e x).1, φ (e x).2))
  intro x y hxy
  apply e.injective
  exact Prod.ext (q.injective (congrArg Prod.fst hxy)) (hφ (congrArg Prod.snd hxy))

private theorem vcss_transport {G J : Type*} [Group G] [Group J]
    (e : G ≃* J) (h : VirtuallyCompactSpecial G) : VirtuallyCompactSpecial J := by
  obtain ⟨L, hL, n, Γ, φ, hφ, C, hC, hconv, hstable, F, hF, hFC, horbit⟩ := h
  let r := e.subgroupMap L
  refine ⟨L.map (e : G →* J), ?_, n, Γ, φ.comp r.symm.toMonoidHom,
    hφ.comp r.symm.injective, C, hC, hconv, ?_, F, hF, hFC, ?_⟩
  · rw [Subgroup.finiteIndex_iff, Subgroup.index_map_equiv]
    exact hL.index_ne_zero
  · intro y x hx
    exact hstable (r.symm y) x hx
  · intro x hx
    obtain ⟨y, hy, l, hl⟩ := horbit x hx
    refine ⟨y, hy, r l, ?_⟩
    change φ (r.symm (r l)) * y = x
    rw [r.symm_apply_apply]
    exact hl

private theorem centralizer_map_eq {G J : Type*} [Group G] [Group J]
    (e : G ≃* J) (g : G) :
    (Subgroup.centralizer ({g} : Set G)).map e.toMonoidHom =
      Subgroup.centralizer ({e g} : Set J) := by
  rw [Subgroup.map_equiv_eq_comap_symm']
  ext x
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg e h
  · intro h
    simpa only [map_mul, MulEquiv.symm_apply_apply] using congrArg e.symm h

def H1 : Prop :=
  ∀ (G : Type) [Group G] (L : Subgroup G) (n : ℕ),
    L.FiniteIndex → Nonempty (L ≃* Multiplicative (Fin n → ℤ)) →
    ∀ K : Subgroup G, VirtuallyCompactSpecial K

def H2 : Prop :=
  ∀ (G : Type) [Group G], VirtuallyCompactSpecial G →
    (¬ ∃ (L : Subgroup G) (n : ℕ),
      L.FiniteIndex ∧ Nonempty (L ≃* Multiplicative (Fin n → ℤ))) →
    ∀ g : G, VirtuallyCompactSpecial ↥(Subgroup.centralizer ({g} : Set G))

theorem main : H1 → H2 → type_of% @OMA.S_mo_191485.main := by
  classical
  intro h1 h2 G _ hG g
  let _ := vcss_small hG
  let e : G ≃* Shrink.{0} G := (Shrink.mulEquiv (α := G)).symm
  have hs : VirtuallyCompactSpecial ↥(Subgroup.centralizer ({e g} : Set (Shrink.{0} G))) := by
    by_cases h : ∃ (L : Subgroup (Shrink.{0} G)) (n : ℕ),
        L.FiniteIndex ∧ Nonempty (L ≃* Multiplicative (Fin n → ℤ))
    · obtain ⟨L, n, hL, he⟩ := h
      exact h1 _ L n hL he (Subgroup.centralizer ({e g} : Set (Shrink.{0} G)))
    · exact h2 _ (vcss_transport e hG) h (e g)
  let r := (e.subgroupMap (Subgroup.centralizer ({g} : Set G))).trans
    (MulEquiv.subgroupCongr (centralizer_map_eq e g))
  exact vcss_transport r.symm hs

end OMA.R_mo_191485_R1
