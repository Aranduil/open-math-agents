import Mathlib

/-!
# Finite classifying spaces for subgroups of surface mapping class groups

Source: https://mathoverflow.net/questions/111047
Problem: https://lefttosolve.com/p/mo-111047
Credit: @nlhoahiep

Let `π` be the fundamental group of a closed orientable surface, `G` a torsion-free subgroup of
`Out(π)` and `Γ` the preimage of `G` in `Aut(π)`, so that `1 → π → Γ → G → 1` is exact. If `Γ` has a
finite `K(Γ, 1)`, does `G` have a finite `K(G, 1)`?

Conventions:
* `π` is given by the standard presentation of genus `g`. The genus is at least 2, because the
  sequence above, with `π` embedded by inner automorphisms, needs `π` to have trivial centre.
* A group has a finite `K(·, 1)` exactly when it is finitely presented and of type (FL), by the
  theorem of Wall quoted in the source. This is taken as the definition here.
* Type (FL): there is an exact sequence `0 → F_k → ⋯ → F_1 → F_0 → ℤ → 0` of modules over the group
  ring, with every `F_i` free of finite rank and `ℤ` the trivial module.
* Torsion-free means that 1 is the only element of finite order.
* `main` states that the answer is yes. Its negation answers the question too.
-/

namespace OMA.S_mo_111047

/-- The fundamental group of the closed orientable surface of genus `g`: generators `a i`, `b i`
and the one relation `[a 0, b 0] [a 1, b 1] ⋯ = 1`. -/
abbrev SurfaceGroup (g : ℕ) : Type :=
  PresentedGroup {(List.ofFn fun i : Fin g =>
    let a : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (Sum.inl i)
    let b : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (Sum.inr i)
    a * b * a⁻¹ * b⁻¹).prod}

/-- The inner automorphisms. -/
abbrev Inn (P : Type) [Group P] : Subgroup (MulAut P) := (MulAut.conj : P →* MulAut P).range

instance (P : Type) [Group P] : (Inn P).Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ φ
    refine ⟨φ x, MulEquiv.ext fun y => ?_⟩
    simp [MulAut.conj_apply]

/-- The outer automorphism group. -/
abbrev Out (P : Type) [Group P] : Type := MulAut P ⧸ Inn P

/-- `H` is of type (FL): the trivial module `ℤ` has a finite resolution by free modules `R ^ r i` of
finite rank over the group ring `R = ℤ[H]`. -/
def IsTypeFL (H : Type) [Group H] : Prop :=
  ∃ (r : ℕ → ℕ)
    (ε : (Fin (r 0) → MonoidAlgebra ℤ H) →+ ℤ)
    (d : ∀ i, (Fin (r (i + 1)) → MonoidAlgebra ℤ H) →ₗ[MonoidAlgebra ℤ H]
      (Fin (r i) → MonoidAlgebra ℤ H)),
    (∃ k, ∀ i, k ≤ i → r i = 0) ∧
    (∀ (h : H) x, ε (MonoidAlgebra.of ℤ H h • x) = ε x) ∧ Function.Surjective ε ∧
    (∀ x, ε x = 0 ↔ ∃ y, d 0 y = x) ∧ ∀ i x, d i x = 0 ↔ ∃ y, d (i + 1) y = x

/-- `H` has a finite `K(H, 1)`, in the algebraic form given by Wall's theorem. -/
def HasFiniteClassifyingSpace (H : Type) [Group H] : Prop :=
  Group.IsFinitelyPresented H ∧ IsTypeFL H

/-- For torsion-free `G ≤ Out(π)`, a finite classifying space for the preimage of `G` in `Aut(π)`
gives one for `G`. -/
theorem main : ∀ g : ℕ, 2 ≤ g → ∀ G : Subgroup (Out (SurfaceGroup g)),
    (∀ x : G, IsOfFinOrder x → x = 1) →
    HasFiniteClassifyingSpace (G.comap (QuotientGroup.mk' (Inn (SurfaceGroup g)))) →
      HasFiniteClassifyingSpace G := by
  sorry

end OMA.S_mo_111047
