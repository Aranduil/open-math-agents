import OMAStatements.S_mo_327327

-- Reduction mo-327327.R1 of A group of all whose elements are distorted
-- Credit: @koganei
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The point of this split is to get word length out of the hard step.  The original asks for a
-- finitely presented group in which every infinite-order element is DISTORTED, which is a
-- statement about the growth of ‖g ^ n‖.  Osin's finitely generated example works through a
-- purely algebraic mechanism: there every infinite-order element is conjugate to its square, and
-- conjugacy to the square forces logarithmic growth.  So H1 asks for the group with that algebraic
-- property and never mentions wordLength, while H2 is the growth lemma, true in every group.

namespace OMA.R_mo_327327_R1

/-- The existence half, stated algebraically: a finitely presented group that is not a torsion
group, with a finite generating set, in which every element of infinite order is conjugate to its
own square.  Nothing here refers to word length. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
    (∃ g : G, ¬ IsOfFinOrder g) ∧
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ g : G, ¬ IsOfFinOrder g → ∃ h : G, g = h * g ^ 2 * h⁻¹

/-- The growth half, true in every group with every finite generating set: an element of infinite
order that is conjugate to its square is distorted.  Conjugation by h squares g, so g ^ (2 ^ n) is
a conjugate of g by h ^ n and ‖g ^ (2 ^ n)‖ ≤ 2 n ‖h‖ + ‖g‖ grows logarithmically in the exponent,
which no linear lower bound can match. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G) (g : G),
    ¬ IsOfFinOrder g → (∃ h : G, g = h * g ^ 2 * h⁻¹) →
      ¬ OMA.S_mo_327327.Undistorted S g

theorem main : H1 → H2 → type_of% @OMA.S_mo_327327.main := by
  intro h1 h2
  obtain ⟨G, inst, hfp, hinf, S, hS, hconj⟩ := h1
  letI : Group G := inst
  exact ⟨G, inst, hfp, hinf, S, hS, fun g hg => h2 G S g hg (hconj g hg)⟩

end OMA.R_mo_327327_R1
