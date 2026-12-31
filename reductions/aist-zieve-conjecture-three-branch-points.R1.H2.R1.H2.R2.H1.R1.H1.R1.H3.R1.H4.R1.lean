import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.H4.R1 of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.H4
-- Credit: @pokemonlover1234
--
-- Losslessly splits the higher-genus one-sided Const+1 subcase R1.H4 (b Const+1,
-- c not Const+1, w + v >= 7) into the non-divisible / m >= 2 branch and the
-- divisible m = s = 1 branch:
-- 1. H1: m >= 2 or s >= 2 or w does not divide all nontrivial cycles of a (A1_m2 + A1_m1_nondiv).
-- 2. H2: m = 1, s = 1, and w divides all nontrivial cycles of a (A1_m1_div).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

def H1 : Prop :=
  ∀ (d h : ℕ), 2 ≤ h → 11 ≤ d → 7 + 2 * h ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card + 2 * h = d + 2 →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a → 3 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    (∃ w, 3 ≤ w ∧ (∀ x ∈ b, x = w ∨ x = 1) ∧ (4 ≤ w ∨ ∃ y ∈ c, 4 ≤ y) ∧
      ¬ (b.count 1 = 1 ∧ a.count 1 = 1 ∧ ∀ x ∈ a, 2 ≤ x → w ∣ x)) →
    ¬ (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d h : ℕ), 2 ≤ h → 11 ≤ d → 7 + 2 * h ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card + 2 * h = d + 2 →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a → 3 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    (∃ w, 3 ≤ w ∧ (∀ x ∈ b, x = w ∨ x = 1) ∧ (4 ≤ w ∨ ∃ y ∈ c, 4 ≤ y) ∧
      b.count 1 = 1 ∧ a.count 1 = 1 ∧ ∀ x ∈ a, 2 ≤ x → w ∣ x) →
    ¬ (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hr3b hr3c hcb hnot_cc
  rcases hcb with ⟨w, hw3, hbw, hw4_or⟩
  by_cases hdiv : b.count 1 = 1 ∧ a.count 1 = 1 ∧ ∀ x ∈ a, 2 ≤ x → w ∣ x
  · exact h2 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hr3b hr3c
      ⟨w, hw3, hbw, hw4_or, hdiv.1, hdiv.2.1, hdiv.2.2⟩ hnot_cc
  · exact h1 d h hh2 hd11 hdeg a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 hr3b hr3c
      ⟨w, hw3, hbw, hw4_or, hdiv⟩ hnot_cc

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1
