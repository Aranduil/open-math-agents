import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Higher-genus h = 1 Zieve conjecture (min(r2) = 3, 2 in a, 5 <= p, W + V >= 7, one-const+1 or sBC <= 1) -- 2-Way Split
-- Credit: @pokemonlover1234
--
-- Losslessly splits H1.R1.H2.R1.H4 into two disjoint subcases so both leaf proofs compile
-- comfortably under the CI size and 16 GiB RAM budgets:
-- - H1: one-const+1 with W + V >= 7 (exactly one of b, c is constant-plus-ones)
-- - H2: generic sBC <= 1 with W + V >= 7 (neither const+1, not both-spread-1, b.count 1 + c.count 1 <= 1)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

def H1 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  ¬ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) →
  ¬ ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∧ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  ¬ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) →
  ¬ (∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) → ¬ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V) →
  b.count 1 + c.count 1 ≤ 1 →
  ¬ (∃ W V : ℕ, (∀ x ∈ b, x ≤ W) ∧ W ∈ b ∧ (∀ y ∈ c, y ≤ V) ∧ V ∈ c ∧
    (∀ x ∈ b, x = 1 ∨ W ≤ x + 1) ∧ (∀ y ∈ c, y = 1 ∨ V ≤ y + 1)) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro hH1 hH2 d hd12 a b c
  dsimp only
  intro hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hcase
  by_cases hc1b : ∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W
  · exact hH1 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 (Or.inl hc1b)
  · by_cases hc1c : ∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V
    · exact hH1 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 (Or.inr hc1c)
    · rcases hcase with hb | hc | ⟨hsbc, hnot_sp1⟩
      · exact False.elim (hc1b hb)
      · exact False.elim (hc1c hc)
      · exact hH2 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hc1b hc1c hsbc hnot_sp1

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
