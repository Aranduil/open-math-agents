import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Higher-genus h = 1 Zieve conjecture (min(r2) = 3, 2 in a, 5 <= p, W + V <= 6) -- 2-Way Split
-- Credit: @pokemonlover1234
--
-- Losslessly splits H1.R1.H2.R1.H2 (all elements of b and c at most 3, not both-const+1) into
-- two disjoint subcases so both leaf proofs compile well under the 16 GiB CI RAM budget:
-- - H1: one-const+1 (2 notin b or 2 notin c)
-- - H2: both-have-2 (2 in b and 2 in c)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

def H1 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  (∀ x ∈ b, x ≤ 3) → (∀ y ∈ c, y ≤ 3) →
  ¬ ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∧ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  (2 ∉ b ∨ 2 ∉ c) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  (∀ x ∈ b, x ≤ 3) → (∀ y ∈ c, y ≤ 3) →
  2 ∈ b → 2 ∈ c →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2 d hd12 a b c
  dsimp only
  intro hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hble3 hcle3 hnot_bc1
  by_cases h2b : 2 ∈ b
  · by_cases h2c : 2 ∈ c
    · exact hH2 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hble3 hcle3 h2b h2c
    · exact hH1 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hble3 hcle3 hnot_bc1 (Or.inr h2c)
  · exact hH1 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hble3 hcle3 hnot_bc1 (Or.inl h2b)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
