import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

-- Higher-genus h = 1 Zieve conjecture (min(r2) = 3, 2 in a, W + V >= 7, one-const+1) -- 4-Way Split
-- Credit: @pokemonlover1234
--
-- Losslessly splits H1.R1.H2.R1.H4.R1.H1 into four disjoint subcases so every leaf proof compiles
-- comfortably under the CI 1850 KiB size and 16 GiB 4-thread RAM budgets:
-- - H1: 3 <= b.count 1 + c.count 1, 4 notin a, 1 in a (sA >= 1, sBC >= 3)
-- - H2: 3 <= b.count 1 + c.count 1, 4 notin a, 1 notin a (sA = 0, sBC >= 3)
-- - H3: 2 <= b.count 1 + c.count 1, 4 in a (q = 4, sBC >= 2)
-- - H4: (b.count 1 + c.count 1 = 2 and 4 notin a) or b.count 1 + c.count 1 <= 1

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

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
  3 ≤ b.count 1 + c.count 1 → 4 ∉ a → 1 ∈ a →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  ¬ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) →
  ¬ ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∧ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  3 ≤ b.count 1 + c.count 1 → 4 ∉ a → 1 ∉ a →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  ¬ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) →
  ¬ ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∧ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  2 ≤ b.count 1 + c.count 1 → 4 ∈ a →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  ¬ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) →
  ¬ ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∧ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  ((b.count 1 + c.count 1 = 2 ∧ 4 ∉ a) ∨ b.count 1 + c.count 1 ≤ 1) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro hH1 hH2 hH3 hH4 d hd12 a b c
  dsimp only
  intro hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hone_c1
  by_cases hsbc1 : b.count 1 + c.count 1 ≤ 1
  · exact hH4 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hone_c1 (Or.inr hsbc1)
  · by_cases h4in : 4 ∈ a
    · exact hH3 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hone_c1 (by omega) h4in
    · by_cases hsbc3 : 3 ≤ b.count 1 + c.count 1
      · by_cases h1in : 1 ∈ a
        · exact hH1 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hone_c1 hsbc3 h4in h1in
        · exact hH2 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hone_c1 hsbc3 h4in h1in
      · exact hH4 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hone_c1 (Or.inl ⟨by omega, h4in⟩)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
