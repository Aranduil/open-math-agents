import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

-- Higher-genus h = 1 Zieve conjecture (min(r2) = 3, 2 in a, W + V >= 7, one-const+1, sBC=2 or sBC<=1) -- 4-Way Split
-- Credit: @pokemonlover1234
--
-- Losslessly splits H1.R1.H2.R1.H4.R1.H1.R1.H4 into four disjoint subcases so every leaf proof compiles
-- comfortably under the CI 1850 KiB size and 16 GiB 4-thread RAM budgets:
-- - H1: b.count 1 + c.count 1 = 2 and 4 notin a (sBC = 2, sA >= 1, 5 <= q)
-- - H2: b.count 1 + c.count 1 <= 1 and 4 in a (sBC = 1, q = 4)
-- - H3: b.count 1 + c.count 1 <= 1, 4 notin a, const+1 hub W >= 4 (5 <= q, RegA/B/C1/C2)
-- - H4: b.count 1 + c.count 1 <= 1, 4 notin a, const+1 hub W = 3 (5 <= q, W = 3)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1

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
  b.count 1 + c.count 1 = 2 → 4 ∉ a →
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
  b.count 1 + c.count 1 ≤ 1 → 4 ∈ a →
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
  ((∃ W : ℕ, 4 ≤ W ∧ ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V : ℕ, 4 ≤ V ∧ ∀ y ∈ c, y = 1 ∨ y = V)) →
  b.count 1 + c.count 1 ≤ 1 → 4 ∉ a →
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
  ((∀ x ∈ b, x = 1 ∨ x = 3) ∨ (∀ y ∈ c, y = 1 ∨ y = 3)) →
  b.count 1 + c.count 1 ≤ 1 → 4 ∉ a →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro hH1 hH2 hH3 hH4 d hd12 a b c
  dsimp only
  intro hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hone_c1 hcase
  rcases hcase with ⟨hsbc2, h4notin⟩ | hsbc1
  · exact hH1 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hone_c1 hsbc2 h4notin
  · by_cases h4in : 4 ∈ a
    · exact hH2 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1 hone_c1 hsbc1 h4in
    · rcases hone_c1 with ⟨W, hW⟩ | ⟨V, hV⟩
      · have hW3 : 3 ≤ W := by
          have hb_i := hall b (by simp)
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by have := hb_i.2.2; omega : 0 < (b.filter (3 ≤ ·)).card)) with ⟨u, hu⟩
          have hu1 := (Multiset.mem_filter.mp hu).1
          have hu3 := (Multiset.mem_filter.mp hu).2
          rcases hW u hu1 with rfl | rfl <;> omega
        by_cases hW4 : 4 ≤ W
        · exact hH3 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1
            (Or.inl ⟨W, hW4, hW⟩) hsbc1 h4in
        · have hW_eq3 : W = 3 := by omega
          subst hW_eq3
          exact hH4 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1
            (Or.inl hW) hsbc1 h4in
      · have hV3 : 3 ≤ V := by
          have hc_i := hall c (by simp)
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by have := hc_i.2.2; omega : 0 < (c.filter (3 ≤ ·)).card)) with ⟨u, hu⟩
          have hu1 := (Multiset.mem_filter.mp hu).1
          have hu3 := (Multiset.mem_filter.mp hu).2
          rcases hV u hu1 with rfl | rfl <;> omega
        by_cases hV4 : 4 ≤ V
        · exact hH3 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1
            (Or.inr ⟨V, hV4, hV⟩) hsbc1 h4in
        · have hV_eq3 : V = 3 := by omega
          subst hV_eq3
          exact hH4 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_bc1
            (Or.inr hV) hsbc1 h4in

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
