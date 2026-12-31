import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

-- Higher-genus h = 1 Zieve conjecture (r2(a) = 3, 2 in a, 3 notin a, a.count 4 < 2) -- 4-Way Regime Reduction
-- Credit: @pokemonlover1234
--
-- Losslessly splits the residual 2 in a, 3 notin a, a.count 4 < 2 leaf (H1.R1.H2) into four disjoint
-- self-contained subcases so each child proof stays comfortably under the CI size and 16 GiB RAM caps:
-- - H1: both-const+1 (b and c are both constant-plus-ones, all W, V >= 3)
-- - H2: W + V <= 6 (all elements of b and c are <= 3, not both-const+1)
-- - H3: both-spread-1 with W + V >= 7 and neither b nor c const+1
-- - H4: W + V >= 7 and (one-const+1 or (generic non-both-spread-1 with sB + sC <= 1))

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

def H1 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  ¬ (∃ A B C B1 : Multiset ℕ, {A, B, C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
    ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
    f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
    ∃ b1 b2 k1 k2 : ℕ, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
    let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
    let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
      if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
      else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
    sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  (∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) → (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  (∀ x ∈ b, x ≤ 3) → (∀ y ∈ c, y ≤ 3) →
  ¬ ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∧ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  ¬ (∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) → ¬ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V) →
  (∃ W V : ℕ, (∀ x ∈ b, x ≤ W) ∧ W ∈ b ∧ (∀ y ∈ c, y ≤ V) ∧ V ∈ c ∧ 7 ≤ W + V ∧
    (∀ x ∈ b, x = 1 ∨ W ≤ x + 1) ∧ (∀ y ∈ c, y = 1 ∨ V ≤ y + 1)) →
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
  ((∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V) ∨
    (b.count 1 + c.count 1 ≤ 1 ∧
      ¬ (∃ W V : ℕ, (∀ x ∈ b, x ≤ W) ∧ W ∈ b ∧ (∀ y ∈ c, y ≤ V) ∧ V ∈ c ∧
        (∀ x ∈ b, x = 1 ∨ W ≤ x + 1) ∧ (∀ y ∈ c, y = 1 ∨ V ≤ y + 1)))) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 hH4 d hd12 a b c
  dsimp only
  intro hall hra3 hcards hboth1 hmulti1 hno_bt h2in h3notin hc4 hcase
  by_cases hbc1 : (∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∧ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)
  · exact hH1 d hd12 a b c hall hra3 hcards hboth1 hmulti1 hno_bt h2in h3notin hc4 hbc1.1 hbc1.2
  · by_cases hle3 : (∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)
    · exact hH2 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hle3.1 hle3.2 hbc1
    · by_cases hc1b : ∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W
      · exact hH4 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hle3 hbc1 (Or.inl hc1b)
      · by_cases hc1c : ∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V
        · exact hH4 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hle3 hbc1 (Or.inr (Or.inl hc1c))
        · have hge7 : ∀ W V : ℕ, (∀ x ∈ b, x ≤ W) → W ∈ b → (∀ y ∈ c, y ≤ V) → V ∈ c → 7 ≤ W + V := by
            intro W V hWb _ hVc _
            have hb_i := hall b (by simp)
            have hc_i := hall c (by simp)
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < (b.filter (3 ≤ ·)).card)) with ⟨u, hu⟩
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < (c.filter (3 ≤ ·)).card)) with ⟨v, hv⟩
            have hW3 : 3 ≤ W := le_trans (Multiset.mem_filter.mp hu).2 (hWb u (Multiset.mem_filter.mp hu).1)
            have hV3 : 3 ≤ V := le_trans (Multiset.mem_filter.mp hv).2 (hVc v (Multiset.mem_filter.mp hv).1)
            by_contra hlt
            exact hle3 ⟨fun x hx => le_trans (hWb x hx) (by omega), fun y hy => le_trans (hVc y hy) (by omega)⟩
          by_cases hsp1 : ∃ W V : ℕ, (∀ x ∈ b, x ≤ W) ∧ W ∈ b ∧ (∀ y ∈ c, y ≤ V) ∧ V ∈ c ∧
              (∀ x ∈ b, x = 1 ∨ W ≤ x + 1) ∧ (∀ y ∈ c, y = 1 ∨ V ≤ y + 1)
          · rcases hsp1 with ⟨W, V, hWb, hWm, hVc, hVm, hspB, hspC⟩
            exact hH3 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hc1b hc1c
              ⟨W, V, hWb, hWm, hVc, hVm, hge7 W V hWb hWm hVc hVm, hspB, hspC⟩
          · rcases hcase with hs1 | hb | hc | ⟨W, V, hWb, hWm, hVc, hVm, h6 | ⟨hspB, hspC⟩⟩
            · exact hH4 d hd12 a b c hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hle3 hbc1
                (Or.inr (Or.inr ⟨hs1, hsp1⟩))
            · exact False.elim (hc1b hb)
            · exact False.elim (hc1c hc)
            · exact False.elim (by have := hge7 W V hWb hWm hVc hVm; omega)
            · exact False.elim (hsp1 ⟨W, V, hWb, hWm, hVc, hVm, hspB, hspC⟩)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
