import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1

-- Higher-genus h = 1 Zieve conjecture (r2(a) = 3, 2 notin a, 3 in a, p >= 7, W+V >= 7, generic) -- 3-Way Unit-Count Reduction
-- Credit: @pokemonlover1234
--
-- Losslessly splits H1.R1.H3.R1.H4 into three disjoint (b, c)-symmetric subcases by the
-- multiplicities of 1 in b and c (1 in b or 1 in c is forced by the two-sides-have-1 hypothesis),
-- so each child proof stays compact (~800 KiB) and comfortably under the 16 GiB CI RAM cap:
-- - H1: 1 in b and 1 in c, with at least one side having count 1 >= 2 (Sub 1 + Sub 2)
-- - H2: 1 in a and ((1 notin b and 2 <= c.count 1) or (1 notin c and 2 <= b.count 1)) (Sub 3)
-- - H3: 2 <= a.count 1 and ((1 notin b and c.count 1 = 1) or (1 notin c and b.count 1 = 1)) (Sub 4)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1

open OMA.S_aist_zieve_conjecture_three_branch_points Equiv Multiset

def H1 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
 ¬(∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
  f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
  (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A, B, C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
  ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
   if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 1 ∈ b → 1 ∈ c →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
  f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
  (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A, B, C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
  ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
   if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 1 ∈ a → ((1 ∉ b ∧ 2 ≤ c.count 1) ∨ (1 ∉ c ∧ 2 ≤ b.count 1)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a, b, c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
  f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
  (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A, B, C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
  ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
   if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 ¬((∃ W, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c, y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V ∨ y = V - 1))) →
 2 ≤ a.count 1 → ((1 ∉ b ∧ c.count 1 = 1) ∨ (1 ∉ c ∧ b.count 1 = 1)) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 d hd a b c
  dsimp only
  intro hall hr2 hcards hboth1 hmulti1 ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp
  by_cases hb1 : 1 ∈ b
  · by_cases hc1 : 1 ∈ c
    · exact h1 d hd a b c hall hr2 hcards hmulti1 ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp hb1 hc1
    · have ha1 : 1 ∈ a := by
        rcases hboth1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · exact h
        · exact absurd h hc1
      have hb1_pos : 1 ≤ b.count 1 := Multiset.count_pos.mpr hb1
      have hc0 : c.count 1 = 0 := Multiset.count_eq_zero.mpr hc1
      by_cases hb2 : 2 ≤ b.count 1
      · exact h2 d hd a b c hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha1 (Or.inr ⟨hc1, hb2⟩)
      · have hb1_eq : b.count 1 = 1 := by omega
        have ha2 : 2 ≤ a.count 1 := by rcases hmulti1 with h | h | h <;> omega
        exact h3 d hd a b c hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 (Or.inr ⟨hc1, hb1_eq⟩)
  · have hc1 : 1 ∈ c := by
      rcases hboth1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h hb1
      · exact h
      · exact absurd h hb1
    have ha1 : 1 ∈ a := by
      rcases hboth1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact h
      · exact absurd h hb1
    have hc1_pos : 1 ≤ c.count 1 := Multiset.count_pos.mpr hc1
    have hb0 : b.count 1 = 0 := Multiset.count_eq_zero.mpr hb1
    by_cases hc2 : 2 ≤ c.count 1
    · exact h2 d hd a b c hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha1 (Or.inl ⟨hb1, hc2⟩)
    · have hc1_eq : c.count 1 = 1 := by omega
      have ha2 : 2 ≤ a.count 1 := by rcases hmulti1 with h | h | h <;> omega
      exact h3 d hd a b c hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 (Or.inl ⟨hb1, hc1_eq⟩)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
