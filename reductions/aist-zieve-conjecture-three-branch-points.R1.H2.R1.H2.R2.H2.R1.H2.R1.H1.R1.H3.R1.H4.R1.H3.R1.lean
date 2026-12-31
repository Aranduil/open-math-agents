import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1

-- Higher-genus h = 1 Zieve conjecture (Sub 4: sA >= 2, sB = 0, sC = 1 symm) -- 4-Way Reduction
-- Credit: @pokemonlover1234
--
-- Losslessly breaks (b, c) symmetry via (x^-1, z^-1, y^-1) to fix 1 notin b and c.count 1 = 1,
-- then splits H4.R1.H3 into four disjoint subcases by (b.card, c.card) and the second-largest
-- parts (W2, V2) so every child proof stays comfortably under the 16 GiB CI RAM cap:
-- - H1: b.card = 3 or c.card = 4 (r2(b) = 3 or r2(c) = 3; Sub 4 Part 1)
-- - H2: 4 <= b.card, 5 <= c.card, and W2 = 3 (Sub 4 W2 = 3)
-- - H3: 4 <= b.card, 5 <= c.card, 4 <= W2, and V2 = 3 (Sub 4 W2 >= 4, V2 = 3)
-- - H4: 4 <= b.card, 5 <= c.card, 4 <= W2, and 4 <= V2 (Sub 4 W2 >= 4, V2 >= 4)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1

open OMA.S_aist_zieve_conjecture_three_branch_points Equiv Multiset

def H1 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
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
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → (b.card = 3 ∨ c.card = 4) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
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
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card → (∃ W ∈ b, ∀ x ∈ b.erase W, x ≤ 3) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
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
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card → (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∃ V ∈ c, ∀ y ∈ c.erase V, y ≤ 3) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ¬(∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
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
 2 ≤ a.count 1 → 1 ∉ b → c.count 1 = 1 → 4 ≤ b.card → 5 ≤ c.card → (∀ W ∈ b, ∃ x ∈ b.erase W, 3 < x) → (∀ V ∈ c, ∃ y ∈ c.erase V, 3 < y) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 d hd a b c
  dsimp only
  intro hall hr2 hcards ho2 hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha2 hside
  have dispatch_one :
      ∀ (b' c' : Multiset ℕ),
      (∀ m ∈ ({a, b', c'} : Multiset (Multiset ℕ)), Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
      a.card + b'.card + c'.card = d →
      ¬(∃ X Y Z : Multiset ℕ, {X, Y, Z} = ({a, b', c'} : Multiset (Multiset ℕ)) ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
        let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
        f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
        (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)) →
      ¬(∃ A B C B1 : Multiset ℕ, {A, B, C} = ({a, b', c'} : Multiset (Multiset ℕ)) ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
        ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
        f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
        ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
        let sub (X : Multiset ℕ) f x y e r := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + replicate r 1 ≤ X;
        let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
         if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
         else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
        sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
      ¬((∀ x ∈ b', x ≤ 3) ∧ (∀ y ∈ c', y ≤ 3)) →
      ¬((∃ W, ∀ x ∈ b', x = 1 ∨ x = W) ∨ (∃ V, ∀ y ∈ c', y = 1 ∨ y = V) ∨ (∃ W V, (∀ x ∈ b', x = 1 ∨ x = W ∨ x = W - 1) ∧ (∀ y ∈ c', y = 1 ∨ y = V ∨ y = V - 1))) →
      1 ∉ b' → c'.count 1 = 1 →
      ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b' ∧ fullCycleType z = c' ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro b' c' hall' hcards' ho2' hbt' hnot3' hnotsp' hb1' hc1'
    have hbm : b' ∈ ({a, b', c'} : Multiset (Multiset ℕ)) := by simp
    have hcm : c' ∈ ({a, b', c'} : Multiset (Multiset ℕ)) := by simp
    have hr2b := (hall' b' hbm).2.1
    have hb_ge3 : 3 ≤ b'.card := le_trans hr2b (Multiset.card_le_card (Multiset.filter_le _ _))
    have hr2c := (hall' c' hcm).2.1
    have hc_ge4 : 4 ≤ c'.card := by
      have hle : (1 ::ₘ c'.filter (2 ≤ ·)) ≤ c' := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x = 1
        · subst hx
          simp [hc1']
        · have hne : (1 ::ₘ c'.filter (2 ≤ ·)).count x = (c'.filter (2 ≤ ·)).count x := by
            simp [hx]
          rw [hne]
          exact Multiset.count_le_of_le x (Multiset.filter_le _ _)
      have hcard := Multiset.card_le_card hle
      rw [Multiset.card_cons] at hcard
      omega
    by_cases h34 : b'.card = 3 ∨ c'.card = 4
    · exact h1 d hd a b' c' hall' hr2 hcards' ho2' hbt' h2not h3in hc3 hnot3' hnot6 hnotsp' ha2 hb1' hc1' h34
    · have hb4 : 4 ≤ b'.card := by omega
      have hc5 : 5 ≤ c'.card := by omega
      by_cases hW : ∃ W ∈ b', ∀ x ∈ b'.erase W, x ≤ 3
      · exact h2 d hd a b' c' hall' hr2 hcards' ho2' hbt' h2not h3in hc3 hnot3' hnot6 hnotsp' ha2 hb1' hc1' hb4 hc5 hW
      · push Not at hW
        by_cases hV : ∃ V ∈ c', ∀ y ∈ c'.erase V, y ≤ 3
        · exact h3 d hd a b' c' hall' hr2 hcards' ho2' hbt' h2not h3in hc3 hnot3' hnot6 hnotsp' ha2 hb1' hc1' hb4 hc5 hW hV
        · push Not at hV
          exact h4 d hd a b' c' hall' hr2 hcards' ho2' hbt' h2not h3in hc3 hnot3' hnot6 hnotsp' ha2 hb1' hc1' hb4 hc5 hW hV
  rcases hside with ⟨hb1, hc1⟩ | ⟨hc1, hb1⟩
  · exact dispatch_one b c hall hcards ho2 hbt hnot3 hnotsp hb1 hc1
  · have hT : ({a, c, b} : Multiset (Multiset ℕ)) = {a, b, c} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
      rw [Multiset.cons_swap c b]
    have hsol := dispatch_one c b
      (by rwa [hT]) (by omega)
      (by intro ⟨X, Y, Z, heq, rest⟩; exact ho2 ⟨X, Y, Z, heq.trans hT, rest⟩)
      (by intro ⟨A, B, C, B1, heq, rest⟩; exact hbt ⟨A, B, C, B1, heq.trans hT, rest⟩)
      (fun ⟨hc, hb⟩ => hnot3 ⟨hb, hc⟩)
      (fun h => hnotsp (by
        rcases h with hV | hW | ⟨V, W, hVc, hWb⟩
        · exact Or.inr (Or.inl hV)
        · exact Or.inl hW
        · exact Or.inr (Or.inr ⟨W, V, hWb, hVc⟩)))
      hc1 hb1
    rcases hsol with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x⁻¹, z⁻¹, y⁻¹, ?_, ?_, ?_, ?_, ?_⟩
    · unfold fullCycleType; rw [Perm.cycleType_inv]; exact hfx
    · unfold fullCycleType; rw [Perm.cycleType_inv]; exact hfz
    · unfold fullCycleType; rw [Perm.cycleType_inv]; exact hfy
    · have h1 : (y * z)⁻¹ = x := by
        rw [inv_eq_iff_eq_inv]
        exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact hxyz)
      rw [mul_assoc, ← mul_inv_rev, h1, inv_mul_cancel]
    · intro i j
      rcases htr i j with ⟨g, hg, hgj⟩
      have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
          Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
        rw [Subgroup.closure_le]
        intro u hu
        rw [← inv_inv u]
        apply Subgroup.inv_mem
        apply Subgroup.subset_closure
        rcases hu with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      exact ⟨g, hsub hg, hgj⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
