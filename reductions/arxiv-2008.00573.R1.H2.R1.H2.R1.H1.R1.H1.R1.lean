import OMAReductions.R_arxiv_2008_00573_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at e = 150.
-/

namespace OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_arxiv_2008_00573 OMA.R_arxiv_2008_00573_R1_H2_R1

def H1 : Prop :=
  ∀ e n m : ℕ, e ≤ 150 → 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∀ (M : FlagMap e) (s : Flag e → Bool), HasDegrees M d t → (∀ i a, s (M.move i a) ≠ s a) →
          (∃ x, SameOrbit M.move {0, 1} x (M.move 2 x)) →
          (∀ x, SameOrbit M.move {0, 1} x (M.move 2 x) →
            ¬ Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
              ¬ (i = 0 ∧ (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨
                a = M.move 0 (M.move 2 x)))) x (M.move 0 x)) →
          (∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b →
            SameOrbit M.move {0, 1} a b →
            ¬ Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 1 ∧ (c = a ∨ c = M.move 1 a ∨ c = b ∨ c = M.move 1 b))) a b) →
          (∀ x y, x ≠ y → s x = s y → SameOrbit M.move {0, 1} x y →
            ¬ SameOrbit M.move {0, 1} x (M.move 2 x) →
            ¬ SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y)) →
          ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M'

def H2 : Prop :=
  ∀ e n m : ℕ, 150 < e → e ≤ 300 → 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∀ (M : FlagMap e) (s : Flag e → Bool), HasDegrees M d t → (∀ i a, s (M.move i a) ≠ s a) →
          (∃ x, SameOrbit M.move {0, 1} x (M.move 2 x)) →
          (∀ x, SameOrbit M.move {0, 1} x (M.move 2 x) →
            ¬ Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
              ¬ (i = 0 ∧ (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨
                a = M.move 0 (M.move 2 x)))) x (M.move 0 x)) →
          (∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b →
            SameOrbit M.move {0, 1} a b →
            ¬ Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 1 ∧ (c = a ∨ c = M.move 1 a ∨ c = b ∨ c = M.move 1 b))) a b) →
          (∀ x y, x ≠ y → s x = s y → SameOrbit M.move {0, 1} x y →
            ¬ SameOrbit M.move {0, 1} x (M.move 2 x) →
            ¬ SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y)) →
          ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M'

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 e n m hhi
  by_cases h : e ≤ 150
  · exact h1 e n m h
  · exact h2 e n m (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1_H1_R1_H1_R1
