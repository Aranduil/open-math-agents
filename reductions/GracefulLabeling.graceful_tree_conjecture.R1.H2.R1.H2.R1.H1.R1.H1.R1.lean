import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1_H1_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step GracefulLabeling.graceful_tree_conjecture.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph
open OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], Nonempty V → T.IsTree →
  let q := T.edgeFinset.card + 1
  let near (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ q) ∧
    (∃ u, f u=0) ∧ (∃ t, f t=q) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b)=d
  let gap (f : V → ℕ) (h : ℕ) := h<q ∧ ∀ x, f x≠h
  let cross (f : V → ℕ) (h : ℕ) (a b : V) := (f a<h ∧ h<f b) ∨ (f b<h ∧ h<f a)
  let cutOK (f : V → ℕ) (h : ℕ) := ∀ a b, T.Adj a b → cross f h a b →
    ∃ u v, T.Adj u v ∧ cross f h u v ∧ Nat.dist (f u) (f v)=q+1-Nat.dist (f a) (f b)
  (∃ f h, near f ∧ gap f h ∧ (q+h)%2=0) →
  (∀ f, near f → ∀ t, f t=q → ∀ h<q,
    ∃ x, Relation.ReflTransGen (fun a b =>
      (T.Adj a b ∧ 2*f a≠q+h ∧ 2*f b≠q+h) ∨ f a+f b=q+h) t x ∧ f x≤h) →
  (∀ f h, near f → gap f h → ¬ cutOK f h) →
  ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
    T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
    a = b ∨ a = c ∨ b = c) →
  (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
  (∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
  ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ q-1) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b)=d

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], ¬ Nonempty V → T.IsTree →
  let q := T.edgeFinset.card + 1
  let near (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ q) ∧
    (∃ u, f u=0) ∧ (∃ t, f t=q) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b)=d
  let gap (f : V → ℕ) (h : ℕ) := h<q ∧ ∀ x, f x≠h
  let cross (f : V → ℕ) (h : ℕ) (a b : V) := (f a<h ∧ h<f b) ∨ (f b<h ∧ h<f a)
  let cutOK (f : V → ℕ) (h : ℕ) := ∀ a b, T.Adj a b → cross f h a b →
    ∃ u v, T.Adj u v ∧ cross f h u v ∧ Nat.dist (f u) (f v)=q+1-Nat.dist (f a) (f b)
  (∃ f h, near f ∧ gap f h ∧ (q+h)%2=0) →
  (∀ f, near f → ∀ t, f t=q → ∀ h<q,
    ∃ x, Relation.ReflTransGen (fun a b =>
      (T.Adj a b ∧ 2*f a≠q+h ∧ 2*f b≠q+h) ∨ f a+f b=q+h) t x ∧ f x≤h) →
  (∀ f h, near f → gap f h → ¬ cutOK f h) →
  ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
    T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
    a = b ∨ a = c ∨ b = c) →
  (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
  (∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
  ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ q-1) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b)=d

theorem main : H1 → H2 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 T _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 T _inst4 hc
  · exact @h2 V _inst1 _inst2 T _inst4 hc

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1
