import OMAReductions.R_wp_zeeman_conjecture_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wp_zeeman_conjecture_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wp_zeeman_conjecture

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (K : Complex n), 15 ≤ n →
    (∀ s ∈ K.faces, s.card ≤ 3) → (∃ s ∈ K.faces, s.card = 3) →
    ContractibleSpace ↥(realization K) →
    (¬ ∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}) →
    ∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism K)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism K) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (K : Complex n), 15 ≤ n →
    (∀ s ∈ K.faces, s.card ≤ 3) → (∃ s ∈ K.faces, s.card = 3) →
    ContractibleSpace ↥(realization K) →
    (¬ ∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}) →
    ∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism K)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism K) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}

theorem main : H1 → H2 → OMA.R_wp_zeeman_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_zeeman_conjecture_R1_H2_R1_H2_R1_H1_R1
