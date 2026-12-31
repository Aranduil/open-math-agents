import OMAReductions.R_mo_509392_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at K = 450.
-/

namespace OMA.R_mo_509392_R1_H1_R1_H2_R1_H1_R1

open OMA.S_mo_509392
open scoped Classical

def H1 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 450 → ∃ C : ℕ, 0<C ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
  ∀ m : Cell → Cell, packing n m →
    (∀ p q, onBoard n p → onBoard n q → m p=p → m q=q → ¬ adjacent p q) →
    (((Finset.range n ×ˢ Finset.range n).filter fun p => m p=p).card≤K) →
    ∃ b : ℕ, ∃ l : List Cell, (∀ p∈l, onBoard n p ∧ m p≠p ∧ (p.1+p.2)%2=b) ∧
      l.Nodup ∧ l.IsChain (fun p q => adjacent (m p) q) ∧ n^2≤C*l.length

def H2 : Prop :=
  ∀ K : ℕ, 450 < K → K ≤ 600 → ∃ C : ℕ, 0<C ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
  ∀ m : Cell → Cell, packing n m →
    (∀ p q, onBoard n p → onBoard n q → m p=p → m q=q → ¬ adjacent p q) →
    (((Finset.range n ×ˢ Finset.range n).filter fun p => m p=p).card≤K) →
    ∃ b : ℕ, ∃ l : List Cell, (∀ p∈l, onBoard n p ∧ m p≠p ∧ (p.1+p.2)%2=b) ∧
      l.Nodup ∧ l.IsChain (fun p q => adjacent (m p) q) ∧ n^2≤C*l.length

theorem main : H1 → H2 → OMA.R_mo_509392_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 K hlo hhi
  by_cases h : K ≤ 450
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_509392_R1_H1_R1_H2_R1_H1_R1
