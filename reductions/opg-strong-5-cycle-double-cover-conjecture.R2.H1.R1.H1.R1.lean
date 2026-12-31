import OMAReductions.R_opg_strong_5_cycle_double_cover_conjecture_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_opg_strong_5_cycle_double_cover_conjecture_R2_H1_R1_H1_R1

open OMA.S_opg_strong_5_cycle_double_cover_conjecture

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 150 → 6 ≤ n → n ≤ 36 → Even n → 3 * n = 2 * m →
    ∀ (ends : Fin m → Sym2 (Fin n)),
      (∀ e, ¬ (ends e).IsDiag) →
      (∀ v, (Finset.univ.filter (fun e => v ∈ ends e)).card = 3) →
      Bridgeless ends →
      (∀ u v : Fin n, Relation.ReflTransGen (fun a b => ∃ e : Fin m, ends e = s(a, b)) u v) →
      ¬ (∃ c : Fin m → Fin 3, ∀ (e₁ e₂ : Fin m) (v : Fin n),
          e₁ ≠ e₂ → v ∈ ends e₁ → v ∈ ends e₂ → c e₁ ≠ c e₂) →
      ∀ C : Finset (Fin m), IsCircuit ends C →
        ∃ D : Fin 5 → Finset (Fin m), (∀ i, IsEven ends (D i)) ∧
          (∀ e, (Finset.univ.filter (fun i => e ∈ D i)).card = 2) ∧ ∃ i, C ⊆ D i

def H2 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → 6 ≤ n → n ≤ 36 → Even n → 3 * n = 2 * m →
    ∀ (ends : Fin m → Sym2 (Fin n)),
      (∀ e, ¬ (ends e).IsDiag) →
      (∀ v, (Finset.univ.filter (fun e => v ∈ ends e)).card = 3) →
      Bridgeless ends →
      (∀ u v : Fin n, Relation.ReflTransGen (fun a b => ∃ e : Fin m, ends e = s(a, b)) u v) →
      ¬ (∃ c : Fin m → Fin 3, ∀ (e₁ e₂ : Fin m) (v : Fin n),
          e₁ ≠ e₂ → v ∈ ends e₁ → v ∈ ends e₂ → c e₁ ≠ c e₂) →
      ∀ C : Finset (Fin m), IsCircuit ends C →
        ∃ D : Fin 5 → Finset (Fin m), (∀ i, IsEven ends (D i)) ∧
          (∀ e, (Finset.univ.filter (fun i => e ∈ D i)).card = 2) ∧ ∃ i, C ⊆ D i

theorem main : H1 → H2 → OMA.R_opg_strong_5_cycle_double_cover_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 150
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_strong_5_cycle_double_cover_conjecture_R2_H1_R1_H1_R1
