import OMAStatements.S_mse_4549942

namespace OMA.R_mse_4549942_R1

open OMA.S_mse_4549942

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 1 < kummer n ∧
    ∀ q : ℕ, q.Prime → q ∣ kummer n → Nat.nth Nat.Prime (n - 1) < q

def H2 : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ 1 < kummer n ∧ ¬ (kummer n).Prime

def H3 : Prop :=
  (∀ n : ℕ, 2 ≤ n → 1 < kummer n ∧
      ∀ q : ℕ, q.Prime → q ∣ kummer n → Nat.nth Nat.Prime (n - 1) < q) →
    ∀ n : ℕ, 2 ≤ n → 1 < kummer n → ¬ (kummer n).Prime →
      ∃ m : ℕ, n < m ∧ 1 < kummer m ∧ ¬ (kummer m).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_4549942.main := by
  intro h1 h2 h3
  have step := h3 h1
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hrec : ∀ t : ℕ, ∃ n : ℕ, t ≤ n ∧ 2 ≤ n ∧ 1 < kummer n ∧ ¬ (kummer n).Prime := by
    intro t
    induction t with
    | zero =>
      obtain ⟨n, hn2, hgt, hnp⟩ := h2
      exact ⟨n, Nat.zero_le n, hn2, hgt, hnp⟩
    | succ t ih =>
      obtain ⟨n, htn, hn2, hgt, hnp⟩ := ih
      obtain ⟨m, hnm, hmgt, hmnp⟩ := step n hn2 hgt hnp
      exact ⟨m, by omega, by omega, hmgt, hmnp⟩
  obtain ⟨n, hnN, hn2, hgt, hnp⟩ := hrec (N + 1)
  exact ⟨n, ⟨by omega, hgt, hnp⟩, by omega⟩

end OMA.R_mse_4549942_R1
