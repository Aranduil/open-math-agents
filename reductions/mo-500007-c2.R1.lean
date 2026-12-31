import OMAStatements.S_mo_500007_c2

namespace OMA.R_mo_500007_c2_R1

open OMA.S_mo_500007_c2

def H1 : Prop :=
  ∀ a p : ℕ, p.Prime → ¬ p ∣ a → a ^ (p - 1) ≡ 1 [MOD p]

def H2 : Prop :=
  ∀ k b : ℕ, 1 ≤ k → Nat.Coprime b k →
    {p : ℕ | p.Prime ∧ p % k = b % k}.Infinite

def H3 : Prop :=
  ABC → ∀ a k b : ℕ, 2 ≤ a → 1 ≤ k → Nat.Coprime b k →
    {p : ℕ | p.Prime ∧ p % k = b % k}.Infinite →
    {p : ℕ | p.Prime ∧ p % k = b % k ∧ ¬ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}.Infinite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_500007_c2.main := by
  intro _h1 h2 h3 habc a k b ha hk hcop
  exact h3 habc a k b ha hk hcop (h2 k b hk hcop)

end OMA.R_mo_500007_c2_R1
