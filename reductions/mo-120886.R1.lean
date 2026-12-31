import OMAStatements.S_mo_120886

namespace OMA.R_mo_120886_R1

open OMA.S_mo_120886

def H1 : Prop :=
  ∀ n r a : ℕ, n.Prime → PolynomialCongruence n r a

def H2 : Prop :=
  ∀ n r : ℕ, 2 ≤ n → HasRequiredOrder n r → 2 ≤ r

def H3 : Prop :=
  ∃ n r a : ℕ,
    1 < n ∧ ¬ n.Prime ∧ 2 ≤ r ∧
    HasRequiredOrder n r ∧ (∀ s < r, ¬ HasRequiredOrder n s) ∧
    1 ≤ a ∧ n.Coprime a ∧
    (a : ℝ) ≤ Real.sqrt (Nat.totient r : ℝ) * Real.logb 2 (n : ℝ) ∧
    PolynomialCongruence n r a

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_120886.main := by
  intro _h1 _h2 h3
  obtain ⟨n, r, a, hn1, hnp, _hr2, hord, hmin, ha1, hcop, hbd, hcong⟩ := h3
  exact ⟨n, r, a, hn1, hnp, hord, hmin, ha1, hcop, hbd, hcong⟩

end OMA.R_mo_120886_R1
