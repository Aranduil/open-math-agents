import OMAStatements.S_mo_157366_c2

namespace OMA.R_mo_157366_c2_R1

open OMA.S_mo_157366_c2

def H1 : Prop :=
  ∀ M : ℕ, (primorial' M).divisors.card = 2 ^ M

def H2 : Prop :=
  ∀ M : ℕ, ∀ q ∈ pairs M, q.1 ≠ q.2 ∧ 0 < q.1 ∧ 0 < q.2

def H3 : Prop :=
  ∃ C c : ℝ, ∀ M : ℕ, 1 ≤ M →
    (primorial' M).divisors.card = 2 ^ M →
    (∀ q ∈ pairs M, q.1 ≠ q.2 ∧ 0 < q.1 ∧ 0 < q.2) →
    ∃ T : Finset (ℕ × ℕ), (T.card : ℝ) ≤ c * (2 : ℝ) ^ M ∧
      ∑ q ∈ pairs M \ T, 1 / |Real.log (q.1 : ℝ) - Real.log (q.2 : ℝ)| ≤
        C * ((2 : ℝ) ^ M) ^ C

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_157366_c2.main := by
  intro h1 h2 h3
  obtain ⟨C, c, hmain⟩ := h3
  exact ⟨C, c, fun M hM => hmain M hM (h1 M) (h2 M)⟩

end OMA.R_mo_157366_c2_R1
