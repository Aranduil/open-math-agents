import OMAStatements.S_mo_106394

namespace OMA.R_mo_106394_R1

open OMA.S_mo_106394

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 2 →
    {P : ℕ | (∃ k, P = primorial k) ∧ m + P = sInf {q : ℕ | q.Prime ∧ P + 1 < q}}.encard ≤ 1

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ,
    m + primorial k = sInf {q : ℕ | q.Prime ∧ primorial k + 1 < q} → k < m.minFac

def H3 : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ m : ℕ, 3 ≤ m →
    (∀ k : ℕ, m + primorial k = sInf {q : ℕ | q.Prime ∧ primorial k + 1 < q} → k < m.minFac) →
    {P : ℕ | (∃ k, P = primorial k) ∧ m + P = sInf {q : ℕ | q.Prime ∧ P + 1 < q}}.encard ≤ B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_106394.main := by
  intro h1 h2 h3
  obtain ⟨B, hB1, hB⟩ := h3
  refine ⟨B, fun m => ?_⟩
  by_cases hm : m ≤ 2
  · exact le_trans (h1 m hm) (by exact_mod_cast hB1)
  · exact hB m (by omega) (h2 m (by omega))

end OMA.R_mo_106394_R1
