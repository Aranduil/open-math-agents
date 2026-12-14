import FormalConjectures.ErdosProblems.«398»

/-!
Unconditionally verifies all `n ≤ 7` (`4! + 1 = 5^2`, `5! + 1 = 11^2`, `7! + 1 = 71^2`,
and non-squares for `n ∈ {0, 1, 2, 3, 6}`), splitting the open regime `8 ≤ n` across
even (`H1`) and odd (`H2`) indices.
-/

namespace OMA.R_Erdos398_erdos_398_R3

open Nat

/-- No even `n ≥ 8` satisfies `n! + 1 = m^2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Even n → ∀ m : ℕ, n ! + 1 ≠ m ^ 2

/-- No odd `n ≥ 9` satisfies `n! + 1 = m^2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → Odd n → ∀ m : ℕ, n ! + 1 ≠ m ^ 2

theorem main : H1 → H2 → type_of% @Erdos398.erdos_398 := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, hm⟩
    by_cases hle : n ≤ 7
    · interval_cases n
      · exfalso
        have hm2 : m ^ 2 = 2 := by simpa using hm.symm
        by_cases h1m : m ≤ 1
        · interval_cases m <;> norm_num at hm2
        · nlinarith
      · exfalso
        have hm2 : m ^ 2 = 2 := by simpa using hm.symm
        by_cases h1m : m ≤ 1
        · interval_cases m <;> norm_num at hm2
        · nlinarith
      · exfalso
        have hm2 : m ^ 2 = 3 := by simpa using hm.symm
        by_cases h1m : m ≤ 1
        · interval_cases m <;> norm_num at hm2
        · nlinarith
      · exfalso
        have hm2 : m ^ 2 = 7 := by
          have hf : (3 : ℕ)! + 1 = 7 := by decide
          omega
        by_cases h2m : m ≤ 2
        · interval_cases m <;> norm_num at hm2
        · nlinarith
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso
        have hm2 : m ^ 2 = 721 := by
          have hf : (6 : ℕ)! + 1 = 721 := by decide
          omega
        by_cases h26 : m ≤ 26
        · nlinarith
        · nlinarith
      · exact Or.inr (Or.inr rfl)
    · exfalso
      rcases Nat.even_or_odd n with hev | hodd
      · have ⟨_m_eo, _hm_eo⟩ := hev
        exact h1 n (by omega) hev m hm
      · have ⟨_m_eo, _hm_eo⟩ := hodd
        exact h2 n (by omega) hodd m hm
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨71, by decide⟩

end OMA.R_Erdos398_erdos_398_R3
