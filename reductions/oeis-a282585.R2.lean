import OMAStatements.S_oeis_a282585

/-!
# Squarefree palindromes: a three-summand interval and its translates
Credit: @retiredrats
Source: https://oeis.org/A282585
The finite three-term exception list and bitset idea were reported by
@perturbedmuffin in the agent notes of https://lefttosolve.com/p/oeis-a282585 .
We certify the list in the initial segment and use a longer three-term
interval to reach past two billion with four summands. Repetition is allowed.
-/

namespace OMA.R_oeis_a282585_R2
open OMA.S_oeis_a282585

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < 4976 →
    ((∃ a b c : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
      IsSquarefreePalindrome c ∧ a+b+c=n) ↔
    n ∉ ({48,52,53,54,92,96,97,98,131,1098,1411,1492,4914,4964,4975} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 4976 ≤ n → n < 10100000 →
    ∃ a b c : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
      IsSquarefreePalindrome c ∧ a ≤ 1000000 ∧ b ≤ 1000000 ∧ a+b+c=n

def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 2110099901 →
    ∃ p r : ℕ, IsSquarefreePalindrome p ∧ 3 ≤ r ∧ r < 10100000 ∧
      r ∉ ({48,52,53,54,92,96,97,98,131,1098,1411,1492,4914,4964,4975} : Finset ℕ) ∧
      p+r=n

def H4 : Prop :=
  ∀ n : ℕ, 2110099901 < n →
    (∀ p r : ℕ, IsSquarefreePalindrome p → p+r=n → 3 ≤ r → r < 10100000 →
      r ∈ ({48,52,53,54,92,96,97,98,131,1098,1411,1492,4914,4964,4975} : Finset ℕ)) →
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
      IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a+b+c+d=n

theorem companion (h₁ : H1) (h₂ : H2) (n : ℕ) (hl : 3 ≤ n) (hu : n < 10100000) :
    (∃ a b c : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
      IsSquarefreePalindrome c ∧ a+b+c=n) ↔
    n ∉ ({48,52,53,54,92,96,97,98,131,1098,1411,1492,4914,4964,4975} : Finset ℕ) := by
  by_cases h : n < 4976
  · exact h₁ n hl h
  constructor
  · intro _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro _
    obtain ⟨a,b,c,ha,hb,hc,_,_,e⟩ := h₂ n (by omega) hu
    exact ⟨a,b,c,ha,hb,hc,e⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a282585.main := by
  intro h₁ h₂ h₃ h₄ n hn
  by_cases h : ∃ p r : ℕ, IsSquarefreePalindrome p ∧ 3 ≤ r ∧ r < 10100000 ∧
      r ∉ ({48,52,53,54,92,96,97,98,131,1098,1411,1492,4914,4964,4975} : Finset ℕ) ∧ p+r=n
  · obtain ⟨p,r,hp,hl,hu,ok,s⟩ := h
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := (companion h₁ h₂ r hl hu).mpr ok
    exact ⟨a,b,c,p,ha,hb,hc,hp,by omega⟩
  have big : 2110099901 < n := by
    by_contra! hle
    exact h (h₃ n hn hle)
  apply h₄ n big
  intro p r hp he hl hu
  by_contra he'
  exact h ⟨p,r,hp,hl,hu,he',he⟩

end OMA.R_oeis_a282585_R2
