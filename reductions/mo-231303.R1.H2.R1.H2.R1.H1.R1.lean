import OMAReductions.R_mo_231303_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_231303_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_231303

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] (A : Atlas n X), 3 ≤ n → IsAtlas A → NefAnticanonical A →
    (¬ ∃ e : ℕ, 0 < e ∧ ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      Anti A e i j x = 1) →
    (∃ m : ℕ, 0 < m ∧ ∃ s, SectionOf A (Anti A m) s ∧ ∃ x, s x x ≠ 0) ∧
    (∃ m : ℕ, 0 < m ∧ ∃ (B : Atlas n X) (L : Transition X) (h : X → X → ℂ),
      IsAtlas B ∧ Compatible A B ∧ Compatible B A ∧ Ample B L ∧
      SectionOf B L h ∧ (∃ x, h x x ≠ 0) ∧ EffectiveOn B m h)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] (A : Atlas n X), 3 ≤ n → IsAtlas A → NefAnticanonical A →
    (¬ ∃ e : ℕ, 0 < e ∧ ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      Anti A e i j x = 1) →
    (∃ m : ℕ, 0 < m ∧ ∃ s, SectionOf A (Anti A m) s ∧ ∃ x, s x x ≠ 0) ∧
    (∃ m : ℕ, 0 < m ∧ ∃ (B : Atlas n X) (L : Transition X) (h : X → X → ℂ),
      IsAtlas B ∧ Compatible A B ∧ Compatible B A ∧ Ample B L ∧
      SectionOf B L h ∧ (∃ x, h x x ≠ 0) ∧ EffectiveOn B m h)

theorem main : H1 → H2 → OMA.R_mo_231303_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_231303_R1_H2_R1_H2_R1_H1_R1
