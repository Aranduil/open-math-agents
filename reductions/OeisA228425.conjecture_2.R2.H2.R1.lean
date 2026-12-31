import OMAReductions.R_OeisA228425_conjecture_2_R2

-- Credit: @para1lel
namespace OMA.R_OeisA228425_conjecture_2_R2_H2_R1

/-- The prefix extending to the final input of the published OEIS table. -/
def H1 : Prop := ∀ n : ℕ, 64 < n → n ≤ 10000 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧
    Nat.Prime (Nat.polygonalNumber 3 x + Nat.polygonalNumber 4 y)

/-- Exact test for a prescribed value p. A positive or negative square root
can be used below the inner cutoff. Beyond it only the positive root fits. -/
def H2 : Prop := ∀ n p : ℕ, 3 ≤ n →
    ((∃ x y : ℕ, 0<x ∧ 0<y ∧ x+y=n ∧ Nat.polygonalNumber 3 x + Nat.polygonalNumber 4 y=p) ↔
    ∃ s : ℕ, s^2+2*(2*n+1)^2=24*p+3 ∧ s+7 ≤ 4*n ∧
      (s+5 ≤ 2*n ∨ (s+2*n+1)%6=0))

/-- A prime in the single square-discriminant family for each remaining n. -/
def H3 : Prop := ∀ n : ℕ, 10000 < n → ∃ p s : ℕ, Nat.Prime p ∧
    s^2+2*(2*n+1)^2=24*p+3 ∧ s+7 ≤ 4*n ∧
      (s+5 ≤ 2*n ∨ (s+2*n+1)%6=0)

theorem main : H1 → H2 → H3 → OMA.R_OeisA228425_conjecture_2_R2.H2 := by
  intro low fiber tail n hn
  by_cases h : n ≤ 10000
  · exact low n hn h
  obtain ⟨p,s,hp,he,hb,hc⟩ := tail n (by omega)
  obtain ⟨x,y,hx,hy,hxy,hval⟩ := (fiber n p (by omega)).mpr ⟨s,he,hb,hc⟩
  exact ⟨x,y,hx,hy,hxy,hval ▸ hp⟩
end OMA.R_OeisA228425_conjecture_2_R2_H2_R1
