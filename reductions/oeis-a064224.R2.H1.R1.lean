import OMAReductions.R_oeis_a064224_R2

-- Reduction oeis-a064224.R2.H1.R1 of step oeis-a064224.R2.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a064224_R2_H1_R1

/-- Square midpoint in each of the three shortest odd lengths. -/
def H1 : Prop := ∀ k x y s : ℕ, k=5 ∨ k=7 ∨ k=9 → 1 < y → y+k/2=s^2 →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

/-- At a nonsquare midpoint z, exclude squares in the three explicit near-square identities. -/
def H2 : Prop := ∀ z : ℕ, (∀ s : ℕ, z≠s^2) → ∀ u : ℤ,
    (4 ≤ z → u^2 ≠ (z:ℤ)*(2*(z:ℤ)^2-5)^2-9*z+1) ∧
    (5 ≤ z → u^2 ≠ (z:ℤ)*(2*(z:ℤ)^3-14*z)^2-144*z+1) ∧
    (6 ≤ z → u^2 ≠ (z:ℤ)*(2*(z:ℤ)^4-30*(z:ℤ)^2+48)^2-400*(z:ℤ)^3+1)

/-- The remaining odd lengths start at eleven. -/
def H3 : Prop := ∀ k : ℕ, 11 ≤ k → Odd k → ∀ x y : ℕ, 1 < x → 1 < y →
    ¬ ((k+2).Prime ∧ (k+2)%3=2 ∧ y ≡ 2 [MOD k+2]) →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064224_R2.H1 := by
  intro square nonsquare long k hk odd x y hx hy hw
  by_cases hlong : 11 ≤ k
  · exact long k hlong odd x y hx hy hw
  have ks : k=5 ∨ k=7 ∨ k=9 := by obtain ⟨j,hj⟩ := odd; omega
  by_cases hs : ∃ s : ℕ, y+k/2=s^2
  · obtain ⟨s,hm⟩ := hs
    exact square k x y s ks hy hm
  intro he
  have hu := nonsquare (y+k/2) (by simpa using hs) (2*(x:ℤ)+1)
  have hdisc : (2*(x:ℤ)+1)^2=4*(∏ i ∈ Finset.range k, ((y:ℤ)+i))+1 := by
    have hnat : (2*x+1)^2=4*(∏ i ∈ Finset.range k, (y+i))+1 := by linear_combination 4*he
    exact_mod_cast hnat
  rcases ks with rfl|rfl|rfl
  · apply hu.1 (by omega)
    rw [hdisc]; norm_num [Finset.prod_range_succ]; ring
  · apply hu.2.1 (by omega)
    rw [hdisc]; norm_num [Finset.prod_range_succ]; ring
  · apply hu.2.2 (by omega)
    rw [hdisc]; norm_num [Finset.prod_range_succ]; ring

end OMA.R_oeis_a064224_R2_H1_R1
