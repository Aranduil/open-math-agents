import OMAReductions.R_oeis_a260929_R1

-- Credit: @sunidhiashtekar
-- The complement observation comes from EN1AK's desk note on A260929.

namespace OMA.R_oeis_a260929_R1_H3_R1

/-- Positive complements of a wrongly lifted inverse pair multiply to 1+jp.
The first two quotients only involve the unit pair and the divisors of p+1. -/
theorem complement_layers {p T : ℕ} (hp : p.Prime) (hT : T < p)
    (k : Fin p) (hk : 0 < k.val) (hs : k.val + ((k.val : ZMod p)⁻¹).val = p+T) :
    p-T = 2 ∨ (∃ a b : ℕ, a*b = p+1 ∧ a+b = p-T) ∨
      ∃ j : ℕ, 2 ≤ j ∧ 4*(1+j*p) ≤ (p-T)^2 ∧ IsSquare ((p-T)^2-4*(1+j*p)) := by
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := k.val
  let y := x⁻¹.val
  let u := p-k.val
  let v := p-y
  have hklt := k.isLt
  have hylt : y < p := ZMod.val_lt _
  have hkv : x.val = k.val := ZMod.val_natCast_of_lt hklt
  have hxn : x ≠ 0 := by
    intro h
    have hz := (ZMod.val_eq_zero x).mpr h
    omega
  have hu : 0 < u := Nat.sub_pos_of_lt hklt
  have hv : 0 < v := Nat.sub_pos_of_lt hylt
  change k.val + y = p+T at hs
  have hadd : u+v = p-T := by dsimp [u,v]; omega
  have hxprod : (u*v : ℕ) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_mul, Nat.cast_one]
    dsimp [u,v,y]
    rw [Nat.cast_sub hklt.le, Nat.cast_sub hylt.le, ZMod.natCast_self,
      zero_sub, zero_sub, neg_mul_neg, ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ hxn
  have hpositive : 1 ≤ u*v := Nat.mul_pos hu hv
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hpositive).mp hxprod.symm
  have hprod : u*v = 1+j*p := by rw [Nat.mul_comm p j] at hj; omega
  by_cases h0 : j=0
  · have hone : u*v=1 := by simpa [h0] using hprod
    have hu1 : u = 1 := Nat.eq_one_of_dvd_one (hone ▸ Nat.dvd_mul_right u v)
    have hv1 : v = 1 := Nat.eq_one_of_dvd_one (hone ▸ Nat.dvd_mul_left v u)
    exact Or.inl (by omega)
  by_cases h1 : j=1
  · exact Or.inr (Or.inl ⟨u,v,by simpa [h1,Nat.add_comm] using hprod,hadd⟩)
  refine Or.inr (Or.inr ⟨j,by omega,?_,?_⟩)
  · rw [← hprod, ← hadd]
    nlinarith [sq_nonneg ((u : ℤ)-v)]
  · rw [← hprod, ← hadd]
    rcases le_total u v with h | h
    · refine ⟨v-u, ?_⟩
      have eq : (u+v)^2 = 4*(u*v)+(v-u)*(v-u) := by
        zify [h]
        ring
      omega
    · refine ⟨u-v, ?_⟩
      have eq : (u+v)^2 = 4*(u*v)+(u-v)*(u-v) := by
        zify [h]
        ring
      omega

/-- Finite range where a fixed allocation between the two counts need not work. -/
def H1 : Prop := by
  classical
  exact ∀ p : ℕ, p.Prime → 15000 ≤ p → p < 131072 →
    ((Finset.range p).filter fun t =>
      let T := t*(t+1)/2
      let d := p-T
      p ≤ 2*T ∧ T < p ∧ (d = 2 ∨ ∃ a b : ℕ, a*b = p+1 ∧ a+b = d)).card +
    ((Finset.range p).filter fun t =>
      let T := t*(t+1)/2
      let d := p-T
      p ≤ 2*T ∧ T < p ∧ (∃ j : ℕ, 2 ≤ j ∧ 4*(1+j*p) ≤ d^2 ∧ IsSquare (d^2-4*(1+j*p)))).card < p.sqrt/8

/-- The unit pair and the factor pairs of p+1 giving a triangular complement. -/
def H2 : Prop := by
  classical
  exact ∀ p : ℕ, p.Prime → 131072 ≤ p →
    ((Finset.range p).filter fun t =>
      let T := t*(t+1)/2
      let d := p-T
      p ≤ 2*T ∧ T < p ∧ (d = 2 ∨ ∃ a b : ℕ, a*b = p+1 ∧ a+b = d)).card ≤ p.sqrt/64+1

/-- Higher quotients require a square at distance 4(1+jp) from d squared. -/
def H3 : Prop := by
  classical
  exact ∀ p : ℕ, p.Prime → 131072 ≤ p →
    ((Finset.range p).filter fun t =>
      let T := t*(t+1)/2
      let d := p-T
      p ≤ 2*T ∧ T < p ∧ (∃ j : ℕ, 2 ≤ j ∧ 4*(1+j*p) ≤ d^2 ∧ IsSquare (d^2-4*(1+j*p)))).card + (p.sqrt/64+1) < p.sqrt/8

theorem main : H1 → H2 → H3 → OMA.R_oeis_a260929_R1.H3 := by
  classical
  intro hsparse hlow hhigh p hp hbase
  let low := ((Finset.range p).filter fun t =>
      let T := t*(t+1)/2
      let d := p-T
      p ≤ 2*T ∧ T < p ∧ (d = 2 ∨ ∃ a b : ℕ, a*b = p+1 ∧ a+b = d))
  let high := ((Finset.range p).filter fun t =>
      let T := t*(t+1)/2
      let d := p-T
      p ≤ 2*T ∧ T < p ∧ (∃ j : ℕ, 2 ≤ j ∧ 4*(1+j*p) ≤ d^2 ∧ IsSquare (d^2-4*(1+j*p))))
  change ((Finset.range p).filter fun t => p ≤ 2*(t*(t+1)/2) ∧ t*(t+1)/2 < p ∧
    ∃ k : Fin p, 0 < k.val ∧ k.val + ((k.val : ZMod p)⁻¹).val = p+t*(t+1)/2).card < p.sqrt/8
  apply lt_of_le_of_lt (b := low.card + high.card)
  ·
    refine le_trans (Finset.card_le_card (t := low ∪ high) ?_) (Finset.card_union_le _ _)
    intro t ht
    obtain ⟨hm,hleft,hright,k,hk,hs⟩ := Finset.mem_filter.mp ht
    rcases complement_layers hp hright k hk hs with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hleft,hright,Or.inl h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hleft,hright,Or.inr h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,hleft,hright,h⟩)
  by_cases hsmall : p < 131072
  · exact hsparse p hp hbase hsmall
  · have hl : low.card ≤ p.sqrt/64+1 := hlow p hp (by omega)
    have hh : high.card + (p.sqrt/64+1) < p.sqrt/8 := hhigh p hp (by omega)
    omega

end OMA.R_oeis_a260929_R1_H3_R1
