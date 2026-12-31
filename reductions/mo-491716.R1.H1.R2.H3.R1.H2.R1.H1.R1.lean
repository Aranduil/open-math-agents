import OMAReductions.R_mo_491716_R1_H1_R2_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_mo_491716_R1_H1_R2_H3_R1_H2_R1_H1_R1

open Finset Polynomial OMA.BellProjective OMA.S_mo_491716

def H1 : Prop :=
  ∀ p ℓ k u : ℕ, 300 < p → p ≤ 450 → p.Prime → 11 < p → p ≠ 17 → ¬(Q p).Prime → ℓ.Prime →
    p ∣ ℓ-1 → Q p = ℓ^(k+1)*u → ¬ℓ ∣ u → (p+p-1).choose p ≤ u →
    (∀ t v : ℕ, (p.digits (u*t+v)).sum < p → (p.digits v).sum < p →
      (p.digits (u*t+v)).sum = (p.digits v).sum) →
    (∀ j ≤ p, (∑ s : Fin (j+1), p.choose s.val *
      ((p-s.val).multichoose (p-j) * s.val.multichoose (j-s.val))) ≤ u) →
    ∃ (d : Fin p → ℕ) (m : ℕ), (∀ i, d i < p) ∧ m < p ∧
      u ∣ (∑ i, d i * p^i.val) ∧
      (∏ i : Fin p, (X+C (i.val : ZMod p))^(d i-m)) %ₘ (X^p-X-1) ≠
      (∏ i : Fin p, (X+C (i.val : ZMod p))^(m-d i)) %ₘ (X^p-X-1)

def H2 : Prop :=
  ∀ p ℓ k u : ℕ, 450 < p → p ≤ 600 → p.Prime → 11 < p → p ≠ 17 → ¬(Q p).Prime → ℓ.Prime →
    p ∣ ℓ-1 → Q p = ℓ^(k+1)*u → ¬ℓ ∣ u → (p+p-1).choose p ≤ u →
    (∀ t v : ℕ, (p.digits (u*t+v)).sum < p → (p.digits v).sum < p →
      (p.digits (u*t+v)).sum = (p.digits v).sum) →
    (∀ j ≤ p, (∑ s : Fin (j+1), p.choose s.val *
      ((p-s.val).multichoose (p-j) * s.val.multichoose (j-s.val))) ≤ u) →
    ∃ (d : Fin p → ℕ) (m : ℕ), (∀ i, d i < p) ∧ m < p ∧
      u ∣ (∑ i, d i * p^i.val) ∧
      (∏ i : Fin p, (X+C (i.val : ZMod p))^(d i-m)) %ₘ (X^p-X-1) ≠
      (∏ i : Fin p, (X+C (i.val : ZMod p))^(m-d i)) %ₘ (X^p-X-1)

theorem main : H1 → H2 → OMA.R_mo_491716_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 p ℓ k u hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p ℓ k u hlo h
  · exact h2 p ℓ k u (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_491716_R1_H1_R2_H3_R1_H2_R1_H1_R1
