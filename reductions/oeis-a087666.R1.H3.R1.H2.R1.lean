import OMAReductions.R_oeis_a087666_R1_H3_R1
import Mathlib

/-!
# Square-scale smoothing of the integer stopping-time discrepancy
Credit: @Zihanbubu. Source: https://oeis.org/A087666.
Benoit Cloitre's mean conjecture, in the integer formulation by @Oceanswave.
H1 is proved. H2 asks for a cubic main term for a tapered first moment.
This argument uses no assumption that all the orbits stop.
-/

namespace OMA.R_oeis_a087666_R1_H3_R1_H2_R1
open OMA.S_oeis_a087666
open Finset

/-- Sandwich a clipped triangular sum by the two sharp cumulative sums. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (s : ℕ),
    let W := ∑ j ∈ Icc 6 (s^2+s), (f j : ℤ) * (min s (s^2+s-j) : ℕ)
    (s : ℤ) * (∑ j ∈ Icc 6 (s^2), (f j : ℤ)) ≤ W ∧
    W ≤ (s : ℤ) * (∑ j ∈ Icc 6 (s^2+s), (f j : ℤ))

/-- One tapered statistic per square, with no pointwise control requested. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ s : ℕ, 1 ≤ s →
    |(∑ j ∈ Icc 6 (s^2+s), (a j : ℤ) * (min s (s^2+s-j) : ℕ)) - 2*(s : ℤ)^3| ≤
      (C : ℤ) * (s : ℤ)^2

theorem sandwich : H1 := by
  intro f s
  dsimp only
  rw [mul_sum, mul_sum]
  constructor
  · apply le_trans (b := ∑ j ∈ Icc 6 (s^2), (f j : ℤ) * (min s (s^2+s-j) : ℕ))
    · apply le_of_eq
      apply sum_congr rfl
      intro j hj
      have hj' := (mem_Icc.mp hj).2
      rw [min_eq_left (by omega : s ≤ s^2+s-j), mul_comm]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨h, hl⟩ := mem_Icc.mp hj
        exact mem_Icc.mpr ⟨h, by omega⟩
      · intros; positivity
  · apply sum_le_sum
    intro j _
    rw [mul_comm (s : ℤ)]
    gcongr
    exact min_le_left _ _

theorem main : H1 → H2 → OMA.R_oeis_a087666_R1_H3_R1.H2 := by
  intro pack sm
  obtain ⟨C,hC⟩ := sm
  let F (n : ℕ) := ∑ j ∈ Icc 6 n, (a j : ℤ)
  have mon : Monotone F := by
    intro m n h
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans h⟩)
      (fun _ _ _ => by positivity)
  have win (s : ℕ) (hs : 1 ≤ s) :
      F (s^2) ≤ 2*(s:ℤ)^2 + C*s ∧
      2*(s:ℤ)^2 - C*s ≤ F (s^2+s) := by
    obtain ⟨l,u⟩ := pack a s
    obtain ⟨e,g⟩ := abs_le.mp (hC s hs)
    have hp : 0 < (s : ℤ) := by omega
    unfold F
    constructor
    · apply le_of_mul_le_mul_left _ hp
      linarith
    · apply le_of_mul_le_mul_left _ hp
      linarith
  refine ⟨(2*C+10)^2, ?_⟩
  intro n hn
  let m := Nat.sqrt n
  have hm : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm1 : m^2 ≤ n := Nat.sqrt_le' n
  have hm2 : n < (m+1)^2 := Nat.lt_succ_sqrt' n
  have lo := (win (m-1) (by omega)).2.trans (mon (show (m-1)^2+(m-1) ≤ n from by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [hk] at hm1 ⊢
    simp only [Nat.succ_sub_one]
    nlinarith))
  have hi := (mon hm2.le).trans (win (m+1) (by omega)).1
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at lo
  push_cast at hi
  have h1 : (m:ℤ)^2 ≤ n := by exact_mod_cast hm1
  have h2 : (n:ℤ) < ((m:ℤ)+1)^2 := by exact_mod_cast hm2
  have hp : 2 ≤ (m:ℤ) := by omega
  have hcm : (C:ℤ) ≤ (C:ℤ)*m := by nlinarith
  have d : |F n - 2*(n:ℤ)| ≤ (2*(C:ℤ)+10)*m := by
    rw [abs_le]
    constructor <;> linarith
  change (F n - 2*(n:ℤ))^2 ≤ _
  push_cast
  calc
    _ = |F n - 2*(n:ℤ)|^2 := (sq_abs _).symm
    _ ≤ ((2*(C:ℤ)+10)*m)^2 := by gcongr
    _ ≤ _ := by rw [mul_pow]; gcongr

end OMA.R_oeis_a087666_R1_H3_R1_H2_R1
