import OMAReductions.R_oeis_a175403_R2

/-
# The 2500-step exponent lattice

Credit: @retiredrats
Source: https://oeis.org/A175403
For each digit 2 through 9, the last five digits at exponents
2500,5000 repeat alternately forever. All possible blocks contain
zero and the tested digit is strictly below the leading one.
-/
namespace TailZero
open OMA.S_oeis_a175403

def hasZero (n : ℕ) : Prop :=
  n/10%10=0 ∨ n/1000%10=0 ∨ n/10000%10=0

theorem seed (b : ℕ) (lo : 2 ≤ b) (hi : b ≤ 9) :
    hasZero (b^2500 % 100000) ∧ hasZero (b^5000 % 100000) ∧
      b^7500 ≡ b^2500 [MOD 100000] := by
  unfold hasZero Nat.ModEq
  interval_cases b <;> decide +kernel

theorem cycles (b : ℕ) (lo : 2 ≤ b) (hi : b ≤ 9) (q : ℕ) :
    hasZero (b^(2500*(q+1)) % 100000) := by
  obtain ⟨one,two,period⟩ := seed b lo hi
  induction q using Nat.strong_induction_on with
  | h q ih =>
    match q with
    | 0 => exact one
    | 1 => exact two
    | j+2 =>
      have r := period.mul_right (b^(2500*j))
      rw [← pow_add,← pow_add,
        show 7500+2500*j=2500*(j+2+1) by omega,
        show 2500+2500*j=2500*(j+1) by omega] at r
      exact (show b^(2500*(j+2+1))%100000 = b^(2500*(j+1))%100000 from r).symm ▸
        ih j (by omega)

theorem zero_mem (n : ℕ) (big : 100000 ≤ n) (ok : hasZero (n%100000)) :
    0 ∈ (Nat.digits 10 n).reverse.tail := by
  obtain ⟨i,hi,hit⟩ : ∃ i : ℕ, i ≤ 4 ∧ n/10^i%10 = 0 := by
    rcases ok with a|a|a
    · exact ⟨1,by decide,by change n/10%10=0;omega⟩
    · exact ⟨3,by decide,by change n/1000%10=0;omega⟩
    · exact ⟨4,by decide,by change n/10000%10=0;omega⟩
  have len : 5 < (Nat.digits 10 n).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr big
  have h := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [hit,List.getD,List.getElem?_eq_getElem (by omega),Option.getD_some] at h
  have z : i < ((Nat.digits 10 n).reverse.tail.reverse).length := by
    simp only [List.length_reverse,List.length_tail];omega
  apply List.mem_reverse.mp
  have hx : (Nat.digits 10 n).reverse.tail.reverse =
      (Nat.digits 10 n).take ((Nat.digits 10 n).length-1) := by
    rw [← List.drop_one,List.drop_reverse,List.reverse_reverse]
  rw [hx]
  exact List.mem_of_getElem (i := i) (h := by simp only [List.length_take];omega)
    (by rw [List.getElem_take];exact h)

end TailZero
open OMA.S_oeis_a175403 OMA.R_oeis_a175403_R2 TailZero

theorem OMA.solution : OMA.R_oeis_a175403_R2.H1 := by
  intro b e lo hi pos div
  have lg : 2500 ≤ e := Nat.le_of_dvd pos div
  have big : 100000 ≤ b^e :=
    (show 100000 ≤ 2^17 by decide).trans ((Nat.pow_le_pow_left lo 17).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨q,rfl⟩ := div
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  subst q
  have h := zero_mem _ big (cycles b lo hi t)
  obtain ⟨a,_,eq⟩ := power (b^(2500*(t+1)))
  rw [eq,List.prod_eq_zero h,pow_zero]
