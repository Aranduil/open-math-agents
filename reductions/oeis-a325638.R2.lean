import OMAStatements.S_oeis_a325638
import Mathlib

namespace CarrylessDegree
open OMA.S_oeis_a325638

private theorem zero_right (fuel a : ℕ) : cl fuel a 0 = 0 := by
  induction fuel generalizing a with
  | zero => rfl
  | succ f ih => simp [cl, ih]

private theorem preserve_top {x y d : ℕ} (small : x < 2^d)
    (lo : 2^d ≤ y) (hi : y < 2^(d+1)) :
    2^d ≤ x ^^^ y ∧ x ^^^ y < 2^(d+1) := by
  have ybit : y.testBit d = true := by
    have hn : y ≠ 0 := by have := Nat.two_pow_pos d; omega
    have degree := (Nat.log2_eq_iff hn).2 ⟨lo,hi⟩
    simpa [degree] using Nat.testBit_log2 hn
  constructor
  · apply Nat.ge_two_pow_of_testBit
    simp [Nat.testBit_xor, Nat.testBit_lt_two_pow small, ybit]
  · apply Nat.xor_lt_two_pow _ hi
    exact lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))

theorem bounds (f a b : ℕ) (ha : 0<a) (hb : 0<b) (hf : b≤f) :
    2^(a.log2+b.log2) ≤ cl f a b ∧ cl f a b < 2^(a.log2+b.log2+1) := by
  induction f generalizing a b with
  | zero => omega
  | succ f ih =>
    by_cases unit : b=1
    · subst b
      simpa [cl, zero_right, show Nat.log2 1 = 0 by decide] using (Nat.log2_eq_iff (by omega : a≠0)).1 (rfl : a.log2=a.log2)
    have half : 0<b/2 := by omega
    have lowerBounds := ih (2*a) (b/2) (by omega) half (by omega)
    have bl : b.log2 = (b/2).log2+1 := by
      rw [Nat.log2_def b, if_pos (by omega)]
    rw [Nat.log2_two_mul (by omega : a≠0), show a.log2+1+(b/2).log2 = a.log2+b.log2 by omega] at lowerBounds
    rw [cl]
    apply preserve_top _ lowerBounds.1 lowerBounds.2
    have small := Nat.lt_log2_self (n := a)
    have le : a.log2+1 ≤ a.log2+b.log2 := by omega
    have bigger := Nat.pow_le_pow_right (n := 2) (by decide) le
    split <;> omega

end CarrylessDegree

namespace OMA.R_oeis_a325638_R2
open OMA.S_oeis_a325638

/-- Ordinary perfect numbers. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → sigma m = 2*m → Even m

/-- The only remaining multiplier below divisor sum 4m gives an ordinary XOR equation. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → sigma m < 4*m →
  sigma m = ((2*m) ^^^ (4*m)) → Even m

/-- At divisor sum at least 4m, the multiplier has a prescribed binary degree. -/
def H3 : Prop := ∀ m k : ℕ, 0 < m → 4*m ≤ sigma m →
  k.log2 = (sigma m).log2 - (2*m).log2 → clmul (2*m) k = sigma m → Even m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a325638.main := by
  intro h1 h2 h3 m hm ⟨k, hk⟩
  have sigpos : 0 < sigma m := by
    have h := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨one_dvd m, (by omega : m ≠ 0)⟩)
    change 0 < ∑ i ∈ m.divisors, i
    omega
  have kpos : 0<k := by
    by_contra! h
    have : k=0 := by omega
    subst k
    change 0 = sigma m at hk
    omega
  have bound := CarrylessDegree.bounds k (2*m) k (by omega) kpos (le_refl k)
  change 2^((2*m).log2+k.log2) ≤ clmul (2*m) k ∧ _ at bound
  change _ ∧ clmul (2*m) k < 2^((2*m).log2+k.log2+1) at bound
  rw [hk] at bound
  have degree := (Nat.log2_eq_iff (by omega : sigma m ≠ 0)).2 bound
  by_cases high : 4*m ≤ sigma m
  · exact h3 m k hm high (by omega) hk
  have small : k < 4 := by
    by_contra! h
    have d : 2 ≤ k.log2 := (Nat.le_log2 (by omega)).2 (by norm_num; omega)
    have e : (2*m).log2+2 ≤ (2*m).log2+k.log2 := by omega
    have lower := (Nat.pow_le_pow_right (n:=2) (by decide) e).trans bound.1
    have upper := Nat.lt_log2_self (n:=2*m)
    rw [show (2*m).log2+2 = ((2*m).log2+1)+1 by omega, pow_succ] at lower
    omega
  interval_cases k
  · apply h1 m hm
    simpa [clmul, cl] using hk.symm
  · have eq : sigma m = 4*m := by simpa [clmul,cl, ← Nat.mul_assoc] using hk.symm
    omega
  · apply h2 m hm (by omega)
    simpa [clmul,cl, ← Nat.mul_assoc] using hk.symm

end OMA.R_oeis_a325638_R2
