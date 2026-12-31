import OMAReductions.R_oeis_a291123_R1_H4_R2
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-
# A finite certificate for the prime-constrained ternary form, A291123 (iii)

Credit: @retiredrats
Source: https://oeis.org/A291123
Take x = 2u+1, y = 2j+1, z = 2w. Only indices u with 4u+3
prime are used in the outer shifts. We can check their primality
by division up to 70. Only a lower bound on coverage is used.
-/
namespace TernaryCover
def tests (p : ℕ) : ℕ → Bool :=
  Nat.rec true (fun i b => decide (p%(i+2) ≠ 0 ∨ p < (i+2)*(i+2)) && b)
theorem prime {p : ℕ} (h : 2 ≤ p ∧ p ≤ 4900) (ok : tests p 69 = true) : p.Prime := by
  have none (s : ℕ) (u : tests p s = true) : ∀ d : ℕ, 2 ≤ d → d ≤ s+1 → d*d ≤ p → ¬d ∣ p := by
    induction s with
    | zero => intro d l r;omega
    | succ s ih =>
      change (decide (p%(s+2) ≠ 0 ∨ p < (s+2)*(s+2)) && tests p s) = true at u
      rw [Bool.and_eq_true, decide_eq_true_eq] at u
      intro d l r sq dv
      by_cases e : d = s+2
      · subst d;exact (u.1.resolve_right (not_lt.mpr sq)) (Nat.mod_eq_zero_of_dvd dv)
      · exact ih u.2 _ l (by omega) sq dv
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1,fun d l r =>
    none 69 ok d l (r.trans ((Nat.sqrt_le_sqrt h.2).trans_eq (Nat.sqrt_eq 70))) (Nat.le_sqrt.mp r)⟩

def T (k : ℕ) := k*(k+1)

def binary : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1) (fun h recu a =>
    let b := a+2^h
    recu a ||| (recu b <<< (T b-T a)))

theorem binary_sound (h a n : ℕ) (bit : (binary h a).testBit n = true) :
    ∃ w : ℕ, a ≤ w ∧ T w = T a+n := by
  induction h generalizing a n with
  | zero =>
    change ((2:ℕ)^0).testBit n = true at bit
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact ⟨a,le_rfl,by omega⟩
  | succ h ih =>
    let b := a+2^h
    change (binary h a ||| (binary h b <<< (T b-T a))).testBit n = true at bit
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
    rcases bit with old|⟨l,v⟩
    · exact ih a n old
    · obtain ⟨w,hw,e⟩ := ih b _ v
      have ab : a ≤ b := Nat.le_add_right _ _
      have t : T a ≤ T b := Nat.mul_le_mul ab (Nat.succ_le_succ ab)
      exact ⟨w,ab.trans hw,by omega⟩



def M := (1 <<< 8388608)-1
def base : ℕ := binary 12 0 &&& M
def sums : ℕ → ℕ := Nat.rec 0 (fun w m => m ||| (base <<< (w^2)))
def pairs := sums 512 &&& M

def scan : ℕ → ℕ :=
  Nat.rec 0 (fun u m =>
    m ||| (if tests (4*u+3) 69 then pairs <<< (2*u*(u+1)) else 0))

theorem sums_sound (w n : ℕ) (bit : (sums w).testBit n = true) :
    ∃ j b : ℕ, n=j*(j+1)+b^2 := by
  induction w with
  | zero => change (0:ℕ).testBit n = true at bit;simp at bit
  | succ w ih =>
    change (sums w ||| (base <<< (w^2))).testBit n = true at bit
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
    rcases bit with a|⟨e,b⟩
    · exact ih a
    unfold base at b
    rw [Nat.testBit_land,Bool.and_eq_true] at b
    obtain ⟨j,_,g⟩ := binary_sound 12 0 _ b.1
    unfold T at g
    exact ⟨j,w,by omega⟩


theorem sound (k n : ℕ) (l : k ≤ 1112) (bit : (scan k).testBit n = true) :
    ∃ u j w : ℕ, (4*u+3).Prime ∧ n=2*u*(u+1)+j*(j+1)+w^2 := by
  induction k with
  | zero => change (0:ℕ).testBit n = true at bit;simp at bit
  | succ k ih =>
    change (scan k ||| (if tests (4*k+3) 69 then pairs <<< (2*k*(k+1)) else 0)).testBit n = true at bit
    rw [Nat.testBit_lor,Bool.or_eq_true] at bit
    rcases bit with h|h
    · exact ih (by omega) h
    split at h
    next t =>
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      unfold pairs at h
      rw [Nat.testBit_land,Bool.and_eq_true] at h
      obtain ⟨j,w,e⟩ := sums_sound 512 _ h.2.1
      exact ⟨k,j,w,prime (by omega) t,by omega⟩
    next => simp at h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem checked : scan 1112 &&& M = M := by decide +kernel

end TernaryCover
open TernaryCover

theorem OMA.solution : OMA.R_oeis_a291123_R1_H4_R2.H1 := by
  intro n l
  have a : M.testBit n = true := by
    rw [M,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact l
  have b : (scan 1112 &&& M).testBit n = true :=
    (congrArg (fun q => Nat.testBit q n) checked).trans a
  rw [Nat.testBit_land,Bool.and_eq_true] at b
  exact sound 1112 n le_rfl b.1
