import OMAReductions.R_oeis_a291123_R1_H1_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-
# Two different odd primes in A291123, below 2^21 with ten exclusions

Credit: @retiredrats
Source: https://oeis.org/A291123
Use primes 2x+1 at most 751. After subtracting 4x^2 the two
squares have opposite parity. Build their mask once, then shift it
only at prime indices. A collision between shifts forces different
values of x, irrespective of multiplicities inside one shift.
-/
namespace PrimeShifts
def tests (p : ℕ) : ℕ → Bool :=
  Nat.rec true (fun i b => decide (p%(i+2) ≠ 0 ∨ p < (i+2)*(i+2)) && b)
theorem prime {p : ℕ} (h : 2 ≤ p ∧ p ≤ 1600) (ok : tests p 39 = true) : p.Prime := by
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
    none 39 ok d l (r.trans ((Nat.sqrt_le_sqrt h.2).trans_eq (Nat.sqrt_eq 40))) (Nat.le_sqrt.mp r)⟩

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



def M := (1 <<< 2097152)-1
def base : ℕ := binary 11 0 &&& M
def sums : ℕ → ℕ := Nat.rec 0 (fun w m => m ||| (base <<< (w^2)))
def pairs := sums 576 &&& M
def offsets : ℕ → ℕ × ℕ :=
  Nat.rec (0,0) (fun i s =>
    let t := if tests (2*(i+1)+1) 39 then pairs <<< ((i+1)^2) else 0
    (s.1 ||| t,s.2 ||| (s.1 &&& t)))
def listed (s : List ℕ) : ℕ := s.foldr (fun i z => z ||| (1 <<< i)) 0
def excluded := listed [0,1,2,3,6,9,18,23,44,72]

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
    obtain ⟨j,_,g⟩ := binary_sound 11 0 _ b.1
    unfold T at g
    exact ⟨j,w,by omega⟩

def hit (n x : ℕ) : Prop := (2*x+1).Prime ∧ ∃ j w : ℕ, n=x^2+j*(j+1)+w^2

theorem step (i n : ℕ) (l : i < 375)
    (b : (if tests (2*(i+1)+1) 39 then pairs <<< ((i+1)^2) else 0).testBit n = true) :
    hit n (i+1) := by
  split at b
  next h =>
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at b
    unfold pairs at b
    rw [Nat.testBit_land,Bool.and_eq_true] at b
    obtain ⟨j,w,e⟩ := sums_sound 576 _ b.2.1
    exact ⟨prime (by omega) h,j,w,by omega⟩
  next h => simp at b

theorem sound (k n : ℕ) (l : k ≤ 375) :
    ((offsets k).1.testBit n = true → ∃ x : ℕ, x ≤ k ∧ hit n x) ∧
    ((offsets k).2.testBit n = true → ∃ x u : ℕ, x ≠ u ∧ hit n x ∧ hit n u) := by
  induction k with
  | zero => constructor <;> intro h <;> change (0:ℕ).testBit n = true at h <;> simp at h
  | succ i ih =>
    obtain ⟨one,two⟩ := ih (by omega)
    let t : ℕ := if tests (2*(i+1)+1) 39 then pairs <<< ((i+1)^2) else 0
    constructor
    · intro h
      change ((offsets i).1 ||| t).testBit n = true at h
      rw [Nat.testBit_lor,Bool.or_eq_true] at h
      rcases h with a|a
      · obtain ⟨x,hx,p⟩ := one a
        exact ⟨x,by omega,p⟩
      · exact ⟨i+1,le_rfl,step i n l a⟩
    · intro h
      change ((offsets i).2 ||| ((offsets i).1 &&& t)).testBit n = true at h
      rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_land,Bool.and_eq_true] at h
      rcases h with a|⟨b,c⟩
      · exact two a
      · obtain ⟨x,hx,p⟩ := one b
        exact ⟨x,i+1,by omega,p,step i n l c⟩

theorem onList (s : List ℕ) (n : ℕ) : (listed s).testBit n = true → n ∈ s := by
  induction s with
  | nil => simp [listed]
  | cons k xs ih =>
    change (listed xs ||| (1 <<< k)).testBit n = true → _
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons]
    exact fun h => h.elim (fun a => Or.inr (ih a)) (fun e => Or.inl e.symm)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked : ((offsets 375).2 ||| excluded) &&& M = M := by decide +kernel

end PrimeShifts
open PrimeShifts

theorem OMA.solution : OMA.R_oeis_a291123_R1_H1_R1.H2 := by
  intro n l out
  have a : M.testBit n = true := by
    rw [M,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact l
  have b : (((offsets 375).2 ||| excluded) &&& M).testBit n = true :=
    (congrArg (fun q => Nat.testBit q n) checked).trans a
  rw [Nat.testBit_land,Bool.and_eq_true,Nat.testBit_lor,Bool.or_eq_true] at b
  have c := b.1.resolve_right (fun h => out (onList _ _ h))
  obtain ⟨x,u,d,⟨p,f⟩,⟨q,g⟩⟩ := (sound 375 n le_rfl).2 c
  exact ⟨x,u,d,p,q,f,g⟩
