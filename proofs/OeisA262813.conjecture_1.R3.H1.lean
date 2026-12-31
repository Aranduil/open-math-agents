import OMAReductions.R_OeisA262813_conjecture_1_R3
import Mathlib.Data.Nat.Bitwise

/-
# Unrestricted cubes through 383390

Credit: @retiredrats
Source: https://oeis.org/A262813
Use y < 512, 1 ≤ z ≤ 876 and x < 40. The tag z is shifted by one.
-/
namespace SmallCubes

def shift (f : ℕ → ℕ) (bits : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i prev => prev ||| (bits <<< f i))

def mask (l w : ℕ) : ℕ := ((1 <<< w)-1) <<< l

theorem read_shift (f : ℕ → ℕ) (bits size n : ℕ)
    (h : (shift f bits size).testBit n = true) :
    ∃ i m : ℕ, bits.testBit m = true ∧ m + f i = n := by
  induction size with
  | zero => change (0:ℕ).testBit n = true at h;simp at h
  | succ k ih =>
    change (shift f bits k ||| (bits <<< f k)).testBit n = true at h
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with old|⟨le,bit⟩
    · exact ih old
    · exact ⟨k,n-f k,bit,Nat.sub_add_cancel le⟩

theorem in_mask (l w n : ℕ) (lo : l ≤ n) (hi : n < l+w) :
    (mask l w).testBit n = true := by
  unfold mask
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

theorem first (f : ℕ → ℕ) (k n : ℕ) (bit : (shift f 1 k).testBit n = true) :
    ∃ i : ℕ, f i = n := by
  obtain ⟨i,m,b,e⟩ := read_shift _ _ _ _ bit
  change ((2:ℕ)^0).testBit m = true at b
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at b
  exact ⟨i,by omega⟩

def sq := shift (fun i => i^2) 1 512
def plusT := shift (fun j => (j+1)*(j+2)/2) sq 876
def result := shift (fun k => k^3) plusT 40

set_option maxRecDepth 15000 in
set_option maxHeartbeats 7000000 in
theorem checked : result &&& mask 1 383390 = mask 1 383390 := by decide +kernel

end SmallCubes

open SmallCubes
theorem OMA.solution : OMA.R_OeisA262813_conjecture_1_R3.H1 := by
  intro n lo hi
  have bit : (result &&& mask 1 383390).testBit n = true := by
    rw [checked]
    exact in_mask _ _ n lo hi
  rw [Nat.testBit_land,Bool.and_eq_true] at bit
  obtain ⟨x,m,hm,hx⟩ := read_shift (fun k => k^3) plusT 40 n bit.1
  obtain ⟨j,l,hl,hj⟩ := read_shift (fun j => (j+1)*(j+2)/2) sq 876 m hm
  obtain ⟨y,hy⟩ := first (fun i => i^2) 512 l hl
  refine ⟨x,y,j+1,by omega,?_⟩
  change n = x^3 + y^2 + (j+1)*(j+2)/2
  omega
