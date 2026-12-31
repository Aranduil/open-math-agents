import OMAReductions.R_OeisA262813_conjecture_1_R3
import Mathlib.Data.Nat.Bitwise

/-
# Simultaneous coverage of three compressed intervals

Credit: @retiredrats
Source: https://oeis.org/A262813
The common binary table uses i < 2048 and j < 1792. The last
layer uses only cube bases 3t+r, t < 100, for each prescribed r.
-/
namespace CompressedCubes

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

def tri := shift (fun i => i*(i+1)/2) 1 2048
def binary := shift (fun j => j*(j+1)) tri 1792
def result (r : ℕ) := shift (fun t => ((3*t+r)^3+1)/3) binary 100
def wanted := mask 127797 4066507

set_option maxRecDepth 24000 in
set_option maxHeartbeats 15000000 in
theorem checked : result 0 &&& result 1 &&& result 2 &&& wanted = wanted := by decide +kernel

theorem covered (r n : ℕ) (hr : r < 3) (lo : 127797 ≤ n) (hi : n < 4194304) :
    (result r).testBit n = true := by
  have bit : (result 0 &&& result 1 &&& result 2 &&& wanted).testBit n = true := by
    rw [checked]
    exact in_mask 127797 4066507 n lo hi
  simp only [Nat.testBit_land,Bool.and_eq_true] at bit
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with h|h|h
  · exact h.symm ▸ bit.1.1.1
  · exact h.symm ▸ bit.1.1.2
  · exact h.symm ▸ bit.1.2

end CompressedCubes

open CompressedCubes
theorem OMA.solution : OMA.R_OeisA262813_conjecture_1_R3.H3 := by
  intro r n hr lo hi
  obtain ⟨t,m,hm,ht⟩ := read_shift (fun t => ((3*t+r)^3+1)/3) binary 100 n
    (covered r n hr lo hi)
  obtain ⟨j,l,hl,hj⟩ := read_shift (fun j => j*(j+1)) tri 1792 m hm
  obtain ⟨i,hi'⟩ := first (fun i => i*(i+1)/2) 2048 l hl
  refine ⟨t,i,j,?_⟩
  change n = ((3*t+r)^3+1)/3 + i*(i+1)/2 + j*(j+1)
  omega
