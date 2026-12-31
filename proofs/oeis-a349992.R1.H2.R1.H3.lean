import OMAReductions.R_oeis_a349992_R1_H2_R1

-- Credit: @retiredrats
-- Two different quartic coordinates, both in the interval from 0 to 27.
namespace Small349
open OMA.S_oeis_a349992
open OMA.R_oeis_a349992_R1

def F (i : ℕ) := 3*i^2+2*i+1
def Z : ℕ → ℕ → ℕ :=
  Nat.rec (fun a => (1:ℕ) ||| (1 <<< (2*a+1))) (fun h recu a =>
    let b := a+2^h
    recu a ||| (recu b <<< (F b-F a)))

def mask := (1 <<< 4194304) - 1
def base := (Z 11 0 <<< 1) &&& mask
def addSq : ℕ → ℕ := Nat.rec 0 (fun i a => a ||| (base <<< i^2))
def norms := addSq 2048 &&& mask
def choices := norms ||| (norms <<< 2)
def row (i : ℕ) := choices <<< i^4
def one : ℕ → ℕ := Nat.rec 0 (fun i a => a ||| row i)
def two : ℕ → ℕ := Nat.rec 0 (fun i a => a ||| (one i &&& row i))
def region := ((1 <<< 3194303)-1) <<< 1000001

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem checked : two 28 &&& region = region := by decide +kernel

theorem readZ (h a n : ℕ) (he : (Z h a).testBit n = true) :
    ∃ z : ℕ, z^2+2=3*(F a+n) := by
  induction h generalizing a n with
  | zero =>
    change ((1:ℕ) ||| (1 <<< (2*a+1))).testBit n = true at he
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq] at he
    rcases he with h|rfl
    · change ((2:ℕ)^0).testBit n = true at h
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
      exact ⟨3*a+1,by rw [←h];unfold F;ring⟩
    · exact ⟨3*a+2,by unfold F;ring⟩
  | succ h ih =>
    let b := a+2^h
    change (Z h a ||| (Z h b <<< (F b-F a))).testBit n = true at he
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with h|⟨l,e⟩
    · exact ih _ _ h
    · obtain ⟨z,hz⟩ := ih b _ e
      have ab : a ≤ b := Nat.le_add_right _ _
      have le : F a ≤ F b := by unfold F; nlinarith
      exact ⟨z,by omega⟩

theorem readSum (k n : ℕ) (h : (addSq k).testBit n = true) :
    ∃ y z : ℕ, 3*y^2+z^2+2=3*n := by
  induction k with
  | zero => change (0:ℕ).testBit n=true at h; simp at h
  | succ k ih =>
    change (addSq k ||| (base <<< k^2)).testBit n=true at h
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|⟨l,e⟩
    · exact ih h
    rw [base,Nat.testBit_land,Bool.and_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨z,hz⟩ := readZ _ _ _ e.1.2
    rw [show F 0=1 by decide] at hz
    exact ⟨k,z,by omega⟩

theorem readRow (x n : ℕ) (h : (row x).testBit n = true) :
    ∃ y z w : ℕ, P n x y z w := by
  rw [row,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,choices,
    Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨l,h|⟨l',h⟩⟩
  · rw [norms,Nat.testBit_land,Bool.and_eq_true] at h
    obtain ⟨y,z,e⟩ := readSum _ _ h.1
    exact ⟨y,z,0,(cleared _ _ _ _ _).mpr ⟨by decide,by norm_num;omega⟩⟩
  · rw [norms,Nat.testBit_land,Bool.and_eq_true] at h
    obtain ⟨y,z,e⟩ := readSum _ _ h.1
    exact ⟨y,z,1,(cleared _ _ _ _ _).mpr ⟨by decide,by norm_num;omega⟩⟩

theorem readOne (k n : ℕ) (h : (one k).testBit n=true) :
    ∃ i : ℕ, i<k ∧ (row i).testBit n=true := by
  induction k with
  | zero => change (0:ℕ).testBit n=true at h;simp at h
  | succ k ih =>
    change (one k ||| row k).testBit n=true at h
    rw [Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,l,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨k,by omega,h⟩

theorem readTwo (k n : ℕ) (h : (two k).testBit n=true) :
    ∃ i j : ℕ, i<j ∧ j<k ∧ (row i).testBit n=true ∧ (row j).testBit n=true := by
  induction k with
  | zero => change (0:ℕ).testBit n=true at h;simp at h
  | succ k ih =>
    change (two k ||| (one k &&& row k)).testBit n=true at h
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_land,Bool.and_eq_true] at h
    rcases h with h|⟨f,g⟩
    · obtain ⟨i,j,l,u,e⟩ := ih h
      exact ⟨i,j,l,by omega,e⟩
    · obtain ⟨i,l,e⟩ := readOne _ _ f
      exact ⟨i,k,l,by omega,e,g⟩

theorem inRegion (a b n : ℕ) (l : a ≤ n) (h : n < a+b) :
    ((((1:ℕ) <<< b)-1) <<< a).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

end Small349
open Small349

theorem OMA.solution : OMA.R_oeis_a349992_R1_H2_R1.H3 := by
  intro n l u
  have h : region.testBit n = true := inRegion 1000001 3194303 n l u
  rw [←checked,Nat.testBit_land,Bool.and_eq_true] at h
  obtain ⟨x,X,a,b,hx,hX⟩ := readTwo _ _ h.1
  obtain ⟨y,z,w,he⟩ := readRow _ _ hx
  obtain ⟨Y,Z,W,hf⟩ := readRow _ _ hX
  exact ⟨x,y,z,w,X,Y,Z,W,he,hf,a,by omega⟩
