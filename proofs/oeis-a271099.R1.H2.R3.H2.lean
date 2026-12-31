import OMAReductions.R_oeis_a271099_R1_H2_R3

/-!
# A271099: two different small values of z on a full interval

Source: https://oeis.org/A271099
Credit: @retiredrats

Each bit indexes a possible integer. Shifting an existing support by c*i³
appends one coordinate. The second layer of the final union tracks two
different final coordinates, not merely two orderings of the same tuple.

The cutoff z ≤ 5 cannot be reduced to 4 uniformly, by the separate check
at n = 1125 below. The check for the lower bound only needs short bitsets.
-/

namespace Check271

def F (c v : ℕ) : ℕ → ℕ := Nat.rec 0 (fun i a => a ||| (v <<< (c*i^3)))
def M := (1 <<< 8388608) - 1
def U := F 1 1 204
def V := F 1 U 204 &&& M
def X := F 2 V 162 &&& M
def Y := F 2 X 162 &&& M
def row (i : ℕ) := Y <<< (3*i^3)
def one : ℕ → ℕ := Nat.rec 0 (fun i a => a ||| row i)
def two : ℕ → ℕ := Nat.rec 0 (fun i b => b ||| (one i &&& row i))
def win := ((1 <<< 8388073) - 1) <<< 535

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem checked : two 6 &&& win = win := by decide +kernel

theorem readF (c v k n : ℕ) (h : (F c v k).testBit n = true) :
    ∃ i t : ℕ, v.testBit t = true ∧ t + c*i^3 = n := by
  induction k with
  | zero => change (0:ℕ).testBit n = true at h; simp at h
  | succ k ih =>
    change (F c v k ||| (v <<< (c*k^3))).testBit n = true at h
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with a|⟨a,b⟩
    · exact ih a
    · exact ⟨k,n-c*k^3,b,by omega⟩

theorem index (n z : ℕ) (h : (row z).testBit n = true) :
    ∃ u v x y : ℕ, u^3 + v^3 + 2*x^3 + 2*y^3 + 3*z^3 = n := by
  unfold row Y at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_land, Bool.and_eq_true] at h
  obtain ⟨y,j,hj,ej⟩ := readF _ _ _ _ h.2.1
  unfold X at hj
  rw [Nat.testBit_land, Bool.and_eq_true] at hj
  obtain ⟨x,k,hk,ek⟩ := readF _ _ _ _ hj.1
  unfold V at hk
  rw [Nat.testBit_land, Bool.and_eq_true] at hk
  obtain ⟨v,i,hi,ei⟩ := readF _ _ _ _ hk.1
  obtain ⟨u,t,ht,et⟩ := readF 1 1 204 i hi
  change ((2:ℕ)^0).testBit t = true at ht
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
  exact ⟨u,v,x,y,by omega⟩

theorem single (n k : ℕ) (h : (one k).testBit n = true) :
    ∃ z : ℕ, z < k ∧ (row z).testBit n = true := by
  induction k with
  | zero => change (0:ℕ).testBit n = true at h; simp at h
  | succ k ih =>
    change (one k ||| row k).testBit n = true at h
    rw [Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with a|a
    · obtain ⟨z,b,c⟩ := ih a
      exact ⟨z,by omega,c⟩
    · exact ⟨k,by omega,a⟩

theorem double (n k : ℕ) (h : (two k).testBit n = true) :
    ∃ z w : ℕ, z < w ∧ w < k ∧ (row z).testBit n = true ∧ (row w).testBit n = true := by
  induction k with
  | zero => change (0:ℕ).testBit n = true at h; simp at h
  | succ k ih =>
    change (two k ||| (one k &&& row k)).testBit n = true at h
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_land, Bool.and_eq_true] at h
    rcases h with a|⟨a,b⟩
    · obtain ⟨z,w,e,g,f⟩ := ih a
      exact ⟨z,w,e,by omega,f⟩
    · obtain ⟨z,e,g⟩ := single _ _ a
      exact ⟨z,k,e,by omega,g,b⟩

theorem window (a b n : ℕ) (l : a ≤ n) (h : n < a+b) :
    ((((1:ℕ) <<< b)-1) <<< a).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

theorem writeF (c v k n i : ℕ) (hi : i < k) (h : v.testBit n = true) :
    (F c v k).testBit (n+c*i^3) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (F c v k ||| (v <<< (c*k^3))).testBit _ = true
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with e|rfl
    · exact Or.inl (ih e)
    · exact Or.inr ⟨by omega, by simpa using h⟩

def short := F 2 (F 2 (F 1 (F 1 1 11) 11) 9) 9

theorem sharp (u v x y z : ℕ) (small : z ≤ 4)
    (repr : u^3 + v^3 + 2*x^3 + 2*y^3 + 3*z^3 = 1125) : z = 0 := by
  have lim (k : ℕ) (h : k^3 ≤ 1125) : k < 11 := by
    by_contra! he
    have := Nat.pow_le_pow_left he 3
    omega
  have lim' (k : ℕ) (h : 2*k^3 ≤ 1125) : k < 9 := by
    by_contra! he
    have := Nat.pow_le_pow_left he 3
    omega
  have a := writeF 1 1 11 0 u (lim u (by omega)) (by decide)
  have b := writeF 1 _ 11 _ v (lim v (by omega)) a
  have c := writeF 2 _ 9 _ x (lim' x (by omega)) b
  have d := writeF 2 _ 9 _ y (lim' y (by omega)) c
  have e : short.testBit (1125-3*z^3) = true := by
    rw [show 1125-3*z^3 = 0+1*u^3+1*v^3+2*x^3+2*y^3 by omega]
    exact d
  by_contra! hn
  have hp : 1 ≤ z := by omega
  interval_cases z <;> revert e <;> decide +kernel

end Check271

open Check271

theorem OMA.solution : OMA.R_oeis_a271099_R1_H2_R3.H2 := by
  intro n hl hh
  have h : win.testBit n = true := window 535 8388073 n hl hh
  have e : (two 6 &&& win).testBit n = true := (congrArg (fun j => Nat.testBit j n) checked).trans h
  rw [Nat.testBit_land,Bool.and_eq_true] at e
  obtain ⟨z,w,hzw,hw,a,b⟩ := double _ _ e.1
  exact ⟨z,w,hzw,by omega,index _ _ a,index _ _ b⟩
