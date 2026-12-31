import OMAReductions.R_oeis_a003679_R3_H3_R2

/-!
# Ordinary pentagonal triples in the initial interval with all indices ≥ 5

Source: https://oeis.org/A003679
Credit: @retiredrats

Bit n of a support records a sum equal to n. The positive certificate
below is decoded by choosing one true disjunct at a time. Conversely
the negative certificate at 52800 shows that 6 is too large a uniform
lower bound on the three indices.
-/

namespace LargeIndices3679

open OMA.S_oeis_a003679

def nextMask (a v : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i t => t ||| (v <<< pent (a+i)))
def mask (a k : ℕ) := nextMask a (nextMask a (nextMask a 1 k) k) k
def window := ((1 <<< 2064085)-1) <<< 33067

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem checked : mask 5 1178 &&& window = window := by decide +kernel

theorem decode (a v k n : ℕ) (h : (nextMask a v k).testBit n = true) :
    ∃ i j : ℕ, a ≤ i ∧ v.testBit j = true ∧ j + pent i = n := by
  induction k with
  | zero => change (0:ℕ).testBit n = true at h; simp at h
  | succ k ih =>
    change (nextMask a v k ||| (v <<< pent (a+k))).testBit n = true at h
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with old|⟨e,b⟩
    · exact ih old
    · exact ⟨a+k,n-pent (a+k),by omega,b,by omega⟩

theorem region (a b n : ℕ) (l : a ≤ n) (h : n < a+b) :
    ((((1:ℕ) <<< b)-1) <<< a).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

theorem includeTerm (a v k n i : ℕ) (l : a ≤ i) (h : i < a+k)
    (b : v.testBit n = true) : (nextMask a v k).testBit (n+pent i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (nextMask a v k ||| (v <<< pent (a+k))).testBit _ = true
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases e : i=a+k
    · subst i
      exact Or.inr ⟨by omega, by simpa using b⟩
    · exact Or.inl (ih (by omega))

theorem sharp (x y z : ℕ) (hx : 6 ≤ x) (hy : 6 ≤ y) (hz : 6 ≤ z) :
    52800 ≠ pent x + pent y + pent z := by
  intro e
  have lim (i : ℕ) (h : pent i ≤ 52800) : i < 6+182 := by
    by_contra! he
    have hh := Nat.mul_le_mul he (by omega : 563 ≤ 3*i-1)
    unfold pent at h
    omega
  have b := includeTerm 6 1 182 0 x hx (lim x (by omega)) (by decide)
  have c := includeTerm 6 _ 182 _ y hy (lim y (by omega)) b
  have d := includeTerm 6 _ 182 _ z hz (lim z (by omega)) c
  rw [zero_add, ← e] at d
  exact (by decide +kernel : (mask 6 182).testBit 52800 ≠ true) d

end LargeIndices3679

open LargeIndices3679

theorem OMA.solution : OMA.R_oeis_a003679_R3_H3_R2.H2 := by
  intro n hn ht
  have h : window.testBit n = true := region 33067 2064085 n hn ht
  have e : (mask 5 1178 &&& window).testBit n = true :=
    (congrArg (fun u => Nat.testBit u n) checked).trans h
  rw [Nat.testBit_land,Bool.and_eq_true] at e
  obtain ⟨z,i,hz,hi,ei⟩ := decode _ _ _ _ e.1
  obtain ⟨y,j,hy,hj,ej⟩ := decode _ _ _ _ hi
  obtain ⟨x,k,hx,hk,ek⟩ := decode _ _ _ _ hj
  change ((2:ℕ)^0).testBit k = true at hk
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
  exact ⟨x,y,z,hx,hy,hz,by omega⟩
