import OMAStatements.S_oeis_a297464
import Mathlib

-- Problem: OEIS A297464, conjecture of Kimberling for the system a(n), b(n), c(n) = least new,
-- d(n) = a(n) + b(n) + c(n): with the terms counted from 1, 0 <= 10n - 6 - 3a <= 2,
-- 0 <= 10n - 2 - 3b <= 3, 0 <= 10n + 1 - 3c <= 3, 0 <= 10n - 3 - d <= 2; and the conjectured
-- recurrence a(n) = a(n-1) + a(n-3) - a(n-4) for n >= 4.
-- Statement: statements/oeis-a297464.lean (declaration OMA.S_oeis_a297464.main)
-- The argument follows the merged proof of the sibling entry A297465 (same system).
--
-- Proof (indices from 0). Let del(3j) = 1, del(3j+1) = 2 - del(j), del(3j+2) = 0 and
-- D(n) = 10n + 7 - del(n). Then d(n) = D(n), and D(n) is 5, 6 or 7 modulo 10. Invariant: after
-- step n the placed numbers are {1, ..., M} and the D(i) with i <= n, where M = 10j + 3,
-- 10j + 7, 10j + 10 for n = 3j, 3j + 1, 3j + 2. In the block of the numbers 10j + 1, ...,
-- 10j + 10 the only number D(i) is D(j), which is 10j + 7 - del(j) and is placed before step
-- 3j + 1. So step 3j places 10j + 1, 10j + 2, 10j + 3 (sum 30j + 6 = D(3j)); step 3j + 1
-- places the three numbers of 10j + 4, ..., 10j + 7 that are not D(j) (sum
-- 30j + 15 + del(j) = D(3j + 1)); step 3j + 2 places 10j + 8, 10j + 9, 10j + 10 (sum
-- 30j + 27 = D(3j + 2)). The four inequalities follow in each case. The invariant also gives
-- a(3j) = 10j + 1, a(3j + 1) = 10j + 4, a(3j + 2) = 10j + 8, so a(n + 3) = a(n) + 10, which
-- gives the recurrence.

namespace OMA.A297464

open OMA.S_oeis_a297464

lemma mex_eq (s : Finset ℕ) (m : ℕ) (hm : 0 < m) (hns : m ∉ s)
    (hall : ∀ k, 0 < k → k < m → k ∈ s) : leastNew s = m := by
  unfold leastNew
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm, hns⟩
  · refine le_csInf ⟨m, hm, hns⟩ ?_
    rintro k ⟨hk, hks⟩
    by_contra hlt
    exact hks (hall k hk (by omega))

/-- The correction term of d: d(n) = 10 n + 7 - del(n). -/
def del : ℕ → ℕ
  | n => if h : n % 3 = 0 then 1 else if h' : n % 3 = 2 then 0 else 2 - del (n / 3)
decreasing_by omega

lemma del_le (n : ℕ) : del n ≤ 2 := by
  rw [del]; split_ifs <;> omega

/-- The closed form of d. -/
def D (n : ℕ) : ℕ := 10 * n + 7 - del n

-- All positions through M are filled. In the next block, there are
-- three holes and at most one value already filled by D.
def M (n : ℕ) := (10*n+11)/3
def A (n : ℕ) := (10*n+4)/3
def B (n : ℕ) := A n + if n%3=1 ∧ del (n/3)=2 then 2 else 1
def C (n : ℕ) := A n + if n%3=1 ∧ del (n/3)≠0 then 3 else 2

def Good (U : Finset ℕ) (n : ℕ) :=
  ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ M n) ∨ ∃ i ≤ n, k = D i

lemma holes (n k : ℕ) (U) (h : Good U n) (lo : M n < k) (hi : k ≤ M (n+1)) :
    k ∉ U ↔ k=A (n+1) ∨ k=B (n+1) ∨ k=C (n+1) := by
  have e : k ∈ U ↔ k=D (n/3) := by
    rw [h]
    refine ⟨?_,fun g => .inr ⟨n/3,by omega,g⟩⟩
    rintro (g|⟨i,_,rfl⟩)
    · omega
    have : i = n/3 := by
      have := del_le i
      unfold D M at lo hi
      omega
    rw [this]
  rw [e]
  have h1 := del_le (n/3)
  have h2 : (n+1)%3=1 → del ((n+1)/3) = del (n/3) := by
    intro g
    congr 1
    omega
  unfold M at lo hi
  unfold B C A D
  by_cases r : (n+1)%3=1
  · rw [h2 r]
    split_ifs <;> omega
  simp only [r,false_and,if_false]
  omega

lemma total (n) : A n + B n + C n = D n := by
  have := del_le (n/3)
  unfold D
  rw [del]
  unfold B C A
  split_ifs <;> omega

set_option maxHeartbeats 1200000 in
lemma inv (n) : ∃ U, state n = (A n,B n,C n,D n,U) ∧ Good U n := by
  induction n with
  | zero =>
    refine ⟨{1,2,3,6},?_,?_⟩
    · rw [state]; simp [A,B,C,D,show del 0 = 1 by rw [del]; decide]
    intro k
    simp [M,D,show del 0 = 1 by rw [del]; decide]
    omega
  | succ n ih =>
    obtain ⟨U,h,g⟩ := ih
    let x := A (n+1)
    let y := B (n+1)
    let z := C (n+1)
    have hs : M n < x ∧ x < y ∧ y < z ∧ z ≤ M (n+1) := by
      dsimp [x,y,z,B,C,A,M]
      split_ifs <;> omega
    have u (k) (a : 0 < k) (b : k ≤ M (n+1)) : k ∉ U ↔ k=x ∨ k=y ∨ k=z := by
      by_cases hk : M n < k
      · exact holes n k U g hk b
      have := (g k).mpr (.inl ⟨a,by omega⟩)
      grind
    have e1 : leastNew U = x := by
      apply mex_eq <;> grind
    have e2 : leastNew (insert x U) = y := by
      apply mex_eq <;> grind
    have e3 : leastNew (insert y (insert x U)) = z := by
      apply mex_eq <;> grind
    refine ⟨insert (D (n+1)) (insert z (insert y (insert x U))),?_,?_⟩
    · simp only [state,h,e1,e2,e3,show x+y+z=D (n+1) from total _]
      rfl
    intro k
    have w : (∃ i ≤ n+1, k=D i) ↔ k=D (n+1) ∨ ∃ i ≤ n, k=D i := by
      simp [Nat.le_succ_iff,or_and_right,exists_or]
      exact or_comm
    simp only [Finset.mem_insert,w]
    have := g k
    grind

theorem solution : type_of% @OMA.S_oeis_a297464.main := by
  constructor
  case right =>
    intro n hn
    have e (m) : a m = A m := by obtain ⟨_,h,_⟩ := inv m; simp [a,h]
    have p (m) : A (m+3) = A m+10 := by
      unfold A
      rw [Nat.mul_add,show 10*3 = 3*10 by decide,Nat.add_right_comm,Nat.add_mul_div_left _ _ (by decide)]
    have j := p (n-3)
    have l := p (n-4)
    rw [show n-3+3=n by omega] at j
    rw [show n-4+3=n-1 by omega] at l
    simp only [e]; omega
  intro n
  obtain ⟨_,h,_⟩ := inv n
  have := del_le n
  simp only [a,b,c,d,h,B,C,A,D]
  split_ifs <;> omega

end OMA.A297464

theorem OMA.solution : type_of% @OMA.S_oeis_a297464.main := OMA.A297464.solution
