import OMAStatements.S_oeis_a309231
import Mathlib

-- Problem: OEIS A309231, conjecture of Kimberling: for the solution of the complementary
-- equation c(n) = a(2n) + b(2n) (a and b least new), 9n - c(n) is 1 or 2 for each n >= 1.
-- Statement: statements/oeis-a309231.lean (declaration OMA.S_oeis_a309231.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Let dl(2j+1) = 2 and dl(2j) = 3 - dl(j), so dl is 1 or 2, and let Cc(n) = 9n - dl(n).
-- Invariant: after step 2j the placed numbers are {1, ..., 9j} and the Cc(i), 1 <= i <= 2j,
-- and c(i) = Cc(i). The numbers Cc(i) are 7 or 8 modulo 9. Step 2j+1 places 9j + 1, ...,
-- 9j + 4, and c = (9j + 3) + (9j + 4) = 9(2j+1) - 2. In 9j + 5, ..., 9j + 9 the only placed
-- number is Cc(j+1) (9j + 7 or 9j + 8), so step 2j+2 places the four other numbers, and
-- c is 18j + 17 or 18j + 16, which is 9(2j+2) - (3 - dl(j+1)).

namespace OMA.A309231

open OMA.S_oeis_a309231

lemma mex_eq (s : Finset ℕ) (m : ℕ) (hm : 0 < m) (hns : m ∉ s)
    (hall : ∀ k, 0 < k → k < m → k ∈ s) : leastNew s = m := by
  unfold leastNew
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm, hns⟩
  · refine le_csInf ⟨m, hm, hns⟩ ?_
    rintro k ⟨hk, hks⟩
    by_contra hlt
    exact hks (hall k hk (by omega))

def dl : ℕ → ℕ
  | n => if h : n = 0 then 0 else if h' : n % 2 = 1 then 2 else 3 - dl (n / 2)
decreasing_by omega

lemma dr (n) (hn : 1 ≤ n) : dl n = 1 ∨ dl n = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [dl]
    split_ifs
    · omega
    · omega
    · have := ih (n/2) (by omega) (by omega)
      omega

def Cc (n : ℕ) := 9*n - dl n
def M (n : ℕ) := 9*n/2

def Good (U : Finset ℕ) (M n : ℕ) : Prop :=
  ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ M) ∨ ∃ i, 1 ≤ i ∧ i ≤ n ∧ k = Cc i

def Inv (n : ℕ) : Prop :=
  ∃ a b e f U, state n = (a,b,e,f,Cc n,U) ∧ Good U (M n) n

-- Only Cc q can have been placed in the current window.
set_option maxHeartbeats 1000000 in
lemma step (n q w x y z : ℕ) (ih : Inv n)
    (hs : M n < w ∧ w < x ∧ x < y ∧ y < z ∧ z = M (n+1))
    (hq : 0 < q ∧ 9*(q-1) ≤ M n ∧ z+2 < 9*(q+1) ∧ (q ≤ n ∨ z < Cc q))
    (hw : ∀ k, M n < k → k ≤ z → (k ≠ Cc q ↔ k=w ∨ k=x ∨ k=y ∨ k=z))
    (sum : Cc (n+1) = y+z) : Inv (n+1) := by
  obtain ⟨a,b,e,f,U,h,g⟩ := ih
  have u (k) (hk : 0 < k) (b : k ≤ z) : k ∉ U ↔ k=w ∨ k=x ∨ k=y ∨ k=z := by
    by_cases p : M n < k
    · rw [← hw k p b,g]
      apply not_congr
      refine ⟨?_, fun e => .inr ⟨q,by omega,by omega,e⟩⟩
      rintro (e|⟨i,l,_,rfl⟩)
      · omega
      have : i = q := by
        have := dr i l
        unfold Cc at p b
        omega
      rw [this]
    have := (g k).mpr (.inl ⟨hk,by omega⟩)
    grind
  have e1 : leastNew U = w := by
    clear * - hs u; apply mex_eq <;> grind
  have e2 : leastNew (insert w U) = x := by
    clear * - hs u; apply mex_eq <;> grind
  have e3 : leastNew (insert x (insert w U)) = y := by
    clear * - hs u; apply mex_eq <;> grind
  have e4 : leastNew (insert y (insert x (insert w U))) = z := by
    clear * - hs u; apply mex_eq <;> grind
  refine ⟨w,x,y,z,insert (Cc (n+1)) (insert z (insert y (insert x (insert w U)))),?_,?_⟩
  · simp only [state,h,e1,e2,e3,e4,sum]
  intro k
  have p : (∃ i, 1 ≤ i ∧ i ≤ n+1 ∧ k=Cc i) ↔
      (∃ i, 1 ≤ i ∧ i ≤ n ∧ k=Cc i) ∨ k=Cc (n+1) := by
    simp [Nat.le_succ_iff,or_and_right,and_or_left,exists_or]
  simp only [Finset.mem_insert,p]
  have := g k
  grind

set_option maxHeartbeats 1000000 in
lemma inv (n) : Inv n := by
  induction n with
  | zero =>
    refine ⟨0,0,0,0,∅,?_,?_⟩
    · simp [state,Cc]
    intro k
    simp [M]; omega
  | succ n ih =>
    rcases Nat.even_or_odd' n with ⟨j,rfl|rfl⟩
    · have := dr (j+1) (by omega)
      apply step _ (j+1) (9*j+1) (9*j+2) (9*j+3) (9*j+4) ih
      all_goals try simp only [Cc,M]
      all_goals try (intros; omega)
      rw [dl,dif_neg (by omega)]; split_ifs <;> omega
    have := dr (j+1) (by omega)
    apply step _ (j+1) (9*j+5) (9*j+6) (9*j+6+dl (j+1)) (9*j+9) ih
    all_goals try simp only [Cc,M]
    all_goals try (intros; omega)
    rw [dl,dif_neg (by omega),show (2*j+1+1)/2=j+1 by omega]; split_ifs <;> omega

theorem main' : type_of% @OMA.S_oeis_a309231.main := by
  intro n hn
  obtain ⟨_,_,_,_,_,h,_⟩ := inv n
  have := dr n hn
  simp only [c,h,Cc]
  omega

end OMA.A309231

theorem OMA.solution : type_of% @OMA.S_oeis_a309231.main := OMA.A309231.main'
