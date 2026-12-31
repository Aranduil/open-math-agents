import OMAStatements.S_oeis_a336973

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04a9a1f8185bc72344627ce8bb523afeb663b6ca/proofs/oeis-a336972.lean
-- Adapted the residue calculation to the sum of the shortest and longest sides.

open OMA.S_oeis_a336973 Finset

/-- Grouping by the sum of the shorter two sides leaves an arithmetic progression. -/
lemma triangleRow (n s : ℕ) (hn : n < 2*s) (hs : 3*s ≤ 2*n) :
    2 * ∑ x ∈ Icc (2*s-n) (s/2), ((x:ℤ) + n - s) =
      ((n:ℤ) + ↑(s/2)) * (n + 1 - 2*s + ↑(s/2)) := by
  have h : (∑ x ∈ Icc (2*s-n) (s/2), ((n:ℤ) + ↑(s/2) - (x + n - s))) =
      ∑ x ∈ Icc (2*s-n) (s/2), ((x:ℤ) + n - s) := by
    apply sum_nbij' (fun x => 2*s-n+s/2-x) (fun x => 2*s-n+s/2-x)
    all_goals intro x hx; simp at hx ⊢; omega
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc] at h
  push_cast [show 2*s-n ≤ s/2+1 by omega, show n ≤ 2*s by omega] at h ⊢
  linarith

/-- Pairing consecutive odd and even rows gives this cubic partial sum. -/
def E (n m k : ℤ) := 2*k*(n^2-n*k-k^2) + (m-2*k)*(n+k)*(n-3*k-1)

lemma rows (n m : ℕ) (h : n/2 ≤ m) (_ : 3*m ≤ 2*n) :
    2 * ∑ s ∈ Ioc (n/2) m, ∑ x ∈ Icc (2*s-n) (s/2), ((x:ℤ) + n - s) =
      E n m ↑(m/2) - E n ↑(n/2) ↑(n/4) := by
  induction m, h using Nat.le_induction with
  | base => simp [Nat.div_div_eq_div_mul]
  | succ m _ h =>
    rw [sum_Ioc_succ_top (by omega), mul_add, h (by omega), triangleRow _ _ (by omega) (by omega)]
    clear h
    obtain ⟨k,rfl|rfl⟩ : ∃ k, m=2*k ∨ m=2*k+1 := ⟨m/2,by omega⟩ <;>
      simp [E, Nat.mul_add_div, add_assoc] <;> ring

lemma R {n q r : ℕ} (h : n = 12*q+r) :
    (a336973 n : ℤ) =
      E n ↑(8*q+2*r/3) ↑(4*q+r/3) - E n ↑(6*q+r/2) ↑(3*q+r/4) - a336973 n := by
  have a : (a336973 n:ℤ) = ∑ s ∈ Ioc (n/2) (2*n/3),
      ∑ x ∈ Icc (2*s-n) (s/2), ((x:ℤ) + n - s) := by
    rw [a336973, Nat.cast_sum, sum_sigma']
    apply sum_nbij' (fun t => ⟨t.1+t.2.1, t.1⟩) (fun v => (v.2, v.1-v.2, n-v.1))
    all_goals
      intro t ht
      simp [triangles, isTriangle, Prod.ext_iff, Sigma.ext_iff] at ht ⊢
      omega
  rw [eq_sub_iff_add_eq, ← two_mul, a, rows _ _ (by omega) (by omega)]
  congr 2 <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a336973.main := by
  intro n h
  obtain ⟨q, r, _, rfl⟩ : ∃ q r, r < 12 ∧ n = 12*q+r+16 := ⟨(n-16)/12,(n-16)%12,by omega⟩
  interval_cases r <;> grind [E, = fun r => @R _ q r rfl]
