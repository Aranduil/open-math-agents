import OMAStatements.S_oeis_a267442

open OMA.S_oeis_a267442

private def xorRule (a _ c : Bool) : Bool := a != c

private def twice (rule : Bool → Bool → Bool → Bool) (a b c d e : Bool) : Bool :=
  rule (rule a b c) (rule b c d) (rule c d e)

private theorem two_steps (rule : Bool → Bool → Bool → Bool) (n : ℕ) (x : ℤ) :
    cell rule (n + 2) x = twice rule (cell rule n (x - 2)) (cell rule n (x - 1))
      (cell rule n x) (cell rule n (x + 1)) (cell rule n (x + 2)) := by
  simp only [cell, twice]
  rw [show x - 1 - 1 = x - 2 by omega, show x - 1 + 1 = x by omega,
    show x + 1 - 1 = x by omega, show x + 1 + 1 = x + 2 by omega]

private theorem symmetric (rule : Bool → Bool → Bool → Bool)
    (hr : ∀ a b c, rule a b c = rule c b a) (n : ℕ) (x : ℤ) :
    cell rule n (-x) = cell rule n x := by
  induction n generalizing x with
  | zero => simp [cell]
  | succ n ih =>
    simp only [cell.eq_2]
    rw [show -x - 1 = -(x + 1) by omega, show -x + 1 = -(x - 1) by omega, ih, ih, ih, hr]

private theorem mid (n : ℕ) (hn : 1 ≤ n) : cell xorRule n 0 = false := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  simp only [cell,xorRule,Int.zero_sub,Int.zero_add,symmetric xorRule (by decide)]
  cases cell xorRule m 1 <;> rfl

private theorem step (n : ℕ) (x : ℤ) :
    cell xorRule (n+1) x = (cell xorRule n (x-1) != cell xorRule n (x+1)) := rfl

-- Two steps of Rule 90 double all distances from the origin.
private theorem scale (n : ℕ) (x : ℤ) :
    cell xorRule (2*n) x = (if x%2=0 then cell xorRule n (x/2) else false) := by
  induction n generalizing x with
  | zero =>
    simp only [cell]
    split_ifs <;> simp <;> omega
  | succ n ih =>
    have t : ∀ a b d e f, twice xorRule a b d e f = (a != f) := by decide
    rw [show 2*(n+1)=2*n+2 by omega, two_steps, t, ih, ih, step,
      show (x-2)/2=x/2-1 by omega,show (x+2)/2=x/2+1 by omega,
      show (x-2)%2=x%2 by omega,show (x+2)%2=x%2 by omega]
    split_ifs <;> rfl

-- In each positive even row of Rule 129, the nonnegative half
-- consists of the complemented Rule 90 row, with sites 1,2,... doubled.
private theorem pairs (n : ℕ) (hn : 1 ≤ n) (x : ℤ) (hx : 0 ≤ x) :
    cell rule129 (2*n) x = !(cell xorRule n ((x+1)/2)) := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    by_cases h : x ≤ 2
    · interval_cases x <;> decide
    rw [show 2*1=0+2 by rfl,two_steps,step]
    have e (k : ℤ) (hk : 0 < k) : cell rule129 0 k = false := by simp [cell]; omega
    have f (k : ℤ) (hk : 0 < k) : cell xorRule 0 k = false := by simp [cell]; omega
    simp (disch := omega) only [e,f]
    rfl
  | succ n hn ih =>
    have s := symmetric rule129 (by decide) (2*n)
    rw [show 2*(n+1)=2*n+2 by omega,two_steps,step]
    by_cases h : x ≤ 1
    · interval_cases x <;> norm_num only
      all_goals simp (disch := omega) only [s,ih,mid]
      all_goals norm_num only
      all_goals rw [mid n hn]
      all_goals try rw [symmetric xorRule (by decide) n 1]
      all_goals cases cell xorRule n 1 <;> cases cell xorRule n 2 <;> rfl
    have t : ∀ a b d, twice rule129 (!a) (!b) (!b) (!d) (!d) = !(a != d) ∧
        twice rule129 (!a) (!a) (!b) (!b) (!d) = !(a != d) := by decide
    simp (disch := omega) only [ih]
    rw [show (x-2+1)/2=(x+1)/2-1 by omega,show (x+2+1)/2=(x+1)/2+1 by omega]
    by_cases h : x%2=0
    · rw [show (x-1+1)/2=(x+1)/2 by omega,show (x+1+1)/2=(x+1)/2+1 by omega]
      exact (t _ _ _).1
    · rw [show (x-1+1)/2=(x+1)/2-1 by omega,show (x+1+1)/2=(x+1)/2 by omega]
      exact (t _ _ _).2

-- Both sequences obey the same even/odd test.
private theorem both (n : ℕ) (hn : 1 ≤ n) :
    (cell xorRule n 1 = true ↔ ∃ k : ℕ,n+1=2^k) ∧
    (cell rule129 n 0 = false ↔ ∃ k : ℕ,n+1=2^k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · subst n
      have hp : ∃ k : ℕ,1+1=(2:ℕ)^k := ⟨1,rfl⟩
      simp only [hp,iff_true]; decide
    obtain ⟨m,rfl|rfl⟩ := Nat.even_or_odd' n
    · have no : ¬∃ k : ℕ, 2*m+1=2^k := by
        rintro ⟨k,hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k => rw [pow_succ] at hk; omega
      rw [scale,pairs m (by omega) 0 (by omega)]
      norm_num [no,mid m (by omega)]
    · have power : (∃ k : ℕ,2*m+1+1=2^k) ↔ ∃ k : ℕ,m+1=2^k := by
        constructor
        · rintro ⟨k,hk⟩
          cases k with
          | zero => simp at hk
          | succ k => exact ⟨k,by rw [pow_succ] at hk; omega⟩
        · rintro ⟨k,hk⟩
          exact ⟨k+1,by rw [pow_succ]; omega⟩
      have h0 : cell rule129 (2*m) 0 = true := by
        rw [pairs m (by omega) _ le_rfl,show ((0:ℤ)+1)/2=0 by decide,mid m (by omega)]; rfl
      have h1 : cell rule129 (2*m) 1 = !cell xorRule m 1 := pairs m (by omega) 1 (by decide)
      have e : cell rule129 (2*m+1) 0 = rule129 (cell rule129 (2*m) (-1)) (cell rule129 (2*m) 0) (cell rule129 (2*m) 1) := rfl
      have neg : cell rule129 (2*m) (-1) = cell rule129 (2*m) 1 := symmetric rule129 (by decide) _ 1
      rw [power,← (ih m (by omega) (by omega)).1,e,neg,h0,h1,step,scale,scale]
      norm_num only
      rw [mid m (by omega)]
      cases cell xorRule m 1 <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a267442.main := fun n h => (both n h).2
