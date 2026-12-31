import OMAStatements.S_oeis_a284028

namespace OMA.S_oeis_a284028

-- Along one axis there is one nearer and one farther neighbor, except at
-- coordinate zero, where both neighbors are farther.
private theorem neighborPair (v : ℕ → Bool) (x : ℤ) (k : ℕ) :
    (v ((x - 1).natAbs + k)).toNat + (v ((x + 1).natAbs + k)).toNat =
      if x = 0 then 2 * (v (x.natAbs + k + 1)).toNat
      else (v (x.natAbs + k - 1)).toNat + (v (x.natAbs + k + 1)).toNat := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [if_neg (ne_of_lt h), show (x - 1).natAbs + k = x.natAbs + k + 1 by omega,
      show (x + 1).natAbs + k = x.natAbs + k - 1 by omega, Nat.add_comm]
  · simp [Nat.add_comm 1 k, two_mul]
  · rw [if_neg (ne_of_gt h), show (x - 1).natAbs + k = x.natAbs + k - 1 by omega,
      show (x + 1).natAbs + k = x.natAbs + k + 1 by omega]

private theorem state_radial (rule : ℕ) (v : ℕ → ℕ → Bool)
    (init : ∀ d, v 0 d = decide (d = 0))
    (origin : ∀ t, Nat.testBit rule ((v t 0).toNat + 2 * (4 * (v t 1).toNat)) = v (t + 1) 0)
    (step : ∀ t d, 1 ≤ d →
      (Nat.testBit rule ((v t d).toNat + 2 * ((v t (d - 1)).toNat + 3 * (v t (d + 1)).toNat)) =
        v (t + 1) d) ∧ (2 ≤ d →
      Nat.testBit rule ((v t d).toNat + 2 * (2 * (v t (d - 1)).toNat + 2 * (v t (d + 1)).toNat)) =
        v (t + 1) d)) :
    ∀ t x y, state rule t x y = v t (x.natAbs + y.natAbs) := by
  intro t
  induction t with
  | zero =>
    intro x y
    rw [init]
    change decide (x = 0 ∧ y = 0) = decide (x.natAbs + y.natAbs = 0)
    simp
  | succ t ih =>
    intro x y
    show Nat.testBit rule _ = _
    rw [ih, ih, ih, ih, ih]
    have xPair := neighborPair (v t) x y.natAbs
    have yPair := neighborPair (v t) y x.natAbs
    rw [Nat.add_comm (y - 1).natAbs x.natAbs, Nat.add_comm (y + 1).natAbs x.natAbs,
      Nat.add_comm y.natAbs x.natAbs] at yPair
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · simp only [if_pos hx, if_pos hy] at xPair yPair
      have hd : x.natAbs + y.natAbs = 0 := by omega
      rw [hd] at xPair yPair ⊢
      simp only [Nat.zero_add] at xPair yPair
      rw [← origin t]
      congr 1
      omega
    · simp only [if_pos hx, if_neg hy] at xPair yPair
      rw [← (step t (x.natAbs+y.natAbs) (by omega)).1]
      congr 1
      omega
    · simp only [if_neg hx, if_pos hy] at xPair yPair
      rw [← (step t (x.natAbs+y.natAbs) (by omega)).1]
      congr 1
      omega
    · simp only [if_neg hx, if_neg hy] at xPair yPair
      rw [← (step t (x.natAbs+y.natAbs) (by omega)).2 (by omega)]
      congr 1
      omega

-- Rule 771 depends only on whether both neighboring shells agree.
def f : ℕ → ℕ → Bool
  | 0,d => decide (d=0)
  | n+1,d => if d=0 then true else f n (d-1) == f n (d+1)

lemma pattern (t : ℕ) : ∀ x y, state 771 t x y = f t (x.natAbs+y.natAbs) := by
  apply state_radial 771 f (fun _ => rfl)
  · intro n
    rw [f.eq_2 0 n,if_pos rfl]
    cases f n 0 <;> cases f n 1 <;> rfl
  · intro n d hd
    rw [f.eq_2 d n,if_neg (by omega)]
    cases f n d <;> cases f n (d-1) <;> cases f n (d+1) <;> exact ⟨rfl,fun _ => rfl⟩

lemma dark (n d : ℕ) (h : f (n+1) d = false) : d ≤ n+1 ∧ d%2=(n+1)%2 := by
  induction n generalizing d with
  | zero =>
    by_cases e : d=1
    · omega
    simp [f] at h
    omega
  | succ n ih =>
    rw [f] at h
    split at h
    · contradiction
    cases a : f (n+1) (d-1) <;> cases b : f (n+1) (d+1) <;> simp [a,b] at h
    · have := ih _ a
      omega
    · have := ih _ b
      omega

lemma edge (n : ℕ) : f (n+1) (n+1) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : f (n+1) (n+2+1) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro h
      have := dark _ _ h
      omega
    rw [f.eq_2 _ (n+1),if_neg (by omega),h,show n+1+1-1=n+1 by omega,ih]
    rfl

-- Inside the cone, Rule 790 agrees with Rule 771 one step later.
def g (t d : ℕ) := if d ≤ t+1 then f (t+1) d else false

lemma outside (t d : ℕ) (h : t < d) : g t d = false := by
  by_cases e : d=t+1
  · simp [g,e,edge]
  simp [g,show ¬d ≤ t+1 by omega]

lemma boundary (t : ℕ) : g t t = true := by
  simp only [g, Nat.le_succ, ↓reduceIte]
  apply Bool.eq_true_of_not_eq_false
  intro h
  have := dark _ _ h
  omega

lemma other (t : ℕ) : ∀ x y, state 790 t x y = g t (x.natAbs+y.natAbs) := by
  apply state_radial 790 g
  · intro d
    by_cases e : d=0
    · subst d; rfl
    rw [outside _ _ (by omega),decide_eq_false e]
  · intro n
    have z (i : ℕ) : g i 0 = true := by simp [g,f]
    rw [z,z]
    cases g n 1 <;> rfl
  · intro n d hd
    by_cases b : n+1<d
    · rw [outside n _ (by omega),outside n _ (by omega),outside n _ (by omega),
        outside (n+1) _ b]
      exact ⟨rfl,fun _ => rfl⟩
    by_cases e : d=n+1
    · subst d
      rw [outside n _ (by omega),show n+1-1=n by omega,boundary,outside n _ (by omega),boundary]
      exact ⟨rfl,fun _ => rfl⟩
    simp only [g,if_pos (show d ≤ n+1 by omega),if_pos (show d-1 ≤ n+1 by omega),
      if_pos (show d+1 ≤ n+1 by omega),if_pos (show d ≤ n+1+1 by omega)]
    rw [f.eq_2 d (n+1),if_neg (by omega)]
    cases a : f (n+1) d
    · have z (j : ℕ) (hj : j%2≠d%2) : f (n+1) j = true := by
        apply Bool.eq_true_of_not_eq_false
        intro h
        have := dark _ _ h
        have := dark _ _ a
        omega
      rw [z (d-1) (by omega),z (d+1) (by omega)]
      exact ⟨rfl,fun _ => rfl⟩
    · cases f (n+1) (d-1) <;> cases f (n+1) (d+1) <;> exact ⟨rfl,fun _ => rfl⟩

theorem conjecture (n : ℕ) : a n = A283906 (n+1) := by
  simp only [a,A283906,pattern,other,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_zero,add_zero]
  rw [Finset.sum_range_succ _ (n+1),edge,if_neg (by decide),add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [g,if_pos hk.le]

end OMA.S_oeis_a284028

theorem OMA.solution : type_of% @OMA.S_oeis_a284028.main :=
  OMA.S_oeis_a284028.conjecture
