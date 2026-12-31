import OMAStatements.S_oeis_a162180

/-!
# Infinite returns via excursions above a recurrent floor

The modulus cannot jump over a common multiple of all the divisors in a
bounded block. The direction at the hitting time, or two steps before it,
forces a divisor above the cap. Thus every block of L+4 values contains a
value above B whenever L is a positive common multiple of 1,...,B.

It remains to exclude escape to infinity and to prove descent below a
recurrent level d > 1 after sufficiently high first-return excursions from d.
The adjacent-divisor existence and uniqueness lemmas below are from the upstream R1.
-/

namespace OMA.R_oeis_a162180_R2
open OMA.S_oeis_a162180


/-- An increasing walk in steps dividing both the departure modulus and the
target cannot skip the target. -/
private theorem hits {m a : ℕ → ℕ} (step : ∀ i, m (i+1) = m i + a i)
    (divides : ∀ i, a i ∣ m i) (u T : ℕ) (start : m u ≤ T) (v : ℕ)
    (finish : T ≤ m (u+v)) (eligible : ∀ i, u ≤ i → i < u+v → a i ∣ T) :
    ∃ j, u ≤ j ∧ j ≤ u+v ∧ m j = T := by
  induction v with
  | zero => exact ⟨u, le_rfl, by omega, by simpa using le_antisymm start finish⟩
  | succ v ih =>
    by_cases h : T ≤ m (u+v)
    · obtain ⟨j,hj,hv,hm⟩ := ih h (fun i lo hi => eligible i lo (by omega))
      exact ⟨j,hj,by omega,hm⟩
    · have hd := Nat.dvd_sub (eligible (u+v) (by omega) (by omega)) (divides (u+v))
      have hl := Nat.le_of_dvd (show 0 < T-m (u+v) by omega) hd
      have hs := step (u+v)
      rw [Nat.add_assoc] at hs
      exact ⟨u+(v+1),by omega,le_rfl,by omega⟩

/-- For any common multiple L of the positive integers up to B, every
L+4 consecutive values of the alternating walk include a value above B. -/
theorem bounded_gap {m a : ℕ → ℕ} (step : ∀ i, m (i+1) = m i + a i)
    (direction : ∀ i, DivisorStep i (m (i+1)) (a i) (a (i+1)))
    (pos : ∀ i, 0 < a i) (divides : ∀ i, a i ∣ m i)
    (N B L : ℕ) (hL : 0 < L) (common : ∀ d, 0 < d → d ≤ B → d ∣ L) :
    ∃ j, N ≤ j ∧ j ≤ N+L+3 ∧ B < a j := by
  by_contra! bound
  let u := N+2
  let T := L * (m u / L + 1)
  have eqn := Nat.mod_add_div (m u) L
  have rem := Nat.mod_lt (m u) hL
  have lower : m u ≤ T := by dsimp [T]; rw [Nat.mul_add_one]; omega
  have upper : T ≤ m u + L := by dsimp [T]; rw [Nat.mul_add_one]; omega
  have grows (k : ℕ) : m u+k ≤ m (u+k) := by
    induction k with
    | zero => simp
    | succ k ih => have hs := step (u+k); have hp := pos (u+k); rw [Nat.add_assoc] at hs; omega
  have allowed (i : ℕ) (lo : N ≤ i) (hi : i ≤ N+L+3) : a i ∣ T :=
    dvd_trans (common _ (pos _) (bound _ lo hi)) (dvd_mul_right _ _)
  obtain ⟨j,hlo,hhi,hj⟩ := hits step divides u T lower L (upper.trans (grows L))
    (fun i lo hi => allowed i (by dsimp [u] at *; omega) (by dsimp [u] at *; omega))
  obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by dsimp [u] at *; omega⟩
  dsimp [u] at hlo hhi
  by_cases he : (i+2)%2 = 0
  · have h := direction (i+2)
    rw [DivisorStep, if_pos he] at h
    have hT := allowed (i+2+1) (by omega) (by omega)
    rw [← hj] at hT
    have hd := Nat.dvd_sub h.2.1 hT
    rw [step (i+2), Nat.add_sub_cancel_left] at hd
    exact (not_le_of_gt h.2.2.1) (Nat.le_of_dvd (pos _) hd)
  · have h := direction i
    rw [DivisorStep, if_neg (show i%2 ≠ 0 by omega)] at h
    have hT := allowed i (by omega) (by omega)
    rw [← hj] at hT
    have hd := Nat.dvd_sub hT h.2.1
    rw [step (i+1), Nat.add_sub_cancel_left] at hd
    exact (not_le_of_gt h.2.2.1) (Nat.le_of_dvd (pos _) hd)

private theorem up {m d : ℕ} (hd : d ∣ m) (hm : d < m) :
    ∃ e, AdjacentDivisors m d e := by
  classical
  have hex : ∃ e, d < e ∧ e ∣ m := ⟨m, hm, dvd_rfl⟩
  obtain ⟨hlt, hdiv⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hd, hdiv, hlt, ?_⟩
  rintro ⟨z, hz, hz1, hz2⟩
  exact Nat.find_min hex hz2 ⟨hz1, hz⟩

private theorem down {m d : ℕ} (hd : d ∣ m) (hd' : 1 < d) :
    ∃ e, 0 < e ∧ AdjacentDivisors m e d := by
  classical
  let P := fun e : ℕ => e < d ∧ e ∣ m
  have hP : P 1 := ⟨hd', one_dvd _⟩
  have hbound := Nat.le_findGreatest (P := P) (show 1 ≤ d by omega) hP
  obtain ⟨hlt, hdiv⟩ := Nat.findGreatest_spec (P := P) (show 1 ≤ d by omega) hP
  refine ⟨Nat.findGreatest P d, by omega, hdiv, hd, hlt, ?_⟩
  rintro ⟨z, hz, hz1, hz2⟩
  exact (not_le_of_gt hz1) (Nat.le_findGreatest (P := P) hz2.le ⟨hz2, hz⟩)

private theorem step_unique {n m d e f : ℕ} (he : DivisorStep n m d e)
    (hf : DivisorStep n m d f) : e = f := by
  by_cases hn : n % 2 = 0
  · simp only [DivisorStep, if_pos hn] at he hf
    rcases lt_trichotomy e f with h | h | h
    · exact (hf.2.2.2 ⟨e, he.2.1, he.2.2.1, h⟩).elim
    · exact h
    · exact (he.2.2.2 ⟨f, hf.2.1, hf.2.2.1, h⟩).elim
  · simp only [DivisorStep, if_neg hn] at he hf
    rcases lt_trichotomy e f with h | h | h
    · exact (he.2.2.2 ⟨f, hf.1, h, hf.2.2.1⟩).elim
    · exact h
    · exact (hf.2.2.2 ⟨e, he.1, h, he.2.2.1⟩).elim

private theorem walk_facts {m a : ℕ → ℕ} (h : (m 0 = 1 ∧ a 0 = 1 ∧ ∀ n, m n < m (n+1) ∧
    DivisorStep n (m (n+1)) (a n) (a (n+1)) ∧
    ∀ k, m n < k → k < m (n+1) → ¬ ∃ e, DivisorStep n k (a n) e)) :
    (∀ i, m (i+1) = m i + a i) ∧ (∀ i, 0 < a i) ∧ (∀ i, a i ∣ m i) := by
  have modpos (i : ℕ) : 0 < m i := by
    cases i with
    | zero => simp [h.1]
    | succ i => exact lt_of_le_of_lt (Nat.zero_le _) (h.2.2 i).1
  have divides (i : ℕ) : a i ∣ m i := by
    cases i with
    | zero => simp [h.2.1]
    | succ i =>
      have hs := (h.2.2 i).2.1
      unfold DivisorStep at hs
      split at hs
      · exact hs.2.1
      · exact hs.1
  have pos (i : ℕ) : 0 < a i := Nat.pos_of_dvd_of_pos (divides i) (modpos i)
  refine ⟨?_,pos,divides⟩
  intro i
  obtain ⟨inc,hs,least⟩ := h.2.2 i
  have hd : a i ∣ m i + a i := dvd_add (divides i) dvd_rfl
  have first : ∃ e, DivisorStep i (m i + a i) (a i) e := by
    by_cases he : i%2 = 0
    · simpa [DivisorStep,he] using up hd (by have := modpos i; omega)
    · rw [DivisorStep, if_neg he] at hs
      obtain ⟨e,_,he'⟩ := down hd (by have := hs.2.2.1; have := pos (i+1); omega)
      exact ⟨e,by simpa [DivisorStep,he] using he'⟩
  have hle : m (i+1) ≤ m i + a i := by
    by_contra! hlt
    exact least _ (by have := pos i; omega) hlt first
  have hd' : a i ∣ m (i+1) := by
    unfold DivisorStep at hs
    split at hs
    · exact hs.1
    · exact hs.2.1
  have := Nat.le_of_dvd (show 0 < m (i+1) - m i by omega) (Nat.dvd_sub hd' (divides i))
  omega

/-- The walk visits some finite set of values arbitrarily late. -/
def H1 : Prop := ∃ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧ ∀ n, m n < m (n+1) ∧
    DivisorStep n (m (n+1)) (a n) (a (n+1)) ∧
    ∀ k, m n < k → k < m (n+1) → ¬ ∃ e, DivisorStep n k (a n) e) ∧ ∃ b : ℕ, ∀ N, ∃ j, N ≤ j ∧ a j ≤ b

/-- For each level above 1, sufficiently high excursions strictly above it
between consecutive visits are followed by a descent below the level. -/
def H2 : Prop := ∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧ ∀ n, m n < m (n+1) ∧
    DivisorStep n (m (n+1)) (a n) (a (n+1)) ∧
    ∀ k, m n < k → k < m (n+1) → ¬ ∃ e, DivisorStep n k (a n) e) → ∀ d : ℕ, 1 < d → ∃ B : ℕ,
  ∀ l j r : ℕ, l < j → j < r → a l = d → a r = d →
    (∀ i, l < i → i < r → d < a i) → B < a j → ∃ k, r ≤ k ∧ a k < d

private theorem next_excursion {a : ℕ → ℕ} {N d B : ℕ}
    (floorVal : ∀ i, N ≤ i → d ≤ a i)
    (often : ∀ u, ∃ i, u ≤ i ∧ a i = d)
    (high : ∀ u, ∃ i, u ≤ i ∧ max B d < a i) :
    ∃ l j r, N ≤ l ∧ l < j ∧ j < r ∧ a l = d ∧ a r = d ∧
      (∀ i, l < i → i < r → d < a i) ∧ B < a j := by
  classical
  obtain ⟨s,hs,hsd⟩ := often N
  obtain ⟨j,hj,hpeak⟩ := high s
  let l := Nat.findGreatest (fun i => a i = d) j
  have hls : s ≤ l := Nat.le_findGreatest (P := fun i => a i = d) hj hsd
  have hld : a l = d := Nat.findGreatest_spec (P := fun i => a i = d) hj hsd
  have hlj : l ≤ j := Nat.findGreatest_le _
  have dj : d < a j := lt_of_le_of_lt (le_max_right _ _) hpeak
  have ex : ∃ i, j < i ∧ a i = d := by
    obtain ⟨i,hi,hd⟩ := often (j+1)
    exact ⟨i,by omega,hd⟩
  obtain ⟨hjr,hrd⟩ := Nat.find_spec ex
  refine ⟨l,j,Nat.find ex,by omega,?_,hjr,hld,hrd,?_,lt_of_le_of_lt (le_max_left _ _) hpeak⟩
  · exact lt_of_le_of_ne hlj (fun H => by rw [← H,hld] at dj; omega)
  · intro i hli hir
    have hi := floorVal i (by omega)
    by_contra! hle
    have hid : a i = d := by omega
    by_cases hij : i ≤ j
    · have hbound : i ≤ l := Nat.le_findGreatest (P := fun i => a i = d) hij hid
      omega
    · exact Nat.find_min ex hir ⟨by omega,hid⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a162180.main := by
  classical
  rintro ⟨m,a,h,hb⟩ descent
  obtain ⟨step,pos,divides⟩ := walk_facts h
  let P := fun b : ℕ => ∀ N, ∃ j, N ≤ j ∧ a j ≤ b
  have ex : ∃ b, P b := hb
  let d := Nat.find ex
  have low : P d := Nat.find_spec ex
  have dpos : 0 < d := by
    obtain ⟨j,_,hj⟩ := low 0
    exact lt_of_lt_of_le (pos j) hj
  have fail : ¬ P (d-1) := Nat.find_min ex (by change d-1 < d; omega)
  unfold P at fail
  push Not at fail
  obtain ⟨N,hN⟩ := fail
  have floorVal (i : ℕ) (hi : N ≤ i) : d ≤ a i := by have := hN i hi; omega
  have often (u : ℕ) : ∃ i, u ≤ i ∧ a i = d := by
    obtain ⟨j,hj,hle⟩ := low (max N u)
    exact ⟨j,(le_max_right _ _).trans hj,le_antisymm hle (floorVal j ((le_max_left _ _).trans hj))⟩
  have doneVal : d = 1 := by
    by_contra hd
    obtain ⟨B,drop⟩ := descent m a h d (by omega)
    have high (u : ℕ) : ∃ i, u ≤ i ∧ max B d < a i := by
      obtain ⟨j,hj,_,hi⟩ := bounded_gap step (fun i => (h.2.2 i).2.1) pos divides u
        (max B d) (max B d).factorial (Nat.factorial_pos _) (fun _ hp hle => Nat.dvd_factorial hp hle)
      exact ⟨j,hj,hi⟩
    obtain ⟨l,j,r,hl,hlj,hjr,hld,hrd,interior,hj⟩ := next_excursion floorVal often high
    obtain ⟨k,hk,hkd⟩ := drop l j r hlj hjr hld hrd interior hj
    exact (not_lt_of_ge (floorVal k (by omega))) hkd
  refine ⟨m,a,h.1,h.2.1,h.2.2,?_⟩
  intro n
  obtain ⟨j,hj,hjd⟩ := often (n+1)
  exact ⟨j,by omega,hjd.trans doneVal⟩

private theorem same_walk {m a m' a' : ℕ → ℕ} (h : (m 0 = 1 ∧ a 0 = 1 ∧ ∀ n, m n < m (n+1) ∧
    DivisorStep n (m (n+1)) (a n) (a (n+1)) ∧
    ∀ k, m n < k → k < m (n+1) → ¬ ∃ e, DivisorStep n k (a n) e)) (h' : (m' 0 = 1 ∧ a' 0 = 1 ∧ ∀ n, m' n < m' (n+1) ∧
    DivisorStep n (m' (n+1)) (a' n) (a' (n+1)) ∧
    ∀ k, m' n < k → k < m' (n+1) → ¬ ∃ e, DivisorStep n k (a' n) e)) :
    ∀ i, m i = m' i ∧ a i = a' i := by
  have step := (walk_facts h).1
  have step' := (walk_facts h').1
  intro i
  induction i with
  | zero => exact ⟨h.1.trans h'.1.symm,h.2.1.trans h'.2.1.symm⟩
  | succ i ih =>
    obtain ⟨hm,ha⟩ := ih
    have hn : m (i+1) = m' (i+1) := by rw [step,step',hm,ha]
    exact ⟨hn,step_unique (hn ▸ ha ▸ (h.2.2 i).2.1) (h'.2.2 i).2.1⟩

theorem converse (root : type_of% @OMA.S_oeis_a162180.main) : H1 ∧ H2 := by
  obtain ⟨m,a,hm,ha,hs,returns⟩ := root
  have h : (m 0 = 1 ∧ a 0 = 1 ∧ ∀ n, m n < m (n+1) ∧
    DivisorStep n (m (n+1)) (a n) (a (n+1)) ∧
    ∀ k, m n < k → k < m (n+1) → ¬ ∃ e, DivisorStep n k (a n) e) := ⟨hm,ha,hs⟩
  constructor
  · refine ⟨m,a,h,1,?_⟩
    intro n
    obtain ⟨j,hj,hv⟩ := returns n
    exact ⟨j,hj.le,hv.le⟩
  · intro m' a' h' d hd
    refine ⟨0,?_⟩
    intro l j r _ _ _ _ _ _
    obtain ⟨k,hk,hval⟩ := returns r
    exact ⟨k,hk.le,by rw [← (same_walk h h' k).2,hval]; exact hd⟩

end OMA.R_oeis_a162180_R2
