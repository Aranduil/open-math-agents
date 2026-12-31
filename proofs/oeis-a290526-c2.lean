import OMAStatements.S_oeis_a290526_c2

open OMA.S_oeis_a290526_c2
open PowerSeries

private def mag (x : ℤ) : ℤ := if 0 ≤ x then x else -x
private def rad (x y : ℤ) : ℤ := mag x + mag y

private lemma distances (x y : ℤ) :
    0 ≤ rad x y ∧
    rad x y - 1 ≤ rad (x-1) y ∧ rad x y - 1 ≤ rad (x+1) y ∧
    rad x y - 1 ≤ rad x (y-1) ∧ rad x y - 1 ≤ rad x (y+1) ∧
    ((rad (x-1) y ≤ rad x y - 1) ∨ (rad (x+1) y ≤ rad x y - 1) ∨
      (rad x (y-1) ≤ rad x y - 1) ∨ (rad x (y+1) ≤ rad x y - 1) ∨
      rad (x-1) y ≤ 1) := by
  unfold rad mag
  split_ifs <;> omega

private lemma parity (x y : ℤ) : rad x y % 2 = (x+y) % 2 := by
  unfold rad mag
  split_ifs <;> omega

private lemma update (g : ℤ → ℤ → Bool) (x y : ℤ)
    (h : g x y = true ∨
      (g (x-1) y = true ∧ g (x+1) y = true ∧ g x (y-1) = true ∧ g x (y+1) = true)) :
    step g x y = (g (x-1) y && g (x+1) y && g x (y-1) && g x (y+1)) := by
  unfold step
  generalize g x y = c at *
  generalize g (x-1) y = l at *
  generalize g (x+1) y = r at *
  generalize g x (y-1) = d at *
  generalize g x (y+1) = u at *
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> first | rfl | simp_all

private lemma outside (n : ℕ) (hn : 1 ≤ n) (x y : ℤ) (h : (n : ℤ) < rad x y) :
    state n x y = true := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    obtain ⟨_, hl, hr, hd, hu, _⟩ := distances x y
    cases n with
    | zero =>
      have hz (p q : ℤ) (hh : 0 < rad p q) : state 0 p q = false := by
        simp only [state, decide_eq_false_iff_not]
        rintro ⟨rfl, rfl⟩
        simp [rad, mag] at hh
      change step (state 0) x y = true
      simp [step, hz x y (by omega), hz (x-1) y (by omega), hz (x+1) y (by omega),
        hz x (y-1) (by omega), hz x (y+1) (by omega)]
    | succ n =>
      change step (state (n+1)) x y = true
      have hc := ih (by omega) x y (by omega)
      rw [update _ _ _ (Or.inl hc), ih (by omega) (x-1) y (by omega),
        ih (by omega) (x+1) y (by omega), ih (by omega) x (y-1) (by omega),
        ih (by omega) x (y+1) (by omega)]
      rfl

private lemma picture (n : ℕ) (hn : 3 ≤ n) (x y : ℤ) :
    state n x y = decide ((n : ℤ) < rad x y ∨ rad x y % 2 ≠ (n : ℤ) % 2) := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    by_cases ho : (n+1 : ℕ) < rad x y
    · rw [outside (n+1) (by omega) x y (by omega)]
      simp [show (n : ℤ)+1 < rad x y by omega]
    by_cases hb : n = 2
    · subst n
      have hx : -3 ≤ x ∧ x ≤ 3 := by
        unfold rad mag at ho
        split_ifs at ho <;> omega
      have hy : -3 ≤ y ∧ y ≤ 3 := by
        unfold rad mag at ho
        split_ifs at ho <;> omega
      obtain ⟨hxl, hxu⟩ := hx
      obtain ⟨hyl, hyu⟩ := hy
      interval_cases x <;> interval_cases y <;> decide
    have h3 : 3 ≤ n := by omega
    obtain ⟨_, hl, hr, hd, hu, hi⟩ := distances x y
    have pc := parity x y
    have pl := parity (x-1) y
    have pr := parity (x+1) y
    have pd := parity x (y-1)
    have pu := parity x (y+1)
    change step (state n) x y =
      decide ((n : ℤ)+1 < rad x y ∨ rad x y % 2 ≠ ((n : ℤ)+1) % 2)
    by_cases hp : rad x y % 2 = (n : ℤ) % 2
    · have allOn (p q : ℤ) (h : rad p q % 2 ≠ (n : ℤ) % 2) :
          state n p q = true := by simp [ih h3, h]
      have hall := And.intro (allOn (x-1) y (by omega))
        (And.intro (allOn (x+1) y (by omega))
          (And.intro (allOn x (y-1) (by omega)) (allOn x (y+1) (by omega))))
      rw [update _ _ _ (Or.inr hall)]
      simp [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2,
        show rad x y % 2 ≠ ((n : ℤ)+1) % 2 by omega]
    · have hc : state n x y = true := by simp [ih h3, hp]
      have off (p q : ℤ) (ha : rad p q ≤ (n : ℤ)) (hb : rad p q % 2 = (n : ℤ) % 2) :
          state n p q = false := by simp [ih h3, not_lt.mpr ha, hb]
      rw [update _ _ _ (Or.inl hc)]
      have hf : rad x y % 2 = ((n : ℤ)+1) % 2 := by omega
      simp only [not_lt.mpr (show rad x y ≤ (n : ℤ)+1 by omega), hf, not_true_eq_false, or_self,
        decide_false]
      rcases hi with h | h | h | h | h
      · simp [off (x-1) y (by omega) (by omega)]
      · simp [off (x+1) y (by omega) (by omega)]
      · simp [off x (y-1) (by omega) (by omega)]
      · simp [off x (y+1) (by omega) (by omega)]
      · simp [off (x-1) y (by omega) (by omega)]

private lemma geom (m : ℕ) : 9 * (∑ i ∈ Finset.range m, (10 : ℤ)^i) = 10^m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma value (n : ℕ) (hn : 3 ≤ n) :
    9 * (a n : ℤ) = 10 ^ (if n % 2 = 0 then n/2 else n+1) - 1 := by
  unfold a
  push_cast
  rw [← Finset.sum_range_reflect]
  have hsum : ∀ j ∈ Finset.range (n+1),
      ((state n ((n+1-1-j : ℕ) : ℤ) ((n+1-1-j : ℕ) : ℤ)).toNat : ℤ) *
        10 ^ (n-(n+1-1-j)) =
        if j < (if n % 2 = 0 then n/2 else n+1) then (10 : ℤ)^j else 0 := by
    intro j hj
    have hjn := Finset.mem_range.mp hj
    rw [picture n hn]
    have hm (k : ℕ) : rad (k : ℤ) (k : ℤ) = 2 * (k : ℤ) := by simp [rad, mag]; omega
    rw [hm, show n-(n+1-1-j) = j by omega]
    split_ifs with hp h
    all_goals simp_all <;> omega
  rw [Finset.sum_congr rfl hsum]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range (n+1)).filter (fun j => j < (if n % 2 = 0 then n/2 else n+1)) =
      Finset.range (if n % 2 = 0 then n/2 else n+1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> omega
  rw [hfilter, geom]

private lemma recurrence (n : ℕ) (hn : 8 ≤ n) :
    (a n : ℤ) = a (n-1) + 110*a (n-2) - 110*a (n-3) - 1000*a (n-4) + 1000*a (n-5) := by
  have h (k : ℕ) (hk : 5 ≤ k) :
      9*(a k : ℤ) + 1 = (if k % 2 = 0 then 10 else 100) * (9*(a (k-2) : ℤ) + 1) := by
    rw [value k (by omega), value (k-2) (by omega)]
    have hp : (k-2) % 2 = k % 2 := by omega
    rw [hp]
    split_ifs with hp
    · rw [show k/2 = (k-2)/2 + 1 by omega, pow_succ]; ring
    · rw [show k+1 = ((k-2)+1)+2 by omega, pow_add]; norm_num; ring
  have h0 := h n (by omega)
  have h1 := h (n-1) (by omega)
  have h2 := h (n-2) (by omega)
  have h3 := h (n-3) (by omega)
  simp only [show n-1-2 = n-3 by omega, show n-2-2 = n-4 by omega,
    show n-3-2 = n-5 by omega] at h1 h2 h3
  by_cases hp : n % 2 = 0
  all_goals
    have hp1 : (n-1)%2 = (n-3)%2 := by omega
    have hp2 : (n-2)%2 = n%2 := by omega
    rw [hp2] at h2
    rw [← hp1] at h3
    have hh : (n-1)%2 = 0 ↔ ¬ n%2 = 0 := by omega
    simp [hp, hh] at h0 h1 h2 h3
    linarith

private lemma shifted (f : PowerSeries ℤ) (k n : ℕ) :
    coeff n (f * X^k) = if k ≤ n then coeff (n-k) f else 0 := by
  exact coeff_mul_X_pow' f k n

theorem OMA.solution : type_of% @OMA.S_oeis_a290526_c2.main := by
  constructor
  · let f : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
    change f * _ = _
    have hpoly : f * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2)) =
        f - 1*(f*X^1) - 110*(f*X^2) + 110*(f*X^3) + 1000*(f*X^4) - 1000*(f*X^5) := by ring
    rw [hpoly]
    ext n
    simp only [map_add, map_sub, one_mul, ← map_ofNat (C : ℤ →+* PowerSeries ℤ),
      coeff_C_mul, coeff_one, shifted, PowerSeries.coeff_mk, f]
    by_cases hn : 8 ≤ n
    · simp [show n ≠ 0 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega,
        show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega,
        show ¬ 2 = n by omega, show ¬ 3 = n by omega, show ¬ 4 = n by omega,
        show ¬ 6 = n by omega, show ¬ 7 = n by omega,
        show ¬ n = 2 by omega, show ¬ n = 3 by omega, show ¬ n = 4 by omega,
        show ¬ n = 6 by omega, show ¬ n = 7 by omega, coeff_X_pow]
      linarith [recurrence n hn]
    · have h0 : (a 0 : ℤ) = 1 := by decide
      have h1 : (a 1 : ℤ) = 1 := by decide
      have h2 : (a 2 : ℤ) = 101 := by decide
      have h3 := value 3 (by decide)
      have h4 := value 4 (by decide)
      have h5 := value 5 (by decide)
      have h6 := value 6 (by decide)
      have h7 := value 7 (by decide)
      have hn' : n ≤ 7 := by omega
      norm_num at h3 h4 h5 h6 h7
      interval_cases n <;> norm_num [h0, h1, h2, coeff_X_pow] <;> linarith
  · exact fun n hn => recurrence n hn
