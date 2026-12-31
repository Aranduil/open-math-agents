import OMAStatements.S_oeis_a349948

open OMA.S_oeis_a349948 Polynomial

private noncomputable def tr (n : ℕ) : ℤ := (Chebyshev.C ℤ (n : ℤ)).eval 4

private lemma tm : ∀ n, terms n ≤ terms (n + 1)
  | 0 => by decide
  | n + 1 => by have := tm n; change terms (n + 1) ≤ 4 * terms (n + 1) + 8 - terms n; omega

private lemma ts (n : ℕ) : tr (n + 2) = 4 * tr (n + 1) - tr n := by simp [tr, Chebyshev.C_add_two]

private lemma tt : ∀ n, (terms n : ℤ) = tr (n + 1) - 4
  | 0 => by norm_num [terms, tr]
  | 1 => by have h := ts 0; norm_num [tr, terms] at h ⊢; omega
  | n + 2 => by
    have := tm n; change ((4 * terms (n + 1) + 8 - terms n : ℕ) : ℤ) = tr (n + 3) - 4
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, tt n, tt (n + 1),
      show n + 3 = (n + 1) + 2 from rfl, ts (n + 1)]
    push_cast; ring

private lemma rs {k : ℕ} (hk : 0 < k) (d j r : ℕ) (hj : d ∣ a (k ^ j)) :
    d ∣ a (k ^ (j + r)) ↔ d ∣ a (k ^ r) := by
  have at_ : ∀ {n}, 0 < n → (a n : ℤ) = tr n - 4 := fun hn => by rw [a, tt, Nat.sub_add_cancel hn]
  have os : (a (k ^ j) : ℤ) ∣ (a (k ^ (j + r)) : ℤ) - a (k ^ r) := by
    rw [at_ (pow_pos hk _), at_ (pow_pos hk _), at_ (pow_pos hk _), pow_add, mul_comm (k ^ j),
      show tr (k ^ r * k ^ j) = (Chebyshev.C ℤ (k ^ r : ℕ)).eval (tr (k ^ j)) by simp [tr, Chebyshev.C_mul, eval_comp]]
    change tr (k ^ j) - 4 ∣ (Chebyshev.C ℤ (k ^ r : ℕ)).eval (tr (k ^ j)) - 4 - ((Chebyshev.C ℤ (k ^ r : ℕ)).eval 4 - 4)
    rw [sub_sub_sub_cancel_right]; exact sub_dvd_eval_sub _ _ _
  exact_mod_cast (Int.modEq_iff_dvd.mpr ((by exact_mod_cast hj : (d : ℤ) ∣ a (k ^ j)).trans os)).dvd_iff.symm

private lemma rg {k : ℕ} (hk : 0 < k) (d m n : ℕ) (hm : d ∣ a (k ^ m)) (hn : d ∣ a (k ^ n)) :
    d ∣ a (k ^ Nat.gcd m n) := by
  by_cases hz : m = 0
  · simpa [hz] using hn
  by_cases hz' : n = 0
  · simpa [hz'] using hm
  by_cases h : m ≤ n
  · rw [← Nat.gcd_sub_self_right h]
    exact rg hk d m (n - m) hm ((rs hk d m (n - m) hm).mp (by rwa [Nat.add_sub_of_le h]))
  · rw [← Nat.gcd_sub_self_left (by omega : n ≤ m)]
    exact rg hk d (m - n) n ((rs hk d n (m - n) hn).mp (by rwa [Nat.add_sub_of_le (by omega)])) hn
termination_by m + n
decreasing_by all_goals omega

theorem OMA.solution : type_of% @OMA.S_oeis_a349948.main := fun k hk m n _ _ => by
  have rm : ∀ d j, d ∣ a (k ^ j) → ∀ r, d ∣ a (k ^ (j * r)) := fun d j hj r => by
    induction r with
    | zero => simp [a, terms]
    | succ r ih => rw [Nat.mul_succ, Nat.add_comm]; exact (rs hk d j (j * r) hj).mpr ih
  refine Nat.dvd_antisymm (rg hk _ m n (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)) (Nat.dvd_gcd ?_ ?_)
  · obtain ⟨r, hr⟩ := Nat.gcd_dvd_left m n; simpa only [← hr] using rm _ (Nat.gcd m n) dvd_rfl r
  · obtain ⟨r, hr⟩ := Nat.gcd_dvd_right m n; simpa only [← hr] using rm _ (Nat.gcd m n) dvd_rfl r
