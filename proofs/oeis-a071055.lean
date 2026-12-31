import OMAStatements.S_oeis_a071055

namespace OMA.P_oeis_a071055

open OMA.S_oeis_a071055

def B (t : ℕ) (i : ℤ) : Bool :=
  decide (0 ≤ i + t ∧ (i + t) % 2 = 0 ∧ t.choose ((i + t) / 2).toNat % 2 = 1)

lemma B_of {t : ℕ} {i : ℤ} (h0 : 0 ≤ i + t := by omega) (h1 : (i + t) % 2 = 0 := by omega) :
    B t i = decide (t.choose ((i + t) / 2).toNat % 2 = 1) := by
  simp only [B, h0, h1, true_and]

lemma B_f {t : ℕ} {i : ℤ} (h : i + t < 0 ∨ (i + t) % 2 ≠ 0 := by omega) : B t i = false := by
  simp only [B, decide_eq_false_iff_not]; omega

lemma B_succ (t : ℕ) (i : ℤ) : B (t + 1) i = xor (B t (i - 1)) (B t (i + 1)) := by
  by_cases h0 : i + t + 1 < 0
  · rw [B_f, B_f, B_f]; rfl
  by_cases h1 : (i + t + 1) % 2 = 0
  · by_cases h2 : i + t + 1 = 0
    · rw [B_of, B_f (i := i - 1), B_of (i := i + 1),
        show ((i + ↑(t + 1)) / 2).toNat = 0 by omega,
        show ((i + 1 + t) / 2).toNat = 0 by omega]; simp
    · set k := ((i - 1 + t) / 2).toNat
      rw [B_of, B_of (i := i - 1),
        B_of (i := i + 1),
        show ((i + ↑(t + 1)) / 2).toNat = k + 1 by omega,
        show ((i - 1 + t) / 2).toNat = k from rfl,
        show ((i + 1 + t) / 2).toNat = k + 1 by omega, Nat.choose_succ_succ']
      rcases Nat.mod_two_eq_zero_or_one (t.choose k) with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one (t.choose (k + 1)) with hb | hb <;>
        simp [Nat.add_mod, ha, hb]
  · rw [B_f, B_f, B_f]; rfl

lemma B_edge (t : ℕ) : B t t = true ∧ B t (-t) = true :=
  ⟨by rw [B_of, show ((t + t : ℤ) / 2).toNat = t by omega]; simp,
   by rw [B_of]; simp⟩

def S (t : ℕ) (i : ℤ) : Bool :=
  decide (-(t : ℤ) ≤ i ∧ i ≤ t) && (decide ((i + t) % 2 = 0) || !B (t + 1) i)

lemma S_out {t : ℕ} {i : ℤ} (h : i < -t ∨ t < i := by omega) : S t i = false := by
  simp only [S, show ¬ (-(t : ℤ) ≤ i ∧ i ≤ t) by omega, decide_false, Bool.false_and]

lemma state_eq (t : ℕ) (i : ℤ) : state t i = S t i := by
  induction t generalizing i with
  | zero => by_cases hi : i = 0 <;> simp [state, S, hi]; omega
  | succ t ih =>
    rw [state, ih, ih, ih]
    by_cases hp : (i + t) % 2 = 0
    · by_cases hi : -(t : ℤ) ≤ i ∧ i ≤ t
      · have hs : ∀ j, (j = i - 1 ∨ j = i + 1) → S t j = !B (t + 1) j := by
          intro j hj
          by_cases h : -(t : ℤ) ≤ j ∧ j ≤ t
          · simp only [S, h, and_self, decide_true, Bool.true_and,
              show (j + t) % 2 ≠ 0 by omega, decide_false, Bool.false_or]
          · rcases (show j = ↑(t + 1) ∨ j = -↑(t + 1) by omega) with rfl | rfl
            · rw [S_out, (B_edge (t + 1)).1]; rfl
            · rw [S_out, (B_edge (t + 1)).2]; rfl
        rw [hs _ (Or.inl rfl), hs _ (Or.inr rfl)]
        simp only [S, hi, hp, and_self, decide_true, Bool.true_or, Bool.and_true,
          show (i + ↑(t + 1)) % 2 ≠ 0 by omega, decide_false, Bool.false_or,
          show -(↑(t + 1) : ℤ) ≤ i ∧ i ≤ ↑(t + 1) by omega, B_succ (t + 1)]
        cases B (t + 1) (i - 1) <;> cases B (t + 1) (i + 1) <;> decide
      · rw [S_out, S_out, S_out, S_out]; rfl
    · by_cases hi : -(↑(t + 1) : ℤ) ≤ i ∧ i ≤ ↑(t + 1)
      · rw [show S (t + 1) i = true by simp only [S, hi, and_self, decide_true,
          show (i + ↑(t + 1)) % 2 = 0 by omega, Bool.true_or, Bool.and_true]]
        have he : ∀ j : ℤ, (j + t) % 2 = 0 → S t j = decide (-(t : ℤ) ≤ j ∧ j ≤ t) := by
          intro j hj; simp only [S, hj, decide_true, Bool.true_or, Bool.and_true]
        rw [he (i - 1) (by omega), he (i + 1) (by omega)]
        by_cases h1 : -(t : ℤ) ≤ i - 1 ∧ i - 1 ≤ t <;> by_cases h2 : -(t : ℤ) ≤ i + 1 ∧ i + 1 ≤ t
        · rw [decide_eq_true h1, decide_eq_true h2]; cases S t i <;> decide
        · rw [decide_eq_true h1, decide_eq_false h2, S_out]; rfl
        · rw [decide_eq_false h1, decide_eq_true h2, S_out]; rfl
        · omega
      · rw [S_out, S_out, S_out, S_out]; rfl

lemma luc (n k : ℕ) : n.choose k % 2 = (n % 2).choose (k % 2) * (n / 2).choose (k / 2) % 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma sum2 (m : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]; omega

def O (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k % 2

lemma O_even (t : ℕ) : O (2 * t) = O t := by
  rw [O, Finset.sum_range_succ, sum2, O, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl; intro j _
    rw [luc (2 * t) (2 * j), luc (2 * t) (2 * j + 1)]
    simp [show 2 * t / 2 = t by omega, show 2 * j / 2 = j by omega,
      show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
  · simp

lemma O_odd (t : ℕ) : O (2 * t + 1) = 2 * O t := by
  rw [O, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, sum2, O, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [luc (2 * t + 1) (2 * j), luc (2 * t + 1) (2 * j + 1)]
  simp [show (2 * t + 1) / 2 = t by omega, show (2 * t + 1) % 2 = 1 by omega,
    show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega,
    show (2 * j + 1) % 2 = 1 by omega]; omega

lemma a_eq (n : ℕ) : a n + 2 = O (n + 1) := by
  rw [a, Finset.card_filter, Finset.sum_range_succ, sum2, O, Finset.sum_range_succ,
    Finset.sum_range_succ', show state n ((2 * n : ℕ) - (n : ℤ)) = true by rw [state_eq]; simp [S]; omega]
  have hs : ∑ k ∈ Finset.range n,
      ((if state n (((2 * k : ℕ) : ℤ) - n) = false then 1 else 0) +
       (if state n (((2 * k + 1 : ℕ) : ℤ) - n) = false then 1 else 0)) =
      ∑ k ∈ Finset.range n, (n + 1).choose (k + 1) % 2 := by
    apply Finset.sum_congr rfl; intro k hk
    rw [Finset.mem_range] at hk
    rw [show state n (((2 * k : ℕ) : ℤ) - n) = true by rw [state_eq]; simp [S]; omega,
      show state n (((2 * k + 1 : ℕ) : ℤ) - n) = !B (n + 1) (2 * k + 1 - n) by rw [state_eq]; simp [S]; omega,
      B_of, show ((2 * (k : ℤ) + 1 - n + ↑(n + 1)) / 2).toNat = k + 1 by omega]
    rcases Nat.mod_two_eq_zero_or_one ((n + 1).choose (k + 1)) with h | h <;> simp [h]
  rw [hs]; simp

lemma pext_odd (x m : ℕ) : pext x (2 * m + 1) = x % 2 + 2 * pext (x / 2) m := by
  rw [pext, if_pos (by omega), show (2 * m + 1) / 2 = m by omega]

lemma pext_even (x m : ℕ) (hm : 0 < m := by omega) : pext x (2 * m) = pext (x / 2) m := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  rw [hk, pext, if_neg (by omega), show (k + 1) / 2 = m by omega]

lemma pextt (t : ℕ) : pext t t + 1 = O t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
    · rcases u with _ | u
      · simp [pext, O]
      · rw [pext_even _ _, show 2 * (u + 1) / 2 = u + 1 by omega, O_even,
          ih (u + 1) (by omega)]
    · rw [pext_odd, show (2 * u + 1) / 2 = u by omega, O_odd, ← ih u (by omega)]; omega

lemma pext_eq (n : ℕ) : pext n (n + 1) + 2 = O (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
    · rw [pext_odd, show 2 * t / 2 = t by omega, O_odd, ← pextt t]; omega
    · rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pext_even _ _,
        show (2 * t + 1) / 2 = t by omega, O_even, ih t (by omega)]

lemma b_eq (k : ℕ) (hk : 0 < k) : b k + 2 = O k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · obtain ⟨j, hj⟩ : ∃ j, 2 * t = j + 1 := ⟨2 * t - 1, by omega⟩
      rw [hj, b, if_pos (by omega), show (j + 1) / 2 = t by omega, ← hj, O_even,
        ih t (by omega) (by omega)]
    · rw [b, if_neg (by omega), show (2 * t + 1) / 2 = t by omega, O_odd]
      rcases t with _ | t
      · simp [b, O]
      · have := ih (t + 1) (by omega) (by omega)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega

end OMA.P_oeis_a071055

theorem OMA.solution : type_of% @OMA.S_oeis_a071055.main :=
  ⟨fun n => by have := OMA.P_oeis_a071055.a_eq n; have := OMA.P_oeis_a071055.b_eq (n + 1) (by omega); omega,
   fun n => by have := OMA.P_oeis_a071055.a_eq n; have := OMA.P_oeis_a071055.pext_eq n; omega⟩
