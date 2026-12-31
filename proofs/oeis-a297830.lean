import OMAStatements.S_oeis_a297830

theorem OMA.solution : type_of% @OMA.S_oeis_a297830.main := by
  rintro a b ⟨a0, a1, b0, -, hrec, ha, hb, hc⟩
  have recurrence (k : ℕ) (hk : 0 < k) :
      (a (k + 1) : ℤ) = 2 * b k - b (k - 1) + 2 * (k + 1) := by
    simpa [a0, a1, show k + 1 - 2 = k - 1 by omega] using hrec (k + 1) (by omega)
  have bLower (k : ℕ) : k + 3 ≤ b k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have : b k < b (k + 1) := hb (Nat.lt_succ_self k)
      omega
  have aLower (k : ℕ) (hk : 0 < k) : 3 * k + 6 ≤ a (k + 1) := by
    have := recurrence k hk
    have := bLower k
    have : b (k - 1) < b k := hb (by omega)
    omega
  -- Between consecutive terms of a, every integer belongs to b.
  have inB {j x : ℕ} (hl : a j < x) (hu : x < a (j + 1)) : x ∈ Set.range b := by
    apply (hc x (by omega)).2
    rintro ⟨i, rfl⟩
    exact (not_lt_of_ge (ha.monotone (Nat.succ_le_of_lt (ha.lt_iff_lt.mp hl)))) hu
  have nextLe {n x : ℕ} (hx : x ∈ Set.range b) (hlt : b n < x) : b (n + 1) ≤ x := by
    obtain ⟨i, rfl⟩ := hx
    exact hb.monotone (Nat.succ_le_of_lt (hb.lt_iff_lt.mp hlt))
  -- The rank j is the last index of a term below b n.
  -- A gap of two occurs only when b skips the next term of a.
  have ranks (n : ℕ) : ∃ j, 1 ≤ j ∧ b n = n + j + 2 ∧
      a j < b n ∧ b n < a (j + 1) ∧ b n ≤ b (n - 1) + 2 ∧
      (j = 1 → b n ≤ b (n - 1) + 1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have h2 : 9 ≤ a (1 + 1) := aLower 1 (by omega)
        exact ⟨1, by omega, by omega, by omega, by omega, by simp, fun _ => by simp⟩
      | succ n =>
        simp only [Nat.add_sub_cancel]
        obtain ⟨j, hj, hrank, hleft, hright, -, -⟩ := ih n (by omega)
        have hinc : b n < b (n + 1) := hb (Nat.lt_succ_self n)
        by_cases hskip : b n + 1 = a (j + 1)
        -- If b skips a (j + 1), the earlier gap at j forces a gap in a of at least two.
        · have hjn : j < n + 1 := by have := aLower j (by omega); omega
          obtain ⟨_, -, -, -, -, hgap, -⟩ := ih j hjn
          have hgrow : a (j + 1) + 2 ≤ a (j + 1 + 1) := by
            have hjrec := recurrence j (by omega)
            have hnextrec := recurrence (j + 1) (by omega)
            rw [show j + 1 - 1 = j by omega] at hnextrec
            have : b j < b (j + 1) := hb (Nat.lt_succ_self j)
            omega
          have hnext := nextLe (inB (j := j + 1) (x := b n + 2) (by omega) (by omega))
            (n := n) (by omega)
          have hne : b (n + 1) ≠ b n + 1 := by
            intro heq
            exact (hc _ (by omega)).1 ⟨n + 1, rfl⟩ ⟨j + 1, by omega⟩
          exact ⟨j + 1, by omega, by omega, by omega, by omega, by omega, fun _ => by omega⟩
        · have hnext := nextLe (inB (j := j) (x := b n + 1) (by omega) (by omega))
            (n := n) (by omega)
          exact ⟨j, hj, by omega, by omega, by omega, by omega, fun _ => by omega⟩
  let q : ℝ := Real.sqrt 2 - 1
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hq : 0 < q := by dsimp [q]; nlinarith
  have hq1 : q < 1 := by dsimp [q]; nlinarith
  have hqInv : q * (2 + q) = 1 := by dsimp [q]; nlinarith
  -- The bounds on a j and a (j + 1) constrain j through the rank identity.
  -- Multiplication by q converts the factor 2 + q into 1.
  have bounds (n : ℕ) : 2 ≤ n → 0 < (a n : ℝ) - (3 + q) * n ∧
      (a n : ℝ) - (3 + q) * n < 3 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      obtain ⟨j, hj, hrank, hleft, hright, hgap, hfirst⟩ := ranks (n - 1)
      have hstep := recurrence (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at hstep
      have hinc : b (n - 1 - 1) < b (n - 1) := hb (by omega)
      let e := b (n - 1) - b (n - 1 - 1) - 1
      have he : e ≤ 1 := by dsimp [e]; omega
      have he0 (h : j = 1) : e = 0 := by have := hfirst h; dsimp [e]; omega
      have hvalue : (a n : ℝ) = 3 * n + j + 2 + e := by
        exact_mod_cast (show a n = 3 * n + j + 2 + e by dsimp [e]; omega)
      have hjn (hj2 : 2 ≤ j) : j + 1 < n := by
        have hl := aLower (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at hl
        omega
      have heR : (e : ℝ) ≤ 1 := by exact_mod_cast he
      rw [hvalue]
      constructor
      · by_cases hj' : j + 1 < n
        · have hu := (ih (j + 1) hj' (by omega)).2
          push_cast at hu
          have hcount : (n : ℝ) + j + 2 ≤ a (j + 1) := by
            exact_mod_cast (show n + j + 2 ≤ a (j + 1) by omega)
          have hj' : (n : ℝ) < (2 + q) * (j + 2) := by linarith
          have hscaled := mul_lt_mul_of_pos_left hj' hq
          rw [← mul_assoc, hqInv, one_mul] at hscaled
          have : (0 : ℝ) ≤ e := by positivity
          linarith
        · have hj1 : j = 1 := by by_contra h; exact hj' (hjn (by omega))
          have hn2 : n = 2 := by omega
          rw [hj1, hn2, he0 hj1]
          push_cast
          linarith
      · by_cases hj2 : 2 ≤ j
        · have hl := (ih j (by have := hjn hj2; omega) hj2).1
          have hcount : (a j : ℝ) ≤ (n : ℝ) + j := by
            exact_mod_cast (show a j ≤ n + j by omega)
          have hj' : (2 + q) * j < n := by linarith
          have hscaled := mul_lt_mul_of_pos_left hj' hq
          rw [← mul_assoc, hqInv, one_mul] at hscaled
          linarith
        · have hj1 : j = 1 := by omega
          have : 0 < q * (n : ℝ) := mul_pos hq (by positivity)
          rw [hj1, he0 hj1]
          push_cast
          linarith
  intro n hn
  by_cases hn2 : 2 ≤ n
  · have := (bounds n hn2).2
    dsimp [q] at this
    linarith
  · have : n = 1 := by omega
    rw [this, a1]
    push_cast
    nlinarith
