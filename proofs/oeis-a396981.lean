import OMAStatements.S_oeis_a396981

-- Source: https://oeis.org/A396981
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/30959
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387730

open OMA.S_oeis_a396981 Finset

private def T (j : ℕ) : ℕ := j * (j + 1) / 2

private lemma Ts (j : ℕ) : T (j + 1) = T j + j + 1 := by
  unfold T; rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring]; omega

private lemma Tge : ∀ K, K ≤ T K
  | 0 => le_rfl
  | k + 1 => by rw [Ts]; omega

private lemma exT (k : ℕ) : ∃ s, k ≤ s * (s + 1) / 2 :=
  ⟨2 * k, by rw [show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring, Nat.mul_div_cancel_left _ (by norm_num)]; nlinarith⟩

private lemma feq {k s : ℕ} (h1 : k ≤ T s) (h2 : ∀ t, t < s → T t < k) : f k = s :=
  le_antisymm (Nat.find_min' (exT k) h1) (le_of_not_gt fun h => (h2 _ h).not_ge (Nat.find_spec (exT k)))

private lemma fblk (s r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ s + 1) : f (T s + r) = s + 1 :=
  feq (by rw [Ts]; omega) fun t ht => by
    have : T t ≤ T s := Nat.div_le_div_right (Nat.mul_le_mul (show t ≤ s by omega) (show t + 1 ≤ s + 1 by omega))
    omega

private lemma ftri : ∀ j, f (T j) = j
  | 0 => feq le_rfl fun _ h => absurd h (Nat.not_lt_zero _)
  | j + 1 => by rw [Ts, add_assoc]; exact fblk j (j + 1) (by omega) le_rfl

private lemma decomp {K : ℕ} (hK : 1 ≤ K) : ∃ s r, 1 ≤ r ∧ r ≤ s + 1 ∧ K = T s + r := by
  have hfs : K ≤ T (f K) := Nat.find_spec (exT K)
  have hf : 1 ≤ f K := by
    by_contra h; rw [show f K = 0 by omega] at hfs; simp [T] at hfs; omega
  have : T (f K - 1) < K := Nat.lt_of_not_ge (Nat.find_min (exT K) (show f K - 1 < f K by omega))
  have hts := Ts (f K - 1); rw [Nat.sub_add_cancel hf] at hts
  exact ⟨f K - 1, K - T (f K - 1), by omega, by omega, by omega⟩

private lemma Arec (n K : ℕ) : A (n + 1) K = A (n + 1) (K - f K) + (n + f K) * A n K := by
  cases K with
  | zero => have h0 : f 0 = 0 := ftri 0; cases n <;> simp [A.eq_1, A.eq_2, h0]
  | succ k => exact A.eq_3 n k

private lemma Qstep (n : ℕ) : ∀ K, 1 ≤ K → A (n + 1) K = A (n + 1) (K - 1) + A n (K + f K) := by
  have A1 : ∀ K, A 1 K = K := fun K => by
    induction K using Nat.strong_induction_on with
    | h K ih =>
      rcases K with _ | k
      · exact A.eq_2 0
      · obtain ⟨s, r, hr1, hr2, hs⟩ := decomp (Nat.succ_pos k)
        have hf : f (k + 1) = s + 1 := by rw [← Nat.succ_eq_add_one, hs]; exact fblk s r hr1 hr2
        have := Tge s; have hA : A 1 (k + 1) = A 1 (k + 1 - f (k + 1)) + (0 + f (k + 1)) * A 0 (k + 1) := Arec 0 (k + 1)
        rw [hf, A.eq_1, ih (k + 1 - (s + 1)) (by omega)] at hA; omega
  induction n with
  | zero => intro K hK; show A 1 K = A 1 (K - 1) + A 0 (K + f K); rw [A1, A1, A.eq_1]; omega
  | succ n ihn =>
    intro K; induction K using Nat.strong_induction_on with
    | h K ihK =>
      intro hK; obtain ⟨s, r, hr1, hr2, hKsr⟩ := decomp hK; have := Tge s
      have hf : f K = s + 1 := hKsr ▸ fblk s r hr1 hr2
      have hf2 : f (K + (s + 1)) = s + 2 := by
        rw [show K + (s + 1) = T (s + 1) + r by rw [Ts]; omega]; exact fblk (s + 1) r hr1 (by omega)
      have e1 := Arec (n + 1) K; have e2 := ihn K hK; have e3 := Arec n (K + (s + 1))
      rw [hf] at e1 e2 ⊢; rw [hf2, show K + (s + 1) - (s + 2) = K - 1 by omega] at e3
      rcases Nat.lt_or_ge r 2 with hr | hr
      · have e4 := Arec (n + 1) (K - 1)
        have hf3 : f (K - 1) = s := by rw [show K - 1 = T s by omega, ftri]
        rw [hf3, show K - 1 - s = K - (s + 1) by omega] at e4; rw [e1, e2, e3, e4]; ring
      · have hs : 1 ≤ s := by omega
        have e4 := Arec (n + 1) (K - 1)
        have hf3 : f (K - 1) = s + 1 := by rw [show K - 1 = T s + (r - 1) by omega]; exact fblk s (r - 1) (by omega) (by omega)
        rw [hf3, show K - 1 - (s + 1) = K - (s + 1) - 1 by omega] at e4
        have hts := Ts (s - 1); rw [Nat.sub_add_cancel hs] at hts
        have hf4 : f (K - (s + 1)) = s := by
          have := fblk (s - 1) (r - 1) (by omega) (by omega)
          rwa [show T (s - 1) + (r - 1) = K - (s + 1) by omega, show s - 1 + 1 = s by omega] at this
        have e5 := ihK (K - (s + 1)) (by omega) (by omega)
        rw [hf4, show K - (s + 1) + s = K - 1 by omega] at e5; rw [e1, e2, e3, e4, e5]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a396981.main := by
  have tri : ∀ n s, A n (T s) = Nat.stirlingFirst (n + s) s := fun n s => by
    induction n generalizing s with
    | zero => simp [A.eq_1, Nat.stirlingFirst_self]
    | succ n ih =>
      induction s with
      | zero => simp [T, A.eq_2]
      | succ s hs =>
        rw [Arec, ftri, show T (s + 1) - (s + 1) = T s by rw [Ts]; omega, hs, ih,
          show n + 1 + (s + 1) = n + (s + 1) + 1 by omega, Nat.stirlingFirst_succ_succ, show n + 1 + s = n + (s + 1) by omega]
        ring
  have diag : ∀ n k s, k ≤ s → ∑ j ∈ Icc s (s + n), A (s + n - j) (k + T j) = A n (T s + k + 1) := fun n k s h => by
    induction n generalizing s with
    | zero => simp [A.eq_1]
    | succ n ih =>
      have hf : f (T s + k + 1) = s + 1 := by rw [add_assoc]; exact fblk s (k + 1) (by omega) (by omega)
      have tail := ih (s + 1) (by omega); rw [show s + 1 + n = s + (n + 1) by omega] at tail
      rw [show Icc s (s + (n + 1)) = insert s (Icc (s + 1) (s + (n + 1))) by ext i; simp; omega,
        sum_insert (by simp), tail, Nat.add_sub_cancel_left, Qstep n (T s + k + 1) (by omega),
        Nat.add_sub_cancel, hf, Ts, Nat.add_comm k (T s), show T s + s + 1 + k + 1 = T s + k + 1 + (s + 1) by omega]
  refine ⟨fun n k hn => ?_, fun n k => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    induction k with
    | zero => simp [A.eq_2]
    | succ k ih => rw [sum_Icc_succ_top (by omega), ← ih, Qstep m (k + 1) (by omega), Nat.add_sub_cancel]
  · by_cases h : k ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      change ∑ j ∈ Icc k (k + m), A (k + m - j) (k + T j) = _
      rw [diag m k k le_rfl, ← Ts, tri, show m + (k + 1) = k + m + 1 by omega]
    · simp [Icc_eq_empty h, Nat.stirlingFirst_eq_zero_of_lt (show n + 1 < k + 1 by omega)]
