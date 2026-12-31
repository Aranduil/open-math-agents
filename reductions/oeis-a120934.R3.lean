import OMAStatements.S_oeis_a120934

-- Reduction oeis-a120934.R3 of A120934: Least prime p such that [p, p + log p] contains n primes.
-- Splits the unconditional proof into two independent major theorems:
--   H1: Unconditional Bombieri-Vinogradov theorem (for all theta < 1/2) and Prime Number Theorem
--       with O(N / (log N)^2) error term.
--   H2: Maynard-Tao bounded prime gaps for arbitrarily many primes (conditional on BV and PNT).
-- Source credit for the Lean 4 proofs of H1 and H2:
--   - https://github.com/nil-commits/maynardlean4 (Apache-2.0; RHDirect + MaynardDock + AxiomMath/PrimeGapsLib)
--   - https://github.com/AxiomMath/PrimeGapsLib (Apache-2.0)

namespace OMA.R_oeis_a120934_R3

open OMA.S_oeis_a120934

/-- H1: Unconditional Bombieri-Vinogradov theorem (level < 1/2) and Prime Number Theorem. -/
def H1 : Prop :=
  (∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊,
      ⨆ a : (ZMod q)ˣ,
        |((({p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧ (p : ℝ) ≤ x}.ncard : ℕ) : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ) / Nat.totient q)| ≤
        c * x / Real.log x ^ A) ∧
  (∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀,
    |(Nat.primeCounting N : ℝ) - N / Real.log N| ≤ C * N / Real.log N ^ 2)

/-- H2: Maynard-Tao bounded prime gaps for arbitrarily many primes, given BV and PNT. -/
def H2 : Prop :=
  (∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊,
      ⨆ a : (ZMod q)ˣ,
        |((({p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧ (p : ℝ) ≤ x}.ncard : ℕ) : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ) / Nat.totient q)| ≤
        c * x / Real.log x ^ A) →
  (∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀,
    |(Nat.primeCounting N : ℝ) - N / Real.log N| ≤ C * N / Real.log N ^ 2) →
  ∀ m : ℕ, ∃ L : ℕ, {n : ℕ | m ≤ ((Finset.Icc n (n + L)).filter Nat.Prime).card}.Infinite

lemma prime_nth (k : ℕ) : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k

lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma floor_log_mono {a b : ℕ} (h : a ≤ b) :
    Nat.floor (Real.log (a : ℝ)) ≤ Nat.floor (Real.log (b : ℝ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact Nat.floor_le_floor (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h))

/-- Moving from `p_k` to `p_{k+1}` loses at most one prime (`p_k` itself) from the window. -/
lemma window_step (k : ℕ) :
    primesInLogInterval (Nat.nth Nat.Prime k) ≤
      primesInLogInterval (Nat.nth Nat.Prime (k + 1)) + 1 := by
  unfold primesInLogInterval
  set p := Nat.nth Nat.Prime k
  set q := Nat.nth Nat.Prime (k + 1)
  have hpq : p < q := nth_prime_strictMono (Nat.lt_succ_self k)
  have hL : Nat.floor (Real.log (p : ℝ)) ≤ Nat.floor (Real.log (q : ℝ)) := floor_log_mono hpq.le
  set S := (Finset.Icc p (p + Nat.floor (Real.log (p : ℝ)))).filter Nat.Prime
  set T := (Finset.Icc q (q + Nat.floor (Real.log (q : ℝ)))).filter Nat.Prime
  have hsub : S.erase p ⊆ T := by
    intro r hr
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨hrne, ⟨hpr, hrhi⟩, hrp⟩ := hr
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, by omega⟩, hrp⟩
    have hidx_gt : k < Nat.count Nat.Prime r := by
      have : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (Nat.count Nat.Prime r) := by
        rw [Nat.nth_count hrp]; omega
      exact nth_prime_strictMono.lt_iff_lt.mp this
    have := nth_prime_strictMono.monotone (Nat.succ_le_of_lt hidx_gt)
    rwa [Nat.nth_count hrp] at this
  have hcard : S.card - 1 ≤ (S.erase p).card := Finset.pred_card_le_card_erase
  have hle := Finset.card_le_card hsub
  omega

/-- If the window at `p_k` has more than `n` primes, then `p_{k + n}` lies inside the window. -/
lemma window_gap (k n : ℕ) (h : n < primesInLogInterval (Nat.nth Nat.Prime k)) :
    Nat.nth Nat.Prime (k + n) ≤
      Nat.nth Nat.Prime k + Nat.floor (Real.log (Nat.nth Nat.Prime k : ℝ)) := by
  unfold primesInLogInterval at h
  set p := Nat.nth Nat.Prime k
  set L := Nat.floor (Real.log (p : ℝ))
  set S := (Finset.Icc p (p + L)).filter Nat.Prime
  by_contra hlt
  push_neg at hlt
  have hsub : S ⊆ (Finset.Ico k (k + n)).image (Nat.nth Nat.Prime) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hpr, hrhi⟩, hrp⟩ := hr
    rw [Finset.mem_image]
    refine ⟨Nat.count Nat.Prime r, Finset.mem_Ico.mpr ⟨?_, ?_⟩, Nat.nth_count hrp⟩
    · have : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime r) := by
        rw [Nat.nth_count hrp]; exact hpr
      exact nth_prime_strictMono.le_iff_le.mp this
    · have : Nat.nth Nat.Prime (Nat.count Nat.Prime r) < Nat.nth Nat.Prime (k + n) := by
        rw [Nat.nth_count hrp]; omega
      exact nth_prime_strictMono.lt_iff_lt.mp this
  have hc1 := Finset.card_le_card hsub
  have hc2 : ((Finset.Ico k (k + n)).image (Nat.nth Nat.Prime)).card ≤ (Finset.Ico k (k + n)).card :=
    Finset.card_image_le
  rw [Nat.card_Ico, show k + n - k = n by omega] at hc2
  omega

/-- Discrete intermediate value theorem for sequences that drop by at most 1 per step. -/
lemma discrete_ivt (n a b : ℕ) (hab : a ≤ b)
    (ha : n ≤ primesInLogInterval (Nat.nth Nat.Prime a))
    (hb : primesInLogInterval (Nat.nth Nat.Prime b) ≤ n) :
    ∃ k : ℕ, primesInLogInterval (Nat.nth Nat.Prime k) = n := by
  classical
  have hex : ∃ j : ℕ, primesInLogInterval (Nat.nth Nat.Prime (a + j)) ≤ n :=
    ⟨b - a, by rwa [show a + (b - a) = b by omega]⟩
  set j := Nat.find hex
  have hj : primesInLogInterval (Nat.nth Nat.Prime (a + j)) ≤ n := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · refine ⟨a, ?_⟩
    have : primesInLogInterval (Nat.nth Nat.Prime (a + 0)) ≤ n := h0 ▸ hj
    simp at this
    omega
  · have hprev : ¬ primesInLogInterval (Nat.nth Nat.Prime (a + (j - 1))) ≤ n :=
      Nat.find_min hex (by omega)
    have hs := window_step (a + (j - 1))
    rw [show a + (j - 1) + 1 = a + j by omega] at hs
    exact ⟨a + j, by omega⟩

/-- From `H1.2`, eventually `π(x) * log x ≤ (3/2) * x`. -/
lemma chebyshev_upper_of_pnt
    (hpnt : ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀,
      |(Nat.primeCounting N : ℝ) - N / Real.log N| ≤ C * N / Real.log N ^ 2) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → (Nat.primeCounting x : ℝ) * Real.log x ≤ 3 / 2 * x := by
  obtain ⟨C, N₀, hC⟩ := hpnt
  refine ⟨max (max N₀ 3) (Nat.ceil (Real.exp (2 * |C| + 1)) + 1), fun x hx => ?_⟩
  have hxN0 : N₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx3 : 3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxexp : (Nat.ceil (Real.exp (2 * |C| + 1)) + 1 : ℕ) ≤ x := le_trans (le_max_right _ _) hx
  have hxr : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hexp_le : Real.exp (2 * |C| + 1) ≤ (x : ℝ) := by
    have h1 : Real.exp (2 * |C| + 1) ≤ (Nat.ceil (Real.exp (2 * |C| + 1)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (2 * |C| + 1)) : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hlog_ge : 2 * |C| + 1 ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith [abs_nonneg C]
  have hbd := hC x hxN0
  have hsub : (Nat.primeCounting x : ℝ) - (x : ℝ) / Real.log (x : ℝ) ≤
      |C| * (x : ℝ) / Real.log (x : ℝ) ^ 2 := by
    have h1 := (abs_le.mp hbd).2
    have h2 : C * (x : ℝ) / Real.log (x : ℝ) ^ 2 ≤ |C| * (x : ℝ) / Real.log (x : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hxr.le) (sq_nonneg _)
    linarith
  have hmul : ((Nat.primeCounting x : ℝ) - (x : ℝ) / Real.log (x : ℝ)) * Real.log (x : ℝ) ≤
      (|C| * (x : ℝ) / Real.log (x : ℝ) ^ 2) * Real.log (x : ℝ) :=
    mul_le_mul_of_nonneg_right hsub hlog_pos.le
  have hlhs : ((Nat.primeCounting x : ℝ) - (x : ℝ) / Real.log (x : ℝ)) * Real.log (x : ℝ) =
      (Nat.primeCounting x : ℝ) * Real.log (x : ℝ) - (x : ℝ) := by
    field_simp [hlog_pos.ne']
  have hrhs : (|C| * (x : ℝ) / Real.log (x : ℝ) ^ 2) * Real.log (x : ℝ) =
      (|C| / Real.log (x : ℝ)) * (x : ℝ) := by
    field_simp [hlog_pos.ne']
  have hfrac : |C| / Real.log (x : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrhs2 : (|C| / Real.log (x : ℝ)) * (x : ℝ) ≤ (1 / 2) * (x : ℝ) :=
    mul_le_mul_of_nonneg_right hfrac hxr.le
  linarith

/-- From infinitely many `L`-windows with `≥ m` primes, some prime `p` has `≥ m` primes in `[p, p + log p]`. -/
lemma exists_prime_ge_of_inf_windows (m L : ℕ) (hm : 1 ≤ m)
    (hInf : {n : ℕ | m ≤ ((Finset.Icc n (n + L)).filter Nat.Prime).card}.Infinite) :
    ∃ p : ℕ, Nat.Prime p ∧ m ≤ primesInLogInterval p := by
  obtain ⟨n, hn_mem, hn_gt⟩ := hInf.exists_gt (Nat.ceil (Real.exp (L : ℝ)) + 1)
  have hcard : m ≤ ((Finset.Icc n (n + L)).filter Nat.Prime).card := hn_mem
  set T := (Finset.Icc n (n + L)).filter Nat.Prime
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  set p := T.min' hTne
  have hp_mem : p ∈ T := Finset.min'_mem T hTne
  rw [Finset.mem_filter, Finset.mem_Icc] at hp_mem
  obtain ⟨⟨hnp, hpnL⟩, hp_prime⟩ := hp_mem
  have hexp_le : Real.exp (L : ℝ) ≤ (p : ℝ) := by
    have h1 : Real.exp (L : ℝ) ≤ (Nat.ceil (Real.exp (L : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (L : ℝ)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hL_le_log : (L : ℝ) ≤ Real.log (p : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hL_le_floor : L ≤ Nat.floor (Real.log (p : ℝ)) := Nat.le_floor hL_le_log
  refine ⟨p, hp_prime, le_trans hcard ?_⟩
  unfold primesInLogInterval
  apply Finset.card_le_card
  intro q hq
  have hpq : p ≤ q := Finset.min'_le T q hq
  rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
  exact ⟨⟨hpq, by omega⟩, hq.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120934.main := by
  intro h1 h2 n hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨2, Nat.prime_two, ?_⟩
    unfold primesInLogInterval
    have hfl : Nat.floor (Real.log ((2 : ℕ) : ℝ)) = 0 := by
      rw [Nat.floor_eq_zero]
      push_cast
      have := Real.log_two_lt_d9
      linarith
    rw [hfl]
    decide
  obtain ⟨L, hInf⟩ := h2 h1.1 h1.2 n
  obtain ⟨p, hp, hcp⟩ := exists_prime_ge_of_inf_windows n L hn hInf
  set a := Nat.count Nat.Prime p
  have hpa : Nat.nth Nat.Prime a = p := Nat.nth_count hp
  have hlater : ∃ b, a ≤ b ∧ primesInLogInterval (Nat.nth Nat.Prime b) ≤ n := by
    by_contra hcon
    push_neg at hcon
    have hgap : ∀ k, a ≤ k →
        Nat.nth Nat.Prime (k + n) ≤
          Nat.nth Nat.Prime k + Nat.floor (Real.log (Nat.nth Nat.Prime k : ℝ)) :=
      fun k hk => window_gap k n (hcon k hk)
    have hiter : ∀ j : ℕ,
        (Nat.nth Nat.Prime (a + j * n) : ℝ) ≤
          Nat.nth Nat.Prime a + j * Real.log (Nat.nth Nat.Prime (a + j * n)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hg := hgap (a + j * n) (by omega)
        rw [show a + j * n + n = a + (j + 1) * n by ring] at hg
        have hmono : Nat.nth Nat.Prime (a + j * n) ≤ Nat.nth Nat.Prime (a + (j + 1) * n) :=
          nth_prime_strictMono.monotone (by nlinarith)
        have hlog1 : Real.log (Nat.nth Nat.Prime (a + j * n)) ≤
            Real.log (Nat.nth Nat.Prime (a + (j + 1) * n)) :=
          Real.log_le_log (by exact_mod_cast (prime_nth _).pos) (by exact_mod_cast hmono)
        have hfl : (Nat.floor (Real.log (Nat.nth Nat.Prime (a + j * n) : ℝ)) : ℝ) ≤
            Real.log (Nat.nth Nat.Prime (a + j * n)) :=
          Nat.floor_le (Real.log_nonneg (by exact_mod_cast (prime_nth _).one_lt.le))
        have hg' : (Nat.nth Nat.Prime (a + (j + 1) * n) : ℝ) ≤
            Nat.nth Nat.Prime (a + j * n) +
              (Nat.floor (Real.log (Nat.nth Nat.Prime (a + j * n) : ℝ)) : ℝ) := by
          exact_mod_cast hg
        have hlogpos : 0 ≤ Real.log (Nat.nth Nat.Prime (a + (j + 1) * n)) :=
          Real.log_nonneg (by exact_mod_cast (prime_nth _).one_lt.le)
        push_cast
        nlinarith
    obtain ⟨X, hX⟩ := chebyshev_upper_of_pnt h1.2
    set j := X + 4 * Nat.nth Nat.Prime a + 1
    set x := Nat.nth Nat.Prime (a + j * n)
    have hxj : a + j * n ≤ x := nth_prime_strictMono.id_le (a + j * n)
    have hjx : j ≤ x := by nlinarith
    have hX' := hX x (by omega)
    have hpc : Nat.primeCounting x = a + j * n + 1 := by
      simp only [x]
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting',
        Nat.primeCounting'_nth_eq, if_pos (prime_nth _)]
    rw [hpc] at hX'
    have hit := hiter j
    have hlogpos : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (prime_nth _).one_lt.le)
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hxr : (j : ℝ) ≤ x := by exact_mod_cast hjx
    push_cast at hX' hit
    have h3 : (j : ℝ) * n * Real.log x ≤ 3 / 2 * x := by nlinarith
    have h4 : (n : ℝ) * (x - Nat.nth Nat.Prime a) ≤ (j : ℝ) * n * Real.log x := by nlinarith
    have h5 : (4 : ℝ) * Nat.nth Nat.Prime a + 1 ≤ j := by
      simp only [j]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) X]
    nlinarith
  obtain ⟨b, hab, hb⟩ := hlater
  obtain ⟨k, hk⟩ := discrete_ivt n a b hab (hpa ▸ hcp) hb
  exact ⟨Nat.nth Nat.Prime k, prime_nth k, hk⟩

end OMA.R_oeis_a120934_R3
