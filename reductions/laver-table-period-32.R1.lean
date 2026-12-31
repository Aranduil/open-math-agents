import OMAStatements.S_laver_table_period_32

-- Reduction laver-table-period-32.R1 of Can the first row of a classical Laver table have least period 32? (No large cardinal axioms)
-- Credit: @para1lel
-- Proves unconditionally from the recursive tab/label/laver/firstRowPeriod definitions:
--   (1) tab stabilization and bounds,
--   (2) bottom-right shift embedding A_n -> A_{n+1} and row-2^n translation law,
--   (3) mod-2^n projection homomorphism A_{n+1} -> A_n,
--   (4) exact power-of-2 row periodicity (laver_row_structure),
--   (5) exact Period Dichotomy (firstRowPeriod (n+1) = firstRowPeriod n or 2 * firstRowPeriod n),
--   (6) monotonicity and Discrete IVT.
-- Splits exists n, firstRowPeriod n = 32 cleanly into exact equivalence:
--   H1: firstRowPeriod 9 = 16 (settled finite 512x512 computation),
--   H2: exists n >= 9, firstRowPeriod n != 16 (exact open ZFC question from MO 518290).

namespace OMA.R_laver_table_period_32_R1

open OMA.S_laver_table_period_32 (tab label laver firstRowPeriod)

def H1 : Prop :=
  firstRowPeriod 9 = 16

def H2 : Prop :=
  ∃ n : ℕ, 9 ≤ n ∧ firstRowPeriod n ≠ 16

section Helpers

private lemma tab_eq_of_gt {N k a b : ℕ} (h : N < a + (k + 1)) :
    tab N (k + 1) a b = tab N k a b := by
  conv_lhs => unfold tab
  rw [if_neg (by omega)]

private lemma tab_eq_of_ge {N k₁ k₂ a b : ℕ} (h1 : N ≤ a + k₁) (hle : k₁ ≤ k₂) :
    tab N k₂ a b = tab N k₁ a b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, tab_eq_of_gt (by omega), ih]

private lemma tab_row_N (N k b : ℕ) : tab N k N b = b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tab_eq_of_gt (by omega), ih]

private lemma tab_bounds_any_b (N : ℕ) :
    ∀ k a b : ℕ, 1 ≤ a → a < N → N ≤ a + k →
      a < tab N k a b ∧ tab N k a b ≤ N := by
  intro k
  induction k with
  | zero => intro a b ha haN hge; omega
  | succ k ih =>
    intro a b ha haN hge
    by_cases heq : a + (k + 1) = N
    · have hstep : ∀ c, a + 1 ≤ c → c ≤ N → a < tab N k c (a + 1) ∧ tab N k c (a + 1) ≤ N := by
        intro c hc1 hcN
        by_cases hc_lt : c < N
        · have h := ih c (a + 1) (by omega) hc_lt (by omega)
          exact ⟨by omega, h.2⟩
        · have hc_eq : c = N := by omega
          subst hc_eq
          rw [tab_row_N]
          exact ⟨by omega, by omega⟩
      have hiter : ∀ m : ℕ,
          a < (fun c => tab N k c (a + 1))^[m] (a + 1) ∧
          (fun c => tab N k c (a + 1))^[m] (a + 1) ≤ N := by
        intro m
        induction m with
        | zero =>
          simp only [Function.iterate_zero_apply]
          exact ⟨by omega, by omega⟩
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          exact hstep _ (by omega) ihm.2
      conv_lhs => unfold tab
      conv_rhs => unfold tab
      rw [if_pos heq]
      exact hiter (b - 1)
    · rw [tab_eq_of_gt (by omega)]
      exact ih a b ha haN (by omega)

private lemma full_row_one {N a : ℕ} (ha : 1 ≤ a) (haN : a < N) :
    tab N (N - 1) a 1 = a + 1 := by
  have h1 : tab N (N - 1) a 1 = tab N (N - a) a 1 :=
    tab_eq_of_ge (by omega) (by omega)
  rw [h1]
  have hsub : N - a = (N - a - 1) + 1 := by omega
  rw [hsub]
  conv_lhs => unfold tab
  rw [if_pos (by omega)]
  simp

private lemma full_row_succ {N a b : ℕ} (ha : 1 ≤ a) (haN : a < N) (hb : 1 ≤ b) :
    tab N (N - 1) a (b + 1) = tab N (N - 1) (tab N (N - 1) a b) (a + 1) := by
  have h1 : tab N (N - 1) a (b + 1) = tab N (N - a) a (b + 1) :=
    tab_eq_of_ge (by omega) (by omega)
  have h2 : tab N (N - 1) a b = tab N (N - a) a b :=
    tab_eq_of_ge (by omega) (by omega)
  have hsub : N - a = (N - a - 1) + 1 := by omega
  have hA : tab N (N - a) a (b + 1) =
      (fun c => tab N (N - a - 1) c (a + 1))^[b + 1 - 1] (a + 1) := by
    conv_lhs => rw [hsub]; unfold tab
    rw [if_pos (by omega)]
  have hB : tab N (N - a) a b =
      (fun c => tab N (N - a - 1) c (a + 1))^[b - 1] (a + 1) := by
    conv_lhs => rw [hsub]; unfold tab
    rw [if_pos (by omega)]
  have hb1 : b + 1 - 1 = (b - 1) + 1 := by omega
  have hbnd : a < tab N (N - a) a b ∧ tab N (N - a) a b ≤ N :=
    tab_bounds_any_b N (N - a) a b ha haN (by omega)
  rw [h1, h2, hA, hb1, Function.iterate_succ_apply', ← hB]
  exact (tab_eq_of_ge (by omega) (by omega)).symm

private lemma row_periodic_of_hit_N {N a p : ℕ} (ha : 1 ≤ a) (haN : a < N)
    (hp : 1 ≤ p) (hhit : tab N (N - 1) a p = N) :
    ∀ b : ℕ, 1 ≤ b → tab N (N - 1) a (b + p) = tab N (N - 1) a b := by
  intro b hb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction m with
  | zero =>
    rw [Nat.add_zero, Nat.add_comm 1 p, full_row_succ ha haN hp, hhit, tab_row_N, full_row_one ha haN]
  | succ m ih =>
    have h1 : 1 + (m + 1) + p = (1 + m + p) + 1 := by omega
    have h2 : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [h1, full_row_succ ha haN (by omega), ih, h2, full_row_succ ha haN (by omega)]

private lemma shift_rows {M : ℕ} (hM : 1 ≤ M)
    (hper : ∀ r b : ℕ, 1 ≤ r → r < M → 1 ≤ b → tab M (M - 1) r (b + M) = tab M (M - 1) r b) :
    ∀ r b : ℕ, 1 ≤ r → r < M → 1 ≤ b →
      tab (2 * M) (2 * M - 1) (M + r) b = M + tab M (M - 1) r b := by
  suffices h : ∀ d r : ℕ, 1 ≤ r → r + d = M → 1 ≤ d →
      ∀ b : ℕ, 1 ≤ b → tab (2 * M) (2 * M - 1) (M + r) b = M + tab M (M - 1) r b by
    intro r b hr hrM hb
    exact h (M - r) r hr (by omega) (by omega) b hb
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hr hrd hd1 b hb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
    clear hb
    induction m with
    | zero =>
      rw [Nat.add_zero, full_row_one (by omega) (by omega), full_row_one hr (by omega)]
      omega
    | succ m ihm =>
      have h1 : 1 + (m + 1) = (1 + m) + 1 := by omega
      rw [h1, full_row_succ (by omega) (by omega) (by omega), ihm,
        full_row_succ hr (by omega) (by omega)]
      have hc : r < tab M (M - 1) r (1 + m) ∧ tab M (M - 1) r (1 + m) ≤ M :=
        tab_bounds_any_b M (M - 1) r (1 + m) hr (by omega) (by omega)
      generalize tab M (M - 1) r (1 + m) = c at hc ⊢
      by_cases hcM : c < M
      · have hstep := ih (M - c) (by omega) c (by omega) (by omega) (by omega) (M + r + 1) (by omega)
        rw [show M + r + 1 = (r + 1) + M by omega] at hstep ⊢
        rw [hstep, hper c (r + 1) (by omega) hcM (by omega)]
      · have hc_eq : c = M := by omega
        rw [hc_eq, show M + M = 2 * M by omega, tab_row_N, tab_row_N]
        omega

private lemma half_row_lt {M : ℕ} (hM : 1 ≤ M)
    (hper : ∀ r b : ℕ, 1 ≤ r → r < M → 1 ≤ b → tab M (M - 1) r (b + M) = tab M (M - 1) r b) :
    ∀ b : ℕ, 1 ≤ b → b ≤ M → tab (2 * M) (2 * M - 1) M b = M + b := by
  intro b hb hbM
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction m with
  | zero =>
    rw [Nat.add_zero, full_row_one hM (by omega)]
  | succ m ihm =>
    have h1 : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [h1, full_row_succ hM (by omega) (by omega), ihm (by omega)]
    rw [shift_rows hM hper (1 + m) (M + 1) (by omega) (by omega) (by omega)]
    rw [show M + 1 = 1 + M by omega, hper (1 + m) 1 (by omega) (by omega) (le_refl 1),
      full_row_one (by omega) (by omega)]

private lemma proj_rows {M : ℕ} (hM : 1 ≤ M)
    (hper : ∀ r b : ℕ, 1 ≤ r → r < M → 1 ≤ b → tab M (M - 1) r (b + M) = tab M (M - 1) r b) :
    ∀ a b : ℕ, 1 ≤ a → a < M → 1 ≤ b →
      (if M < tab (2 * M) (2 * M - 1) a b then tab (2 * M) (2 * M - 1) a b - M
        else tab (2 * M) (2 * M - 1) a b) =
      tab M (M - 1) a b := by
  suffices h : ∀ d a : ℕ, 1 ≤ a → a + d = M → 1 ≤ d →
      ∀ b : ℕ, 1 ≤ b →
        (if M < tab (2 * M) (2 * M - 1) a b then tab (2 * M) (2 * M - 1) a b - M
          else tab (2 * M) (2 * M - 1) a b) =
        tab M (M - 1) a b by
    intro a b ha haM hb
    exact h (M - a) a ha (by omega) (by omega) b hb
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha had hd1 b hb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
    clear hb
    induction m with
    | zero =>
      rw [Nat.add_zero, full_row_one ha (by omega), full_row_one ha (by omega), if_neg (by omega)]
    | succ m ihm =>
      have h1 : 1 + (m + 1) = (1 + m) + 1 := by omega
      rw [h1, full_row_succ ha (by omega) (by omega), full_row_succ ha (by omega) (by omega)]
      have hy : a < tab (2 * M) (2 * M - 1) a (1 + m) ∧ tab (2 * M) (2 * M - 1) a (1 + m) ≤ 2 * M :=
        tab_bounds_any_b (2 * M) (2 * M - 1) a (1 + m) ha (by omega) (by omega)
      rw [← ihm]
      generalize tab (2 * M) (2 * M - 1) a (1 + m) = y at hy ⊢
      by_cases hyM : y < M
      · conv_rhs => rw [if_neg (by omega)]
        exact ih (M - y) (by omega) y (by omega) (by omega) (by omega) (a + 1) (by omega)
      · by_cases hyEqM : y = M
        · subst hyEqM
          conv_rhs => rw [if_neg (by omega)]
          rw [half_row_lt hM hper (a + 1) (by omega) (by omega), tab_row_N, if_pos (by omega)]
          omega
        · by_cases hy2M : y < 2 * M
          · conv_rhs => rw [if_pos (by omega)]
            have hy_repr : y = M + (y - M) := by omega
            have hshift := shift_rows hM hper (y - M) (a + 1) (by omega) (by omega) (by omega)
            rw [← hy_repr] at hshift
            have hbnd := tab_bounds_any_b M (M - 1) (y - M) (a + 1) (by omega) (by omega) (by omega)
            rw [hshift, if_pos (by omega)]
            omega
          · have hy_eq : y = 2 * M := by omega
            subst hy_eq
            conv_rhs => rw [if_pos (by omega), show 2 * M - M = M by omega, tab_row_N]
            rw [tab_row_N, if_neg (by omega)]

private lemma row_double_shift {M a p : ℕ} (hM : 1 ≤ M) (ha : 1 ≤ a) (haM : a < M)
    (hper : ∀ r b : ℕ, 1 ≤ r → r < M → 1 ≤ b → tab M (M - 1) r (b + M) = tab M (M - 1) r b)
    (hp : 1 ≤ p) (hhitM : tab (2 * M) (2 * M - 1) a p = M)
    (hbelow : ∀ j : ℕ, 1 ≤ j → j < p → tab M (M - 1) a j < M) :
    ∀ j : ℕ, 1 ≤ j → j ≤ p → tab (2 * M) (2 * M - 1) a (p + j) = M + tab M (M - 1) a j := by
  intro j hj hjp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction m with
  | zero =>
    rw [Nat.add_zero, full_row_succ ha (by omega) hp, hhitM,
      half_row_lt hM hper (a + 1) (by omega) (by omega), full_row_one ha haM]
  | succ m ihm =>
    have h1 : p + (1 + (m + 1)) = (p + (1 + m)) + 1 := by omega
    have h2 : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [h1, full_row_succ ha (by omega) (by omega), ihm (by omega), h2,
      full_row_succ ha haM (by omega)]
    have hc1 : a < tab M (M - 1) a (1 + m) ∧ tab M (M - 1) a (1 + m) ≤ M :=
      tab_bounds_any_b M (M - 1) a (1 + m) ha haM (by omega)
    have hcM : tab M (M - 1) a (1 + m) < M := hbelow (1 + m) (by omega) (by omega)
    exact shift_rows hM hper (tab M (M - 1) a (1 + m)) (a + 1) (by omega) hcM (by omega)

private lemma tab_per_pow_mul {N a p q : ℕ}
    (hper : ∀ b : ℕ, 1 ≤ b → tab N (N - 1) a (b + p) = tab N (N - 1) a b)
    (b : ℕ) (hb : 1 ≤ b) :
    tab N (N - 1) a (b + q * p) = tab N (N - 1) a b := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]

private lemma laver_row_structure :
    ∀ n : ℕ, ∀ a : ℕ, 1 ≤ a → a < 2 ^ n →
      ∃ k : ℕ, 2 ^ k ≤ 2 ^ n ∧
        tab (2 ^ n) (2 ^ n - 1) a (2 ^ k) = 2 ^ n ∧
        (∀ j : ℕ, 1 ≤ j → j < 2 ^ k → tab (2 ^ n) (2 ^ n - 1) a j < 2 ^ n) ∧
        (∀ b : ℕ, 1 ≤ b → tab (2 ^ n) (2 ^ n - 1) a (b + 2 ^ k) = tab (2 ^ n) (2 ^ n - 1) a b) := by
  intro n
  induction n with
  | zero =>
    intro a ha ha1
    omega
  | succ n ih =>
    have hM1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have h2M : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hperM : ∀ r b : ℕ, 1 ≤ r → r < 2 ^ n → 1 ≤ b →
        tab (2 ^ n) (2 ^ n - 1) r (b + 2 ^ n) = tab (2 ^ n) (2 ^ n - 1) r b := by
      intro r b hr hrM hb
      obtain ⟨k, hle, _, _, hper⟩ := ih r hr hrM
      have hk_le : k ≤ n := by
        by_contra hgt
        have : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        omega
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hk_le
      conv_lhs => rw [show b + 2 ^ n = b + q * 2 ^ k by rw [hq, Nat.mul_comm]]
      exact tab_per_pow_mul hper b hb
    intro a ha ha2M
    rw [h2M] at ha2M ⊢
    by_cases haM : a < 2 ^ n
    · obtain ⟨k, hle, hhitM, hbelowM, _⟩ := ih a ha haM
      have hproj := proj_rows hM1 hperM a (2 ^ k) ha haM (Nat.one_le_pow k 2 (by decide))
      rw [hhitM] at hproj
      have hbnd := tab_bounds_any_b (2 * 2 ^ n) (2 * 2 ^ n - 1) a (2 ^ k) ha (by omega) (by omega)
      have hcases : tab (2 * 2 ^ n) (2 * 2 ^ n - 1) a (2 ^ k) = 2 ^ n ∨
          tab (2 * 2 ^ n) (2 * 2 ^ n - 1) a (2 ^ k) = 2 * 2 ^ n := by
        split_ifs at hproj with hgt
        · right; omega
        · left; omega
      have hbelow_first : ∀ j : ℕ, 1 ≤ j → j < 2 ^ k → tab (2 * 2 ^ n) (2 * 2 ^ n - 1) a j < 2 * 2 ^ n := by
        intro j hj hjk
        have hpj := proj_rows hM1 hperM a j ha haM hj
        have hltM := hbelowM j hj hjk
        have hbj := tab_bounds_any_b (2 * 2 ^ n) (2 * 2 ^ n - 1) a j ha (by omega) (by omega)
        split_ifs at hpj with hgt <;> omega
      rcases hcases with hEqM | hEq2M
      · have hhit2 : tab (2 * 2 ^ n) (2 * 2 ^ n - 1) a (2 ^ (k + 1)) = 2 * 2 ^ n := by
          have hshift2 := row_double_shift hM1 ha haM hperM (Nat.one_le_pow k 2 (by decide))
            hEqM hbelowM (2 ^ k) (Nat.one_le_pow k 2 (by decide)) (le_refl _)
          rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega, hshift2, hhitM]
          omega
        refine ⟨k + 1, by rw [Nat.pow_succ]; omega, hhit2, ?_,
          row_periodic_of_hit_N ha (by omega) (Nat.one_le_pow (k + 1) 2 (by decide)) hhit2⟩
        intro j hj hjk
        by_cases hj1 : j < 2 ^ k
        · exact hbelow_first j hj hj1
        · by_cases hjEq : j = 2 ^ k
          · rw [hjEq, hEqM]; omega
          · have hshift2 := row_double_shift hM1 ha haM hperM (Nat.one_le_pow k 2 (by decide))
              hEqM hbelowM (j - 2 ^ k) (by omega) (by rw [Nat.pow_succ] at hjk; omega)
            rw [show 2 ^ k + (j - 2 ^ k) = j by omega] at hshift2
            rw [hshift2]
            have hlt := hbelowM (j - 2 ^ k) (by omega) (by rw [Nat.pow_succ] at hjk; omega)
            omega
      · exact ⟨k, by omega, hEq2M, hbelow_first,
          row_periodic_of_hit_N ha (by omega) (Nat.one_le_pow k 2 (by decide)) hEq2M⟩
    · by_cases haEqM : a = 2 ^ n
      · subst haEqM
        have hhit : tab (2 * 2 ^ n) (2 * 2 ^ n - 1) (2 ^ n) (2 ^ n) = 2 * 2 ^ n := by
          rw [half_row_lt hM1 hperM (2 ^ n) hM1 (le_refl _)]; omega
        refine ⟨n, by omega, hhit, ?_, row_periodic_of_hit_N hM1 (by omega) hM1 hhit⟩
        intro j hj hjM
        rw [half_row_lt hM1 hperM j hj (by omega)]
        omega
      · obtain ⟨k, hle, hhitM, hbelowM, hperRow⟩ := ih (a - 2 ^ n) (by omega) (by omega)
        have ha_repr : a = 2 ^ n + (a - 2 ^ n) := by omega
        refine ⟨k, by omega, ?_, ?_, ?_⟩
        · rw [ha_repr, shift_rows hM1 hperM (a - 2 ^ n) (2 ^ k) (by omega) (by omega)
            (Nat.one_le_pow k 2 (by decide)), hhitM]; omega
        · intro j hj hjk
          rw [ha_repr, shift_rows hM1 hperM (a - 2 ^ n) j (by omega) (by omega) hj]
          have := hbelowM j hj hjk; omega
        · intro b hb
          have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          rw [ha_repr, shift_rows hM1 hperM (a - 2 ^ n) (b + 2 ^ k) (by omega) (by omega) (by omega),
            shift_rows hM1 hperM (a - 2 ^ n) b (by omega) (by omega) hb, hperRow b hb]

private lemma zmod_natCast_inj_on_Icc {N x y : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N)
    (hy1 : 1 ≤ y) (hyN : y ≤ N) (heq : (x : ZMod N) = (y : ZMod N)) : x = y := by
  have hmod : x % N = y % N := (ZMod.natCast_eq_natCast_iff' x y N).mp heq
  by_cases hxEq : x = N
  · rw [hxEq, Nat.mod_self] at hmod
    by_cases hyLt : y < N
    · rw [Nat.mod_eq_of_lt hyLt] at hmod; omega
    · omega
  · have hxLt : x < N := by omega
    rw [Nat.mod_eq_of_lt hxLt] at hmod
    by_cases hyEq : y = N
    · rw [hyEq, Nat.mod_self] at hmod; omega
    · have hyLt : y < N := by omega
      rw [Nat.mod_eq_of_lt hyLt] at hmod
      exact hmod

private lemma firstRowPeriod_eq_row1_pow {n k : ℕ} (hn : 1 ≤ n)
    (hle : 2 ^ k ≤ 2 ^ n)
    (hhit : tab (2 ^ n) (2 ^ n - 1) 1 (2 ^ k) = 2 ^ n)
    (hbelow : ∀ j : ℕ, 1 ≤ j → j < 2 ^ k → tab (2 ^ n) (2 ^ n - 1) 1 j < 2 ^ n)
    (hper : ∀ b : ℕ, 1 ≤ b → tab (2 ^ n) (2 ^ n - 1) 1 (b + 2 ^ k) = tab (2 ^ n) (2 ^ n - 1) 1 b) :
    firstRowPeriod n = 2 ^ k := by
  have hN2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have : NeZero (2 ^ n) := ⟨by omega⟩
  have hlabel1 : label n (1 : ZMod (2 ^ n)) = 1 := by
    unfold label
    have h1ne : (1 : ZMod (2 ^ n)) ≠ 0 := by
      intro h
      have h1 := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_one'' (by omega : 2 ^ n ≠ 1)] at h1
      omega
    rw [if_neg h1ne, ZMod.val_one'' (by omega : 2 ^ n ≠ 1)]
  have hk_le : k ≤ n := by
    by_contra hgt
    have : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    omega
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hk_le
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have hq_eq : q = 0 := by omega
    rw [hq_eq, Nat.mul_zero] at hq
    omega
  have hperN : ∀ b : ℕ, 1 ≤ b → tab (2 ^ n) (2 ^ n - 1) 1 (b + 2 ^ n) = tab (2 ^ n) (2 ^ n - 1) 1 b := by
    intro b hb
    conv_lhs => rw [show b + 2 ^ n = b + q * 2 ^ k by rw [hq, Nat.mul_comm]]
    exact tab_per_pow_mul hper b hb
  have hhitN : tab (2 ^ n) (2 ^ n - 1) 1 (2 ^ n) = 2 ^ n := by
    have hNeq : 2 ^ n = 2 ^ k + (q - 1) * 2 ^ k := by
      rw [hq]
      cases q with
      | zero => omega
      | succ q' => rw [Nat.mul_succ, Nat.mul_comm, Nat.add_comm]; simp
    have hstep := tab_per_pow_mul (q := q - 1) hper (2 ^ k) (Nat.one_le_pow k 2 (by decide))
    rw [← hNeq, hhit] at hstep
    exact hstep
  have hlaver_val : ∀ j : ℕ, 1 ≤ j →
      tab (2 ^ n) (2 ^ n - 1) 1 (label n (j : ZMod (2 ^ n))) = tab (2 ^ n) (2 ^ n - 1) 1 j := by
    intro j hj
    unfold label
    by_cases h0 : (j : ZMod (2 ^ n)) = 0
    · rw [if_pos h0]
      obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff j (2 ^ n)).mp h0
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · simp at ht; omega
        · exact htpos
      have hjeq : j = 2 ^ n + (t - 1) * 2 ^ n := by
        rw [ht]
        cases t with
        | zero => omega
        | succ t' => rw [Nat.mul_succ, Nat.mul_comm, Nat.add_comm]; simp
      conv_rhs => rw [hjeq]
      exact (tab_per_pow_mul hperN (2 ^ n) (by omega)).symm
    · rw [if_neg h0, ZMod.val_natCast]
      have hmod_pos : 1 ≤ j % 2 ^ n := by
        by_contra hle0
        have h0' : j % 2 ^ n = 0 := by omega
        exact h0 ((ZMod.natCast_eq_zero_iff j (2 ^ n)).mpr (Nat.dvd_of_mod_eq_zero h0'))
      have hjeq : j = j % 2 ^ n + (j / 2 ^ n) * 2 ^ n := by
        have := Nat.div_add_mod j (2 ^ n); rw [Nat.mul_comm] at this; omega
      conv_rhs => rw [hjeq]
      exact (tab_per_pow_mul hperN (j % 2 ^ n) hmod_pos).symm
  have hmem_set : 2 ^ k ∈ {p : ℕ | 0 < p ∧ ∀ j : ℕ,
      laver n 1 ((j + p : ℕ) : ZMod (2 ^ n)) = laver n 1 (j : ZMod (2 ^ n))} := by
    refine ⟨Nat.one_le_pow k 2 (by decide), fun j => ?_⟩
    unfold laver
    rw [hlabel1]
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.zero_add, hlaver_val (2 ^ k) (Nat.one_le_pow k 2 (by decide)), hhit]
      unfold label
      rw [Nat.cast_zero, if_pos rfl, hhitN]
    · have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [hlaver_val (j + 2 ^ k) (by omega), hlaver_val j (by omega), hper j (by omega)]
  have hmin : ∀ p ∈ {p : ℕ | 0 < p ∧ ∀ j : ℕ,
      laver n 1 ((j + p : ℕ) : ZMod (2 ^ n)) = laver n 1 (j : ZMod (2 ^ n))}, 2 ^ k ≤ p := by
    intro p ⟨hp0, hpp⟩
    by_contra hlt
    have hp_lt : p < 2 ^ k := by omega
    have h0 := hpp 0
    unfold laver at h0
    rw [hlabel1, Nat.zero_add, hlaver_val p hp0] at h0
    have hlabel0 : label n ((0 : ℕ) : ZMod (2 ^ n)) = 2 ^ n := by unfold label; simp
    rw [hlabel0, hhitN] at h0
    have hbnd := tab_bounds_any_b (2 ^ n) (2 ^ n - 1) 1 p (le_refl 1) (by omega) (by omega)
    have heq := zmod_natCast_inj_on_Icc (by omega) hbnd.2 (by omega) (le_refl (2 ^ n)) h0
    have hltN := hbelow p hp0 hp_lt
    omega
  exact le_antisymm (Nat.sInf_le hmem_set) (le_csInf ⟨2 ^ k, hmem_set⟩ hmin)

private lemma firstRowPeriod_succ_eq_or_double (n : ℕ) :
    firstRowPeriod (n + 1) = firstRowPeriod n ∨
    firstRowPeriod (n + 1) = 2 * firstRowPeriod n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hp0 : firstRowPeriod 0 = 1 := by
      have h1 : 1 ∈ {p : ℕ | 0 < p ∧ ∀ j : ℕ,
          laver 0 1 ((j + p : ℕ) : ZMod (2 ^ 0)) = laver 0 1 (j : ZMod (2 ^ 0))} :=
        ⟨Nat.one_pos, fun _ => Subsingleton.elim (α := ZMod 1) _ _⟩
      exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun _ hp => hp.1)
    have hp1 : firstRowPeriod 1 = 1 := by
      have hhit : tab 2 1 1 1 = 2 := by decide
      have hper : ∀ b : ℕ, 1 ≤ b → tab 2 1 1 (b + 1) = tab 2 1 1 b :=
        row_periodic_of_hit_N (le_refl 1) (by decide) (le_refl 1) hhit
      exact firstRowPeriod_eq_row1_pow (n := 1) (k := 0) (le_refl 1) (by decide) hhit (fun _ _ h => by omega) hper
    left; rw [hp0, hp1]
  · have hn1 : 1 ≤ n := by omega
    have hM1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hM2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
    have h2M : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨k, hleM, hhitM, hbelowM, hperM_row1⟩ := laver_row_structure n 1 (le_refl 1) (by omega)
    have hpn : firstRowPeriod n = 2 ^ k :=
      firstRowPeriod_eq_row1_pow hn1 hleM hhitM hbelowM hperM_row1
    have hperM : ∀ r b : ℕ, 1 ≤ r → r < 2 ^ n → 1 ≤ b →
        tab (2 ^ n) (2 ^ n - 1) r (b + 2 ^ n) = tab (2 ^ n) (2 ^ n - 1) r b := by
      intro r b hr hrM hb
      obtain ⟨kr, hler, _, _, hperr⟩ := laver_row_structure n r hr hrM
      have hkr_le : kr ≤ n := by
        by_contra hgt
        have : 2 ^ (n + 1) ≤ 2 ^ kr := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        omega
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hkr_le
      conv_lhs => rw [show b + 2 ^ n = b + q * 2 ^ kr by rw [hq, Nat.mul_comm]]
      exact tab_per_pow_mul hperr b hb
    have hproj := proj_rows hM1 hperM 1 (2 ^ k) (le_refl 1) (by omega) (Nat.one_le_pow k 2 (by decide))
    rw [hhitM] at hproj
    have hbnd := tab_bounds_any_b (2 * 2 ^ n) (2 * 2 ^ n - 1) 1 (2 ^ k) (le_refl 1) (by omega) (by omega)
    have hcases : tab (2 * 2 ^ n) (2 * 2 ^ n - 1) 1 (2 ^ k) = 2 ^ n ∨
        tab (2 * 2 ^ n) (2 * 2 ^ n - 1) 1 (2 ^ k) = 2 * 2 ^ n := by
      split_ifs at hproj with hgt
      · right; omega
      · left; omega
    have hbelow_first : ∀ j : ℕ, 1 ≤ j → j < 2 ^ k → tab (2 * 2 ^ n) (2 * 2 ^ n - 1) 1 j < 2 * 2 ^ n := by
      intro j hj hjk
      have hpj := proj_rows hM1 hperM 1 j (le_refl 1) (by omega) hj
      have hltM := hbelowM j hj hjk
      have hbj := tab_bounds_any_b (2 * 2 ^ n) (2 * 2 ^ n - 1) 1 j (le_refl 1) (by omega) (by omega)
      split_ifs at hpj with hgt <;> omega
    rcases hcases with hEqM | hEq2M
    · right
      have hhit2 : tab (2 * 2 ^ n) (2 * 2 ^ n - 1) 1 (2 ^ (k + 1)) = 2 * 2 ^ n := by
        have hshift2 := row_double_shift hM1 (le_refl 1) (by omega) hperM
          (Nat.one_le_pow k 2 (by decide)) hEqM hbelowM (2 ^ k) (Nat.one_le_pow k 2 (by decide)) (le_refl _)
        rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega, hshift2, hhitM]
        omega
      have hbelow2 : ∀ j : ℕ, 1 ≤ j → j < 2 ^ (k + 1) → tab (2 * 2 ^ n) (2 * 2 ^ n - 1) 1 j < 2 * 2 ^ n := by
        intro j hj hjk
        by_cases hj1 : j < 2 ^ k
        · exact hbelow_first j hj hj1
        · by_cases hjEq : j = 2 ^ k
          · rw [hjEq, hEqM]; omega
          · have hshift2 := row_double_shift hM1 (le_refl 1) (by omega) hperM
              (Nat.one_le_pow k 2 (by decide)) hEqM hbelowM (j - 2 ^ k) (by omega)
              (by rw [Nat.pow_succ] at hjk; omega)
            rw [show 2 ^ k + (j - 2 ^ k) = j by omega] at hshift2
            rw [hshift2]
            have hlt := hbelowM (j - 2 ^ k) (by omega) (by rw [Nat.pow_succ] at hjk; omega)
            omega
      have hper2 := row_periodic_of_hit_N (le_refl 1) (by omega) (Nat.one_le_pow (k + 1) 2 (by decide)) hhit2
      have hpn1 : firstRowPeriod (n + 1) = 2 ^ (k + 1) := by
        apply firstRowPeriod_eq_row1_pow (by omega)
        · rw [h2M, Nat.pow_succ]; omega
        · rw [h2M]; exact hhit2
        · intro j hj hjk; rw [h2M]; exact hbelow2 j hj hjk
        · intro b hb; rw [h2M]; exact hper2 b hb
      rw [hpn1, hpn, Nat.pow_succ, Nat.mul_comm]
    · left
      have hper1 := row_periodic_of_hit_N (le_refl 1) (by omega) (Nat.one_le_pow k 2 (by decide)) hEq2M
      have hpn1 : firstRowPeriod (n + 1) = 2 ^ k := by
        apply firstRowPeriod_eq_row1_pow (by omega)
        · rw [h2M]; omega
        · rw [h2M]; exact hEq2M
        · intro j hj hjk; rw [h2M]; exact hbelow_first j hj hjk
        · intro b hb; rw [h2M]; exact hper1 b hb
      rw [hpn1, hpn]

private lemma firstRowPeriod_mono {m n : ℕ} (h : m ≤ n) :
    firstRowPeriod m ≤ firstRowPeriod n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    rcases firstRowPeriod_succ_eq_or_double (m + d) with h1 | h2 <;> omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_laver_table_period_32.main := by
  intro h1 h2
  obtain ⟨N, hN9, hNne⟩ := h2
  have hge16 : 16 ≤ firstRowPeriod N := by
    rw [← h1]
    exact firstRowPeriod_mono hN9
  have hgt16 : 16 < firstRowPeriod N := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN9
  clear hN9 hNne hge16
  induction d with
  | zero =>
    rw [Nat.add_zero, h1] at hgt16
    omega
  | succ d ih =>
    by_cases hprev : 16 < firstRowPeriod (9 + d)
    · exact ih hprev
    · have hprev_ge : 16 ≤ firstRowPeriod (9 + d) := by
        rw [← h1]; exact firstRowPeriod_mono (by omega)
      have hprev_eq : firstRowPeriod (9 + d) = 16 := by omega
      rw [← Nat.add_assoc] at hgt16
      rcases firstRowPeriod_succ_eq_or_double (9 + d) with heq | hdbl
      · rw [heq, hprev_eq] at hgt16; omega
      · exact ⟨9 + d + 1, by rw [hdbl, hprev_eq]⟩

end OMA.R_laver_table_period_32_R1
