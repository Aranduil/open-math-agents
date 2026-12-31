import OMAReductions.R_Erdos422_erdos_422_R1_H2_R2

-- Reduction Erdos422.erdos_422.R1.H2.R2.H1.R1 of Erdős Problem 422 (step R1.H2.R2.H1)
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R1.H2.R2.H1 (the eventual 0.5% half-density
corridor 99 * n <= 200 * g n <= 101 * n) via the TWO-SIDED unconditional limit-point
sandwich `liminf g(n)/n <= 1/2 <= limsup g(n)/n` for Hofstadter's Q-sequence.

Inside `theorem main`, we prove BOTH halves unconditionally from the pure-ℕ
Hofstadter Q-recurrence alone (zero extra assumptions):
  (1) `limsup g(n)/n >= 1/2` (specifically `∀ N, ∃ m >= N, 499 * m < 1000 * g m`):
      exponential amplification `(1001/1000)^t` from a base linear lower bound.
  (2) `liminf g(n)/n <= 1/2` (specifically `∀ N, ∃ m >= N, 1000 * g m < 501 * m`):
      exponential contraction `(999/1000)^t` starting from the unconditional bound
      `g n <= n`, using the universal affine bound `1000^t * g k <= 999^t * k + 1000^t * R`
      (requiring no lower bound on the recursive arguments `a_n, b_n`).

Neither H1 nor H2 asserts ANY numerical slope (both hold trivially for constant
sequences `g n = 1` or identity `g n = n`); the unconditional sandwich pins any
sequence satisfying H1 and H2 into `[0.495, 0.505]` for all large `n`:

H1 (Within-dyadic-shell anchor oscillation <= 1/750): eventually, for every `m` in
`[2^k, 2^(k+1))`, `|g(m)/m - g(2^k)/2^k| <= 1/750`.

H2 (Cross-scale dyadic-anchor stability <= 1/1000): eventually, for all `j, k >= K1`,
`|g(2^j)/2^j - g(2^k)/2^k| <= 1/1000`.

Together H1 and H2 imply `OMA.R_Erdos422_erdos_422_R1_H2_R2.H1` unconditionally.
-/

namespace OMA.R_Erdos422_erdos_422_R1_H2_R2_H1_R1

/-- Eventual within-dyadic-shell anchor oscillation bound `<= 1/750`. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ m : ℕ, 2 ^ k ≤ m → m < 2 ^ (k + 1) →
        750 * g m * 2 ^ k ≤ 750 * g (2 ^ k) * m + m * 2 ^ k ∧
        750 * g (2 ^ k) * m ≤ 750 * g m * 2 ^ k + m * 2 ^ k

/-- Eventual cross-scale dyadic-anchor stability `<= 1/1000`. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∃ K₁ : ℕ, ∀ j k : ℕ, K₁ ≤ j → K₁ ≤ k →
      1000 * g (2 ^ j) * 2 ^ k ≤ 1000 * g (2 ^ k) * 2 ^ j + 2 ^ j * 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R1_H2_R2.H1 := by
  intro h1 h2 g hg0 hg1 hg2 hgpos hgrec
  -- Unconditional upper bound `g n <= n` for all `n : ℕ`.
  have hgle : ∀ n : ℕ, g n ≤ n := by
    intro n
    match n with
    | 0 => simp [hg0]
    | 1 => simp [hg1]
    | n + 2 =>
      have h := (hgrec (n + 3) (by omega)).1
      have heq : n + 3 - 1 = n + 2 := by omega
      rw [heq] at h
      omega
  -- Step 1: Unconditional `limsup g(n)/n >= 1/2` (`∀ N, ∃ m >= N, 499 * m < 1000 * g m`).
  have hlimsup : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧ 499 * m < 1000 * g m := by
    intro N
    by_contra hno
    push Not at hno
    let M : ℕ := max N 2 + 2
    have hbase : ∀ n : ℕ, n ≤ M * g n := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro k ih
      by_cases hk0 : k = 0
      · subst hk0; omega
      · by_cases hle : k ≤ M
        · have hgk : 1 ≤ g k := hgpos k (by omega)
          nlinarith
        · obtain ⟨hlt1, hlt2, hgeq⟩ := hgrec k (by omega)
          have hub1 : 1000 * g (k - 1) ≤ 499 * (k - 1) := hno (k - 1) (by omega) (by omega)
          have hub2 : 1000 * g (k - 2) ≤ 499 * (k - 2) := hno (k - 2) (by omega) (by omega)
          have hpos1 : 1 ≤ g (k - 1) := hgpos (k - 1) (by omega)
          have hpos2 : 1 ≤ g (k - 2) := hgpos (k - 2) (by omega)
          have hiha : k - g (k - 1) ≤ M * g (k - g (k - 1)) := ih (k - g (k - 1)) (by omega)
          have hihb : k - g (k - 2) ≤ M * g (k - g (k - 2)) := ih (k - g (k - 2)) (by omega)
          have hab_ge : k ≤ (k - g (k - 1)) + (k - g (k - 2)) := by omega
          rw [hgeq]
          nlinarith
    have hamp : ∀ t : ℕ, ∃ R : ℕ, ∀ n : ℕ, R ≤ n →
        1001 ^ t * n ≤ 1000 ^ t * M * g n := by
      intro t
      induction t with
      | zero =>
        refine ⟨0, ?_⟩
        intro n _
        simpa using hbase n
      | succ t ih =>
        obtain ⟨R, hR⟩ := ih
        refine ⟨2 * max R M + 4, ?_⟩
        intro n hn
        obtain ⟨hlt1, hlt2, hgeq⟩ := hgrec n (by omega)
        have hub1 : 1000 * g (n - 1) ≤ 499 * (n - 1) := hno (n - 1) (by omega) (by omega)
        have hub2 : 1000 * g (n - 2) ≤ 499 * (n - 2) := hno (n - 2) (by omega) (by omega)
        have ha_ge : R ≤ n - g (n - 1) := by omega
        have hb_ge : R ≤ n - g (n - 2) := by omega
        have hab_amp : 1001 * n ≤ 1000 * ((n - g (n - 1)) + (n - g (n - 2))) := by omega
        have hsum_ih : 1001 ^ t * ((n - g (n - 1)) + (n - g (n - 2))) ≤
            1000 ^ t * M * g n := by
          have ha_ih := hR (n - g (n - 1)) ha_ge
          have hb_ih := hR (n - g (n - 2)) hb_ge
          rw [hgeq]
          linarith
        have hmul1000 : 1001 ^ t * (1000 * ((n - g (n - 1)) + (n - g (n - 2)))) ≤
            1000 ^ (t + 1) * M * g n := by
          have h1 := Nat.mul_le_mul_left 1000 hsum_ih
          have h2 : 1001 ^ t * (1000 * ((n - g (n - 1)) + (n - g (n - 2)))) =
              1000 * (1001 ^ t * ((n - g (n - 1)) + (n - g (n - 2)))) := by ring
          have h3 : 1000 ^ (t + 1) * M * g n = 1000 * (1000 ^ t * M * g n) := by
            rw [pow_succ]; ring
          omega
        have hstep : 1001 ^ (t + 1) * n ≤
            1001 ^ t * (1000 * ((n - g (n - 1)) + (n - g (n - 2)))) := by
          have h1 := Nat.mul_le_mul_left (1001 ^ t) hab_amp
          have h2 : 1001 ^ (t + 1) * n = 1001 ^ t * (1001 * n) := by rw [pow_succ]; ring
          omega
        exact le_trans hstep hmul1000
    have hbern : ∀ t : ℕ, (1000 + t) * 1000 ^ t ≤ 1000 * 1001 ^ t := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih =>
        have h1 := Nat.mul_le_mul_left 1001 ih
        have h2 : 1000 * 1001 ^ (t + 1) = 1001 * (1000 * 1001 ^ t) := by rw [pow_succ]; ring
        have h3 : (1000 + (t + 1)) * 1000 ^ (t + 1) ≤ 1001 * ((1000 + t) * 1000 ^ t) := by
          rw [pow_succ]
          nlinarith [Nat.one_le_pow t 1000 (by decide)]
        omega
    let t : ℕ := 1000 * M
    obtain ⟨R, hR⟩ := hamp t
    let n : ℕ := max R N + 1
    have hlow := hR n (by dsimp [n]; omega)
    have hhigh : 1000 * g n ≤ 499 * n := hno n (by dsimp [n]; omega) (by dsimp [n]; omega)
    have hlow1000 : 1000 * 1001 ^ t * n ≤ 1000 ^ t * M * (1000 * g n) := by
      have h1 := Nat.mul_le_mul_left 1000 hlow
      have h2 : 1000 * (1001 ^ t * n) = 1000 * 1001 ^ t * n :=
        (Nat.mul_assoc 1000 (1001 ^ t) n).symm
      have h3 : 1000 * (1000 ^ t * M * g n) = 1000 ^ t * M * (1000 * g n) :=
        Nat.mul_left_comm 1000 (1000 ^ t * M) (g n)
      omega
    have hhigh_mul : 1000 ^ t * M * (1000 * g n) ≤ 499 * M * 1000 ^ t * n := by
      have h1 := Nat.mul_le_mul_left (1000 ^ t * M) hhigh
      have h2 : 1000 ^ t * M * (499 * n) = 499 * M * 1000 ^ t * n := by
        rw [Nat.mul_left_comm, ← Nat.mul_assoc, Nat.mul_comm (1000 ^ t) M,
            ← Nat.mul_assoc, Nat.mul_assoc 499 M (1000 ^ t)]
      omega
    have hcancel : 1000 * 1001 ^ t ≤ 499 * M * 1000 ^ t :=
      Nat.le_of_mul_le_mul_right (le_trans hlow1000 hhigh_mul) (by dsimp [n]; omega)
    have hb := hbern t
    have hstrict : 499 * M * 1000 ^ t < (1000 + t) * 1000 ^ t :=
      Nat.mul_lt_mul_of_pos_right (by dsimp [t]; omega) (Nat.pow_pos (by decide))
    omega
  -- Step 2: Unconditional `liminf g(n)/n <= 1/2` (`∀ N, ∃ m >= N, 1000 * g m < 501 * m`).
  have hliminf : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧ 1000 * g m < 501 * m := by
    intro N
    by_contra hno
    push Not at hno
    have hdec : ∀ t : ℕ, ∃ R : ℕ, ∀ n : ℕ, R ≤ n →
        1000 ^ t * g n ≤ 999 ^ t * n := by
      intro t
      induction t with
      | zero =>
        refine ⟨0, ?_⟩
        intro n _
        simpa using hgle n
      | succ t ih =>
        obtain ⟨R, hR⟩ := ih
        have haff : ∀ k : ℕ, 1000 ^ t * g k ≤ 999 ^ t * k + 1000 ^ t * R := by
          intro k
          by_cases hk : R ≤ k
          · have := hR k hk; omega
          · have hgk : g k ≤ R := le_trans (hgle k) (by omega)
            have := Nat.mul_le_mul_left (1000 ^ t) hgk
            omega
        refine ⟨max N 3 + 2 + 1503 + 2000 * 1000 ^ t * R, ?_⟩
        intro n hn
        obtain ⟨hlt1, hlt2, hgeq⟩ := hgrec n (by omega)
        have hlb1 : 501 * (n - 1) ≤ 1000 * g (n - 1) := hno (n - 1) (by omega) (by omega)
        have hlb2 : 501 * (n - 2) ≤ 1000 * g (n - 2) := hno (n - 2) (by omega) (by omega)
        have hab_ub : 1000 * ((n - g (n - 1)) + (n - g (n - 2))) ≤ 998 * n + 1503 := by omega
        have hgn : 1000 ^ t * g n ≤
            999 ^ t * ((n - g (n - 1)) + (n - g (n - 2))) + 2 * 1000 ^ t * R := by
          have ha := haff (n - g (n - 1))
          have hb := haff (n - g (n - 2))
          rw [hgeq]
          linarith
        have hmul : 1000 ^ (t + 1) * g n ≤
            999 ^ t * (1000 * ((n - g (n - 1)) + (n - g (n - 2)))) + 2000 * 1000 ^ t * R := by
          have h1 := Nat.mul_le_mul_left 1000 hgn
          have h2 : 1000 ^ (t + 1) * g n = 1000 * (1000 ^ t * g n) := by rw [pow_succ]; ring
          have h3 : 1000 * (999 ^ t * ((n - g (n - 1)) + (n - g (n - 2))) + 2 * 1000 ^ t * R) =
              999 ^ t * (1000 * ((n - g (n - 1)) + (n - g (n - 2)))) + 2000 * 1000 ^ t * R := by
            ring
          omega
        have hsub : 999 ^ t * (1000 * ((n - g (n - 1)) + (n - g (n - 2)))) ≤
            999 ^ t * (998 * n + 1503) := Nat.mul_le_mul_left (999 ^ t) hab_ub
        have h999_ge1 : 1 ≤ 999 ^ t := Nat.one_le_pow t 999 (by decide)
        have htail : 1503 * 999 ^ t + 2000 * 1000 ^ t * R ≤ 999 ^ t * n := by
          have hR_le : 2000 * 1000 ^ t * R ≤ (2000 * 1000 ^ t * R) * 999 ^ t :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hlin : (1503 + 2000 * 1000 ^ t * R) * 999 ^ t ≤ n * 999 ^ t :=
            Nat.mul_le_mul_right (999 ^ t) (by omega)
          nlinarith
        have hpow999 : 999 ^ (t + 1) * n = 999 ^ t * (998 * n) + 999 ^ t * n := by
          rw [pow_succ]; ring
        have hexp : 999 ^ t * (998 * n + 1503) = 999 ^ t * (998 * n) + 1503 * 999 ^ t := by ring
        omega
    have hbern_dn : ∀ t : ℕ, (999 + t) * 999 ^ t ≤ 999 * 1000 ^ t := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih =>
        have h1 := Nat.mul_le_mul_left 1000 ih
        have h2 : 999 * 1000 ^ (t + 1) = 1000 * (999 * 1000 ^ t) := by rw [pow_succ]; ring
        have h3 : (999 + (t + 1)) * 999 ^ (t + 1) ≤ 1000 * ((999 + t) * 999 ^ t) := by
          rw [pow_succ]
          nlinarith [Nat.one_le_pow t 999 (by decide)]
        omega
    let t : ℕ := 1000
    obtain ⟨R, hR⟩ := hdec t
    let n : ℕ := max R N + 1
    have hup := hR n (by dsimp [n]; omega)
    have hlo : 501 * n ≤ 1000 * g n := hno n (by dsimp [n]; omega) (by dsimp [n]; omega)
    have hup1000 : 1000 ^ t * (1000 * g n) ≤ 1000 * 999 ^ t * n := by
      have h1 := Nat.mul_le_mul_left 1000 hup
      have h2 : 1000 * (1000 ^ t * g n) = 1000 ^ t * (1000 * g n) :=
        Nat.mul_left_comm 1000 (1000 ^ t) (g n)
      have h3 : 1000 * (999 ^ t * n) = 1000 * 999 ^ t * n :=
        (Nat.mul_assoc 1000 (999 ^ t) n).symm
      omega
    have hlo_mul : 501 * 1000 ^ t * n ≤ 1000 ^ t * (1000 * g n) := by
      have h1 := Nat.mul_le_mul_left (1000 ^ t) hlo
      have h2 : 1000 ^ t * (501 * n) = 501 * 1000 ^ t * n := by
        rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      omega
    have hcancel : 501 * 1000 ^ t ≤ 1000 * 999 ^ t :=
      Nat.le_of_mul_le_mul_right (le_trans hlo_mul hup1000) (by dsimp [n]; omega)
    have hb : 1999 * 999 ^ t ≤ 999 * 1000 ^ t := by
      have h := hbern_dn t
      have ht : 999 + t = 1999 := rfl
      rwa [ht] at h
    have hpow_pos : 0 < 1000 ^ t := Nat.pow_pos (by decide)
    omega
  -- Step 3: Pin every `n >= 2^K` to `[0.495, 0.505]` via the two unconditional witnesses.
  obtain ⟨K₀, hK₀⟩ := h1 g hg0 hg1 hg2 hgpos hgrec
  obtain ⟨K₁, hK₁⟩ := h2 g hg0 hg1 hg2 hgpos hgrec
  let K : ℕ := max K₀ K₁
  obtain ⟨m₁, hm1_ge, hm1_pos, hm1_high⟩ := hlimsup (2 ^ K)
  obtain ⟨m₂, hm2_ge, hm2_pos, hm2_low⟩ := hliminf (2 ^ K)
  let j₁ : ℕ := Nat.log 2 m₁
  have hj1_K : K ≤ j₁ := by
    have h : Nat.log 2 (2 ^ K) ≤ Nat.log 2 m₁ := Nat.log_mono_right hm1_ge
    rwa [Nat.log_pow (by decide : 1 < 2)] at h
  have hm1_lo : 2 ^ j₁ ≤ m₁ := Nat.pow_log_le_self 2 (by omega)
  have hm1_hi : m₁ < 2 ^ (j₁ + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m₁
  have h1m1 := (hK₀ j₁ (le_trans (le_max_left K₀ K₁) hj1_K) m₁ hm1_lo hm1_hi).1
  have hanc1 : 1493 * 2 ^ j₁ < 3000 * g (2 ^ j₁) := by
    have ha : 1497 * m₁ * 2 ^ j₁ < 3000 * g m₁ * 2 ^ j₁ := by
      have h := Nat.mul_lt_mul_of_pos_right hm1_high (Nat.two_pow_pos j₁)
      nlinarith
    have hb : 3000 * g m₁ * 2 ^ j₁ ≤ 3000 * g (2 ^ j₁) * m₁ + 4 * m₁ * 2 ^ j₁ := by
      have h := Nat.mul_le_mul_left 4 h1m1
      linarith
    have hc : 1493 * 2 ^ j₁ * m₁ < 3000 * g (2 ^ j₁) * m₁ := by linarith
    exact Nat.lt_of_mul_lt_mul_right hc
  let j₂ : ℕ := Nat.log 2 m₂
  have hj2_K : K ≤ j₂ := by
    have h : Nat.log 2 (2 ^ K) ≤ Nat.log 2 m₂ := Nat.log_mono_right hm2_ge
    rwa [Nat.log_pow (by decide : 1 < 2)] at h
  have hm2_lo : 2 ^ j₂ ≤ m₂ := Nat.pow_log_le_self 2 (by omega)
  have hm2_hi : m₂ < 2 ^ (j₂ + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m₂
  have h1m2 := (hK₀ j₂ (le_trans (le_max_left K₀ K₁) hj2_K) m₂ hm2_lo hm2_hi).2
  have hanc2 : 3000 * g (2 ^ j₂) < 1507 * 2 ^ j₂ := by
    have ha : 3000 * g m₂ * 2 ^ j₂ < 1503 * m₂ * 2 ^ j₂ := by
      have h := Nat.mul_lt_mul_of_pos_right hm2_low (Nat.two_pow_pos j₂)
      nlinarith
    have hb : 3000 * g (2 ^ j₂) * m₂ ≤ 3000 * g m₂ * 2 ^ j₂ + 4 * m₂ * 2 ^ j₂ := by
      have h := Nat.mul_le_mul_left 4 h1m2
      linarith
    have hc : 3000 * g (2 ^ j₂) * m₂ < 1507 * 2 ^ j₂ * m₂ := by linarith
    exact Nat.lt_of_mul_lt_mul_right hc
  refine ⟨2 ^ K, ?_⟩
  intro n hn
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos K) hn
  let k : ℕ := Nat.log 2 n
  have hk_K : K ≤ k := by
    have h : Nat.log 2 (2 ^ K) ≤ Nat.log 2 n := Nat.log_mono_right hn
    rwa [Nat.log_pow (by decide : 1 < 2)] at h
  have hn_lo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_hi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h1n := hK₀ k (le_trans (le_max_left K₀ K₁) hk_K) n hn_lo hn_hi
  constructor
  · have h2j1k := hK₁ j₁ k (le_trans (le_max_right K₀ K₁) hj1_K) (le_trans (le_max_right K₀ K₁) hk_K)
    have hank : 1490 * 2 ^ k < 3000 * g (2 ^ k) := by
      have ha : 1493 * 2 ^ j₁ * 2 ^ k < 3000 * g (2 ^ j₁) * 2 ^ k := by
        have h := Nat.mul_lt_mul_of_pos_right hanc1 (Nat.two_pow_pos k)
        simpa [Nat.mul_assoc] using h
      have hb : 3000 * g (2 ^ j₁) * 2 ^ k ≤ 3000 * g (2 ^ k) * 2 ^ j₁ + 3 * 2 ^ j₁ * 2 ^ k := by
        have h := Nat.mul_le_mul_left 3 h2j1k
        linarith
      have hc : 1490 * 2 ^ k * 2 ^ j₁ < 3000 * g (2 ^ k) * 2 ^ j₁ := by linarith
      exact Nat.lt_of_mul_lt_mul_right hc
    have hfinal : 1486 * n * 2 ^ k < 3000 * g n * 2 ^ k := by
      have ha : 1490 * 2 ^ k * n < 3000 * g (2 ^ k) * n := by
        have h := Nat.mul_lt_mul_of_pos_right hank hn_pos
        simpa [Nat.mul_assoc] using h
      have hb : 3000 * g (2 ^ k) * n ≤ 3000 * g n * 2 ^ k + 4 * n * 2 ^ k := by
        have h := Nat.mul_le_mul_left 4 h1n.2
        linarith
      linarith
    have h1486 : 1486 * n < 3000 * g n := Nat.lt_of_mul_lt_mul_right hfinal
    omega
  · have h2kj2 := hK₁ k j₂ (le_trans (le_max_right K₀ K₁) hk_K) (le_trans (le_max_right K₀ K₁) hj2_K)
    have hank : 3000 * g (2 ^ k) < 1510 * 2 ^ k := by
      have ha : 3000 * g (2 ^ j₂) * 2 ^ k < 1507 * 2 ^ j₂ * 2 ^ k := by
        have h := Nat.mul_lt_mul_of_pos_right hanc2 (Nat.two_pow_pos k)
        simpa [Nat.mul_assoc] using h
      have hb : 3000 * g (2 ^ k) * 2 ^ j₂ ≤ 3000 * g (2 ^ j₂) * 2 ^ k + 3 * 2 ^ k * 2 ^ j₂ := by
        have h := Nat.mul_le_mul_left 3 h2kj2
        linarith
      have hc : 3000 * g (2 ^ k) * 2 ^ j₂ < 1510 * 2 ^ k * 2 ^ j₂ := by linarith
      exact Nat.lt_of_mul_lt_mul_right hc
    have hfinal : 3000 * g n * 2 ^ k < 1514 * n * 2 ^ k := by
      have ha : 3000 * g (2 ^ k) * n < 1510 * 2 ^ k * n := by
        have h := Nat.mul_lt_mul_of_pos_right hank hn_pos
        simpa [Nat.mul_assoc] using h
      have hb : 3000 * g n * 2 ^ k ≤ 3000 * g (2 ^ k) * n + 4 * n * 2 ^ k := by
        have h := Nat.mul_le_mul_left 4 h1n.1
        linarith
      linarith
    have h1514 : 3000 * g n < 1514 * n := Nat.lt_of_mul_lt_mul_right hfinal
    omega

end OMA.R_Erdos422_erdos_422_R1_H2_R2_H1_R1
