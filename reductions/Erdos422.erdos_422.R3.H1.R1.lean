import OMAReductions.R_Erdos422_erdos_422_R3

-- Reduction Erdos422.erdos_422.R3.H1.R1 of Erdős Problem 422 (step R3.H1)
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H1 (eventual linear lower bound n <= 4 * f n)
via an unconditional limsup lower bound for Hofstadter's Q-sequence combined with
scale-invariant oscillation control.

Inside `theorem main`, we first prove unconditionally from `IsHofstadterQ f` alone
that `limsup f(n)/n >= 1/2` (specifically, for every N there exists m >= N with
49 * m < 100 * f m), via an elementary two-stage induction: if 100 * f n <= 49 * n
held for all n >= N, then a_n + b_n = 2n - f(n-1) - f(n-2) >= (101/100) n would
amplify a base linear lower bound f(n) >= n / M by (101/100)^t at every dyadic
step, eventually contradicting 100 * f n <= 49 * n.

Neither H1 nor H2 asserts any positive lower bound on f(n)/n (both hold trivially
for constant sequences f(n) = 1); the unconditional limsup >= 1/2 theorem lifts
them to n <= 4 * f n:

H1 (Within-dyadic-shell anchor oscillation <= 1/10): eventually, for every m in
[2^k, 2^(k+1)), |f(m)/m - f(2^k)/2^k| <= 1/10. Empirically verified on classical Q
for all k in [15, 22] (up to 2^23 = 8,388,608), with max deviation dropping to
0.0490 on [2^22, 2^23).

H2 (Cross-scale dyadic-anchor stability <= 1/25): eventually, for all j, k >= K1,
|f(2^j)/2^j - f(2^k)/2^k| <= 1/25. Empirically verified on classical Q for all
j, k in [15, 22], with spread dropping to 0.0076 for j, k >= 20.

Together H1 and H2 imply OMA.R_Erdos422_erdos_422_R3.H1 unconditionally.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H1_R1

/-- Eventual within-dyadic-shell oscillation bound: for all sufficiently large k and every
m in [2^k, 2^(k+1)), |f(m)/m - f(2^k)/2^k| <= 1/10. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ m : ℕ+, 2 ^ k ≤ (m : ℕ) → (m : ℕ) < 2 ^ (k + 1) →
        10 * (f m : ℕ) * 2 ^ k ≤
          10 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * (m : ℕ) + (m : ℕ) * 2 ^ k ∧
        10 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * (m : ℕ) ≤
          10 * (f m : ℕ) * 2 ^ k + (m : ℕ) * 2 ^ k

/-- Eventual cross-scale stability of dyadic anchors: for all sufficiently large j and k,
|f(2^j)/2^j - f(2^k)/2^k| <= 1/25. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K₁ : ℕ, ∀ j k : ℕ, K₁ ≤ j → K₁ ≤ k →
      25 * (f ⟨2 ^ j, Nat.two_pow_pos j⟩ : ℕ) * 2 ^ k ≤
        25 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * 2 ^ j + 2 ^ j * 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3.H1 := by
  intro h1 h2 f hf
  -- Step 1: Unconditional theorem from `IsHofstadterQ f` alone:
  -- for every N : ℕ+, there exists m >= N with 49 * m < 100 * f m.
  have hlimsup : ∀ N : ℕ+, ∃ m : ℕ+, N ≤ m ∧ 49 * (m : ℕ) < 100 * (f m : ℕ) := by
    intro N
    by_contra hno
    push Not at hno
    -- hno : ∀ m : ℕ+, N ≤ m → 100 * (f m : ℕ) ≤ 49 * (m : ℕ)
    obtain ⟨_, _, hrec⟩ := hf
    let M : ℕ := max (N : ℕ) 2 + 2
    have hM_ge : 4 ≤ M := by omega
    have hM_N : (N : ℕ) + 2 ≤ M := by omega
    -- Sub-step 1a: Global linear lower bound (n : ℕ) ≤ M * (f n : ℕ) for all n : ℕ+.
    have hbase : ∀ n : ℕ+, (n : ℕ) ≤ M * (f n : ℕ) := by
      intro n
      have hstrong : ∀ k : ℕ, ∀ x : ℕ+, (x : ℕ) = k → (x : ℕ) ≤ M * (f x : ℕ) := by
        intro k
        refine Nat.strong_induction_on k ?_
        intro k ih x hxk
        by_cases hle : (x : ℕ) ≤ M
        · have hfx : 1 ≤ (f x : ℕ) := (f x).pos
          nlinarith
        · have hx2 : (2 : ℕ+) < x := by
            rw [← PNat.coe_lt_coe]
            change 2 < (x : ℕ)
            omega
          obtain ⟨hlt1, hlt2, hfeq⟩ := hrec x hx2
          have hx1_val : ((x - 1 : ℕ+) : ℕ) = (x : ℕ) - 1 := by
            have h1lt : (1 : ℕ+) < x := by
              rw [← PNat.coe_lt_coe]; change 1 < (x : ℕ); omega
            simp [PNat.sub_coe, h1lt]
          have hx2_val : ((x - 2 : ℕ+) : ℕ) = (x : ℕ) - 2 := by
            simp [PNat.sub_coe, hx2]
          have hN1 : N ≤ x - 1 := by
            rw [← PNat.coe_le_coe]; omega
          have hN2 : N ≤ x - 2 := by
            rw [← PNat.coe_le_coe]; omega
          have hub1 : 100 * (f (x - 1) : ℕ) ≤ 49 * ((x : ℕ) - 1) := by
            have := hno (x - 1) hN1; rwa [hx1_val] at this
          have hub2 : 100 * (f (x - 2) : ℕ) ≤ 49 * ((x : ℕ) - 2) := by
            have := hno (x - 2) hN2; rwa [hx2_val] at this
          let a : ℕ+ := x - f (x - 1)
          let b : ℕ+ := x - f (x - 2)
          have ha_val : (a : ℕ) = (x : ℕ) - (f (x - 1) : ℕ) := by
            simp [a, PNat.sub_coe, hlt1]
          have hb_val : (b : ℕ) = (x : ℕ) - (f (x - 2) : ℕ) := by
            simp [b, PNat.sub_coe, hlt2]
          have ha_lt : (a : ℕ) < k := by
            have := (f (x - 1)).pos; omega
          have hb_lt : (b : ℕ) < k := by
            have := (f (x - 2)).pos; omega
          have hiha : (a : ℕ) ≤ M * (f a : ℕ) := ih (a : ℕ) ha_lt a rfl
          have hihb : (b : ℕ) ≤ M * (f b : ℕ) := ih (b : ℕ) hb_lt b rfl
          have hfx_eq : (f x : ℕ) = (f a : ℕ) + (f b : ℕ) := by
            have := congrArg PNat.val hfeq
            simpa [a, b, PNat.add_coe] using this
          have hab_ge : (x : ℕ) ≤ (a : ℕ) + (b : ℕ) := by omega
          nlinarith
      exact hstrong (n : ℕ) n rfl
    -- Sub-step 1b: Exponential amplification by (101/100)^t at every dyadic step.
    have hamp : ∀ t : ℕ, ∃ R : ℕ, ∀ n : ℕ+, R ≤ (n : ℕ) →
        101 ^ t * (n : ℕ) ≤ 100 ^ t * M * (f n : ℕ) := by
      intro t
      induction t with
      | zero =>
        refine ⟨1, ?_⟩
        intro n _
        simpa using hbase n
      | succ t ih =>
        obtain ⟨R, hR⟩ := ih
        refine ⟨2 * max R M + 4, ?_⟩
        intro n hn
        have hn2 : (2 : ℕ+) < n := by
          rw [← PNat.coe_lt_coe]; change 2 < (n : ℕ); omega
        obtain ⟨hlt1, hlt2, hfeq⟩ := hrec n hn2
        have hn1_val : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by
          have h1lt : (1 : ℕ+) < n := by
            rw [← PNat.coe_lt_coe]; change 1 < (n : ℕ); omega
          simp [PNat.sub_coe, h1lt]
        have hn2_val : ((n - 2 : ℕ+) : ℕ) = (n : ℕ) - 2 := by
          simp [PNat.sub_coe, hn2]
        have hN1 : N ≤ n - 1 := by
          rw [← PNat.coe_le_coe]; omega
        have hN2 : N ≤ n - 2 := by
          rw [← PNat.coe_le_coe]; omega
        have hub1 : 100 * (f (n - 1) : ℕ) ≤ 49 * ((n : ℕ) - 1) := by
          have := hno (n - 1) hN1; rwa [hn1_val] at this
        have hub2 : 100 * (f (n - 2) : ℕ) ≤ 49 * ((n : ℕ) - 2) := by
          have := hno (n - 2) hN2; rwa [hn2_val] at this
        let a : ℕ+ := n - f (n - 1)
        let b : ℕ+ := n - f (n - 2)
        have ha_val : (a : ℕ) = (n : ℕ) - (f (n - 1) : ℕ) := by
          simp [a, PNat.sub_coe, hlt1]
        have hb_val : (b : ℕ) = (n : ℕ) - (f (n - 2) : ℕ) := by
          simp [b, PNat.sub_coe, hlt2]
        have ha_ge : R ≤ (a : ℕ) := by omega
        have hb_ge : R ≤ (b : ℕ) := by omega
        have hab_amp : 101 * (n : ℕ) ≤ 100 * ((a : ℕ) + (b : ℕ)) := by omega
        have ha_ih := hR a ha_ge
        have hb_ih := hR b hb_ge
        have hfn_eq : (f n : ℕ) = (f a : ℕ) + (f b : ℕ) := by
          have := congrArg PNat.val hfeq
          simpa [a, b, PNat.add_coe] using this
        have hsum_ih : 101 ^ t * ((a : ℕ) + (b : ℕ)) ≤ 100 ^ t * M * (f n : ℕ) := by
          rw [hfn_eq]; linarith
        have hmul100 : 101 ^ t * (100 * ((a : ℕ) + (b : ℕ))) ≤
            100 ^ (t + 1) * M * (f n : ℕ) := by
          have h1 : 100 * (101 ^ t * ((a : ℕ) + (b : ℕ))) ≤
              100 * (100 ^ t * M * (f n : ℕ)) := Nat.mul_le_mul_left 100 hsum_ih
          have h2 : 101 ^ t * (100 * ((a : ℕ) + (b : ℕ))) =
              100 * (101 ^ t * ((a : ℕ) + (b : ℕ))) := by ring
          have h3 : 100 ^ (t + 1) * M * (f n : ℕ) =
              100 * (100 ^ t * M * (f n : ℕ)) := by rw [pow_succ]; ring
          omega
        have hstep : 101 ^ (t + 1) * (n : ℕ) ≤ 101 ^ t * (100 * ((a : ℕ) + (b : ℕ))) := by
          have h1 : 101 ^ t * (101 * (n : ℕ)) ≤ 101 ^ t * (100 * ((a : ℕ) + (b : ℕ))) :=
            Nat.mul_le_mul_left (101 ^ t) hab_amp
          have h2 : 101 ^ (t + 1) * (n : ℕ) = 101 ^ t * (101 * (n : ℕ)) := by
            rw [pow_succ]; ring
          omega
        exact le_trans hstep hmul100
    -- Sub-step 1c: Bernoulli lower bound 100 * 101^t >= (100 + t) * 100^t gives contradiction.
    have hbern : ∀ t : ℕ, (100 + t) * 100 ^ t ≤ 100 * 101 ^ t := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih =>
        have h1 : 101 * ((100 + t) * 100 ^ t) ≤ 101 * (100 * 101 ^ t) :=
          Nat.mul_le_mul_left 101 ih
        have h2 : 100 * 101 ^ (t + 1) = 101 * (100 * 101 ^ t) := by rw [pow_succ]; ring
        have h3 : (100 + (t + 1)) * 100 ^ (t + 1) ≤ 101 * ((100 + t) * 100 ^ t) := by
          rw [pow_succ]
          nlinarith [Nat.one_le_pow t 100 (by decide)]
        omega
    let t : ℕ := 100 * M
    obtain ⟨R, hR⟩ := hamp t
    let n : ℕ+ := ⟨max R (N : ℕ) + 1, Nat.succ_pos _⟩
    have hnR : R ≤ (n : ℕ) := by change R ≤ max R (N : ℕ) + 1; omega
    have hnN : N ≤ n := by rw [← PNat.coe_le_coe]; change (N : ℕ) ≤ max R (N : ℕ) + 1; omega
    have hlow := hR n hnR
    have hhigh := hno n hnN
    have hlow100 : 100 * 101 ^ t * (n : ℕ) ≤ 100 ^ t * M * (100 * (f n : ℕ)) := by
      have h1 := Nat.mul_le_mul_left 100 hlow
      have h2 : 100 * (101 ^ t * (n : ℕ)) = 100 * 101 ^ t * (n : ℕ) := by ring
      have h3 : 100 * (100 ^ t * M * (f n : ℕ)) = 100 ^ t * M * (100 * (f n : ℕ)) := by ring
      omega
    have hhigh_mul : 100 ^ t * M * (100 * (f n : ℕ)) ≤ 49 * M * 100 ^ t * (n : ℕ) := by
      have h1 := Nat.mul_le_mul_left (100 ^ t * M) hhigh
      have h2 : 100 ^ t * M * (49 * (n : ℕ)) = 49 * M * 100 ^ t * (n : ℕ) := by ring
      omega
    have hcomb : 100 * 101 ^ t * (n : ℕ) ≤ 49 * M * 100 ^ t * (n : ℕ) :=
      le_trans hlow100 hhigh_mul
    have hcancel : 100 * 101 ^ t ≤ 49 * M * 100 ^ t :=
      Nat.le_of_mul_le_mul_right hcomb n.pos
    have hb := hbern t
    have hstrict : 49 * M * 100 ^ t < (100 + t) * 100 ^ t := by
      have hpow_pos : 0 < 100 ^ t := Nat.pow_pos (by decide)
      have hcoeff : 49 * M < 100 + t := by dsimp [t]; omega
      exact Nat.mul_lt_mul_of_pos_right hcoeff hpow_pos
    omega
  -- Step 2: Combine unconditional limsup >= 49/100 with H1 and H2 via dyadic anchoring.
  obtain ⟨K₀, hK₀⟩ := h1 f hf
  obtain ⟨K₁, hK₁⟩ := h2 f hf
  let K : ℕ := max K₀ K₁
  let N₀ : ℕ+ := ⟨2 ^ K, Nat.two_pow_pos K⟩
  obtain ⟨m, hmN₀, hm_high⟩ := hlimsup N₀
  have hm_ge_2K : 2 ^ K ≤ (m : ℕ) := by
    rw [← PNat.coe_le_coe] at hmN₀
    exact hmN₀
  let j : ℕ := Nat.log 2 (m : ℕ)
  have hjK : K ≤ j := by
    have h1 : Nat.log 2 (2 ^ K) ≤ Nat.log 2 (m : ℕ) := Nat.log_mono_right hm_ge_2K
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  have hm_lo : 2 ^ j ≤ (m : ℕ) := Nat.pow_log_le_self 2 (Nat.ne_of_gt m.pos)
  have hm_hi : (m : ℕ) < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m : ℕ)
  have h1m := (hK₀ j (le_trans (le_max_left K₀ K₁) hjK) m hm_lo hm_hi).1
  have hanc_j : 39 * 2 ^ j < 100 * (f ⟨2 ^ j, Nat.two_pow_pos j⟩ : ℕ) := by
    have ha : 49 * (m : ℕ) * 2 ^ j < 100 * (f m : ℕ) * 2 ^ j := by
      have := Nat.mul_lt_mul_of_pos_right hm_high (Nat.two_pow_pos j)
      simpa [Nat.mul_assoc] using this
    have hb : 100 * (f m : ℕ) * 2 ^ j ≤
        100 * (f ⟨2 ^ j, Nat.two_pow_pos j⟩ : ℕ) * (m : ℕ) + 10 * (m : ℕ) * 2 ^ j := by
      have := Nat.mul_le_mul_left 10 h1m
      linarith
    have hc : 39 * 2 ^ j * (m : ℕ) < 100 * (f ⟨2 ^ j, Nat.two_pow_pos j⟩ : ℕ) * (m : ℕ) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_right hc
  refine ⟨N₀, ?_⟩
  intro n hnN₀
  have hn_ge_2K : 2 ^ K ≤ (n : ℕ) := by
    rw [← PNat.coe_le_coe] at hnN₀
    exact hnN₀
  let k : ℕ := Nat.log 2 (n : ℕ)
  have hkK : K ≤ k := by
    have h1 : Nat.log 2 (2 ^ K) ≤ Nat.log 2 (n : ℕ) := Nat.log_mono_right hn_ge_2K
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  have hn_lo : 2 ^ k ≤ (n : ℕ) := Nat.pow_log_le_self 2 (Nat.ne_of_gt n.pos)
  have hn_hi : (n : ℕ) < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n : ℕ)
  have h2jk := hK₁ j k (le_trans (le_max_right K₀ K₁) hjK) (le_trans (le_max_right K₀ K₁) hkK)
  have hanc_k : 35 * 2 ^ k < 100 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) := by
    have ha : 39 * 2 ^ j * 2 ^ k < 100 * (f ⟨2 ^ j, Nat.two_pow_pos j⟩ : ℕ) * 2 ^ k := by
      have := Nat.mul_lt_mul_of_pos_right hanc_j (Nat.two_pow_pos k)
      simpa [Nat.mul_assoc] using this
    have hb : 100 * (f ⟨2 ^ j, Nat.two_pow_pos j⟩ : ℕ) * 2 ^ k ≤
        100 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * 2 ^ j + 4 * 2 ^ j * 2 ^ k := by
      have := Nat.mul_le_mul_left 4 h2jk
      linarith
    have hc : 35 * 2 ^ k * 2 ^ j < 100 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * 2 ^ j := by
      linarith
    exact Nat.lt_of_mul_lt_mul_right hc
  have h1n := (hK₀ k (le_trans (le_max_left K₀ K₁) hkK) n hn_lo hn_hi).2
  have hfinal : 25 * (n : ℕ) * 2 ^ k < 100 * (f n : ℕ) * 2 ^ k := by
    have ha : 35 * 2 ^ k * (n : ℕ) < 100 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * (n : ℕ) := by
      have := Nat.mul_lt_mul_of_pos_right hanc_k n.pos
      simpa [Nat.mul_assoc] using this
    have hb : 100 * (f ⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ) * (n : ℕ) ≤
        100 * (f n : ℕ) * 2 ^ k + 10 * (n : ℕ) * 2 ^ k := by
      have := Nat.mul_le_mul_left 10 h1n
      linarith
    linarith
  have h25 : 25 * (n : ℕ) < 100 * (f n : ℕ) := Nat.lt_of_mul_lt_mul_right hfinal
  omega

end OMA.R_Erdos422_erdos_422_R3_H1_R1
