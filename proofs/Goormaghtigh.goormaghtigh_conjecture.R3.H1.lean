import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R3

-- Credit: @GusEllerm

/-!
# Proof of `Goormaghtigh.goormaghtigh_conjecture.R3.H1` (Ramanujan–Nagell theorem)

We prove that the only solutions to `u^2 + 7 = 2^k` in natural numbers with `u` odd, `u ≥ 7`, and
`k ≥ 7` are `(u, k) = (11, 7)` and `(u, k) = (181, 15)`.

Outline (elementary arithmetic version of Nagell 1948):
1. Even `k ≥ 7` is impossible by factoring `(2^(k/2) - u)(2^(k/2) + u) = 7`.
   Thus `k = n + 2` with `n ≥ 5` odd.
2. In the ring `ℤ[ω]` where `ω^2 = ω - 2` (norm `N(a + b ω) = a^2 + a b + 2 b^2`),
   direct induction on the 2-power norm shows that every primitive element of norm `2^n` is
   `± ω^n` or `± (1 - ω)^n`. Hence the `ω`-coordinate `b n` of `ω^n` satisfies `b n = ± 1`.
3. Modulo `4`, `b n ≡ 3 (mod 4)` for every odd `n ≥ 3`, forcing `b n = -1`.
4. The binomial expansion `2^(n - 1) * b n = ∑_{j} C(n, 2j + 1) * (-7)^j` mod `7` restricts
   `n mod 42` to `{3, 5, 13}`.
5. Comparing any solution `n ≡ n₀ (mod 21)` with `n₀ ∈ {3, 5, 13}` modulo `7^(v_7(n - n₀) + 1)`
   forces `n = n₀` (since `v_7((2j + 1)!) < j` for all `j ≥ 1` and `7^(r+1) ∣ 2^(3 * 7^r) - 1`).
   As `n ≥ 5`, only `n = 5` (`u = 11, k = 7`) and `n = 13` (`u = 181, k = 15`) remain.
-/

namespace RamanujanNagellR3H1

open OMA.R_Goormaghtigh_goormaghtigh_conjecture_R3

/- ### Step 1: Arithmetic in `ℤ[ω]` (`ω^2 = ω - 2`) -/

private structure O7 where
  a : ℤ
  b : ℤ

private def O7.mul (x y : O7) : O7 :=
  ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

private def O7.norm (x : O7) : ℤ :=
  x.a ^ 2 + x.a * x.b + 2 * x.b ^ 2

private lemma O7.norm_mul (x y : O7) : (x.mul y).norm = x.norm * y.norm := by
  unfold O7.mul O7.norm
  ring

private def ω : O7 := ⟨0, 1⟩
private def ωb : O7 := ⟨1, -1⟩

private def O7.pow : O7 → ℕ → O7
  | _, 0 => ⟨1, 0⟩
  | x, n + 1 => x.mul (x.pow n)

private def O7.neg (x : O7) : O7 := ⟨-x.a, -x.b⟩
private def O7.conj (x : O7) : O7 := ⟨x.a + x.b, -x.b⟩

private lemma O7.conj_mul (x y : O7) : (x.mul y).conj = x.conj.mul y.conj := by
  unfold O7.mul O7.conj
  congr 1 <;> ring

private lemma O7.conj_pow_ω (n : ℕ) : (ω.pow n).conj = ωb.pow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ω.mul (ω.pow n)).conj = ωb.mul (ωb.pow n)
    rw [O7.conj_mul, ih]
    rfl

private lemma O7.norm_ω : ω.norm = 2 := by decide
private lemma O7.norm_ωb : ωb.norm = 2 := by decide

private lemma O7.mul_neg_right (x y : O7) : x.mul y.neg = (x.mul y).neg := by
  unfold O7.mul O7.neg
  congr 1 <;> ring

private lemma O7.div_ω {x : O7} (h : 2 ∣ x.a) :
    ∃ y : O7, x = ω.mul y ∧ y.norm * 2 = x.norm := by
  obtain ⟨r, hr⟩ := h
  refine ⟨⟨x.b + r, -r⟩, ?_, ?_⟩
  · unfold O7.mul ω
    cases x
    dsimp at hr ⊢
    congr 1 <;> omega
  · unfold O7.norm
    rw [hr]
    ring

private lemma O7.div_ωb {x : O7} (h : 2 ∣ x.a + x.b) :
    ∃ y : O7, x = ωb.mul y ∧ y.norm * 2 = x.norm := by
  obtain ⟨r, hr⟩ := h
  refine ⟨⟨-x.b, r⟩, ?_, ?_⟩
  · unfold O7.mul ωb
    cases x
    dsimp at hr ⊢
    congr 1 <;> omega
  · unfold O7.norm
    have ha : x.a = 2 * r - x.b := by omega
    rw [ha]
    ring

private lemma O7.norm_one_eq {x : O7} (h : x.norm = 1) : x = ⟨1, 0⟩ ∨ x = ⟨-1, 0⟩ := by
  unfold O7.norm at h
  have h4 : (2 * x.a + x.b) ^ 2 + 7 * x.b ^ 2 = 4 := by linarith
  have hb2 : x.b ^ 2 ≤ 0 := by nlinarith
  have hb0 : x.b = 0 := by nlinarith
  have ha2 : x.a ^ 2 = 1 := by rw [hb0] at h; linarith
  have ha : x.a = 1 ∨ x.a = -1 := by
    have : (x.a - 1) * (x.a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> omega
  cases x
  dsimp at hb0 ha
  rcases ha with rfl | rfl <;> [left; right] <;> simp [hb0]

private lemma O7.factor_two_pow : ∀ (t : ℕ) (x : O7),
    x.norm = 2 ^ t → ¬ (2 ∣ x.a ∧ 2 ∣ x.b) →
    (x = ω.pow t ∨ x = (ω.pow t).neg ∨ x = ωb.pow t ∨ x = (ωb.pow t).neg) := by
  intro t
  induction t with
  | zero =>
    intro x hnorm _
    rcases O7.norm_one_eq (by simpa using hnorm) with rfl | rfl
    · left; rfl
    · right; left; rfl
  | succ t ih =>
    intro x hnorm hprim
    have h2norm : (2 : ℤ) ∣ x.a ^ 2 + x.a * x.b + 2 * x.b ^ 2 := by
      change 2 ∣ x.norm
      rw [hnorm, pow_succ]
      exact ⟨2 ^ t, by ring⟩
    have hcase : 2 ∣ x.a ∨ 2 ∣ x.a + x.b := by
      obtain ⟨q, hq⟩ := h2norm
      rcases Int.even_or_odd x.a with ⟨u, hu⟩ | ⟨u, hu⟩
      · left; exact ⟨u, by linarith⟩
      · right
        rcases Int.even_or_odd x.b with ⟨v, hv⟩ | ⟨v, hv⟩
        · exfalso
          have : 2 * (q - 2 * u ^ 2 - 2 * u - 2 * u * v - v - 4 * v ^ 2) = 1 := by
            rw [hu, hv] at hq
            linarith
          omega
        · exact ⟨u + v + 1, by linarith⟩
    rcases hcase with ha | hab
    · obtain ⟨y, rfl, hyn⟩ := O7.div_ω ha
      have hyn' : y.norm = 2 ^ t := by
        rw [pow_succ] at hnorm
        linarith
      have hyprim : ¬ (2 ∣ y.a ∧ 2 ∣ y.b) := by
        rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        apply hprim
        refine ⟨⟨-2 * v, ?_⟩, ⟨u + v, ?_⟩⟩ <;> simp [O7.mul, ω, hu, hv] <;> ring
      have hy_not_ωb : ¬ (2 ∣ y.a + y.b) := by
        rintro ⟨r, hr⟩
        apply hprim
        refine ⟨⟨-y.b, ?_⟩, ⟨r, ?_⟩⟩ <;> simp [O7.mul, ω, hr] <;> ring
      rcases ih y hyn' hyprim with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rw [O7.mul_neg_right]; rfl
      · cases t with
        | zero =>
          left; rfl
        | succ t' =>
          exfalso
          apply hy_not_ωb
          change 2 ∣ (ωb.mul (ωb.pow t')).a + (ωb.mul (ωb.pow t')).b
          refine ⟨(ωb.pow t').b, ?_⟩
          simp [O7.mul, ωb]
      · cases t with
        | zero =>
          right; left; rfl
        | succ t' =>
          exfalso
          apply hy_not_ωb
          change 2 ∣ (ωb.mul (ωb.pow t')).neg.a + (ωb.mul (ωb.pow t')).neg.b
          refine ⟨-(ωb.pow t').b, ?_⟩
          simp [O7.mul, O7.neg, ωb]
    · obtain ⟨y, rfl, hyn⟩ := O7.div_ωb hab
      have hyn' : y.norm = 2 ^ t := by
        rw [pow_succ] at hnorm
        linarith
      have hyprim : ¬ (2 ∣ y.a ∧ 2 ∣ y.b) := by
        rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        apply hprim
        refine ⟨⟨u + 2 * v, ?_⟩, ⟨-u, ?_⟩⟩ <;> simp [O7.mul, ωb, hu, hv] <;> ring
      have hy_not_ω : ¬ (2 ∣ y.a) := by
        rintro ⟨r, hr⟩
        apply hprim
        refine ⟨⟨r + y.b, ?_⟩, ⟨-r, ?_⟩⟩ <;> simp [O7.mul, ωb, hr] <;> ring
      rcases ih y hyn' hyprim with rfl | rfl | rfl | rfl
      · cases t with
        | zero =>
          right; right; left; rfl
        | succ t' =>
          exfalso
          apply hy_not_ω
          change 2 ∣ (ω.mul (ω.pow t')).a
          refine ⟨-(ω.pow t').b, ?_⟩
          simp [O7.mul, ω]
      · cases t with
        | zero =>
          right; right; right; rfl
        | succ t' =>
          exfalso
          apply hy_not_ω
          change 2 ∣ (ω.mul (ω.pow t')).neg.a
          refine ⟨(ω.pow t').b, ?_⟩
          simp [O7.mul, O7.neg, ω]
      · right; right; left; rfl
      · right; right; right; rw [O7.mul_neg_right]; rfl

/- ### Step 2: Recurrence and mod-4 obstruction -/

private def bSeq (n : ℕ) : ℤ := (ω.pow n).b
private def aSeq (n : ℕ) : ℤ := (ω.pow n).a

private lemma abSeq_step (n : ℕ) :
    aSeq (n + 1) = -2 * bSeq n ∧ bSeq (n + 1) = aSeq n + bSeq n := by
  unfold aSeq bSeq
  change (ω.mul (ω.pow n)).a = -2 * (ω.pow n).b ∧ (ω.mul (ω.pow n)).b = (ω.pow n).a + (ω.pow n).b
  simp [O7.mul, ω]

private lemma bSeq_rec (n : ℕ) : bSeq (n + 2) = bSeq (n + 1) - 2 * bSeq n := by
  have h1 := abSeq_step (n + 1)
  have h2 := abSeq_step n
  linarith

private lemma bSeq_odd (n : ℕ) (hn : 1 ≤ n) : bSeq n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      have hrec : bSeq (k + 3) = bSeq (k + 2) - 2 * bSeq (k + 1) := bSeq_rec (k + 1)
      rw [hrec]
      have h1 := ih (k + 2) (by omega) (by omega)
      omega

private lemma bSeq_mod4 (m : ℕ) (hm : 1 ≤ m) :
    bSeq (2 * m + 1) % 4 = 3 ∧ bSeq (2 * m + 2) % 4 = 1 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hodd1 := bSeq_odd (2 * m + 1) (by omega)
    have hodd2 := bSeq_odd (2 * m + 2) (by omega)
    have hr1 : bSeq (2 * m + 3) = bSeq (2 * m + 2) - 2 * bSeq (2 * m + 1) := bSeq_rec (2 * m + 1)
    have hr2 : bSeq (2 * m + 4) = bSeq (2 * m + 3) - 2 * bSeq (2 * m + 2) := bSeq_rec (2 * m + 2)
    have h1 : bSeq (2 * (m + 1) + 1) % 4 = 3 := by
      have : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [this, hr1]
      omega
    have h2 : bSeq (2 * (m + 1) + 2) % 4 = 1 := by
      have : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
      rw [this, hr2]
      have : bSeq (2 * m + 3) % 4 = 3 := by simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using h1
      omega
    exact ⟨h1, h2⟩

private lemma bSeq_ne_one_of_odd_ge3 {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) : bSeq n ≠ 1 := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  have hmod := (bSeq_mod4 m hm).1
  omega

/- ### Step 3: Binomial expansion `2^(n - 1) * bSeq n = ∑ C(n, 2j + 1) * (-7)^j` -/

private def cSeq : ℕ → ℤ
  | 0 => 1
  | n + 1 => cSeq n - 7 * dSeq n
where
  dSeq : ℕ → ℤ
  | 0 => 0
  | n + 1 => cSeq n + dSeq n

private lemma cd_eq_ab (n : ℕ) (hn : 1 ≤ n) :
    cSeq n = 2 ^ (n - 1) * (2 * aSeq n + bSeq n) ∧ cSeq.dSeq n = 2 ^ (n - 1) * bSeq n := by
  induction n, hn using Nat.le_induction with
  | base =>
    constructor <;> decide
  | succ n hn ih =>
    have hst := abSeq_step n
    have hsub : n + 1 - 1 = n := by omega
    have hpow : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    rw [cSeq, cSeq.dSeq, ih.1, ih.2, hsub, hpow, hst.1, hst.2]
    constructor <;> ring

private lemma cd_binom (n : ℕ) :
    cSeq n = ∑ j ∈ Finset.range (n / 2 + 1), (Nat.choose n (2 * j) : ℤ) * (-7 : ℤ) ^ j ∧
    cSeq.dSeq n = ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
  induction n with
  | zero =>
    constructor <;> decide
  | succ n ih =>
    rw [cSeq, cSeq.dSeq, ih.1, ih.2]
    have hchoose_zero : ∀ k, n < k → Nat.choose n k = 0 := fun k hk => Nat.choose_eq_zero_of_lt hk
    constructor
    · -- Even indices for n + 1
      have hlen : (n + 1) / 2 + 1 = (n + 1) / 2 + 1 := rfl
      have h1 :
          ∑ j ∈ Finset.range ((n + 1) / 2 + 1), (Nat.choose n (2 * j) : ℤ) * (-7 : ℤ) ^ j =
          ∑ j ∈ Finset.range (n / 2 + 1), (Nat.choose n (2 * j) : ℤ) * (-7 : ℤ) ^ j := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have : (m + m + 1) / 2 = (m + m) / 2 := by omega
          rw [this]
        · have h1' : (2 * m + 1 + 1) / 2 + 1 = (2 * m + 1) / 2 + 1 + 1 := by omega
          rw [h1', Finset.sum_range_succ]
          have hgt : 2 * m + 1 < 2 * ((2 * m + 1) / 2 + 1) := by omega
          simp [hchoose_zero _ hgt]
      have h2 :
          ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j * (-7) =
          ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ (j + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      have hshift :
          ∑ j ∈ Finset.range ((n + 1) / 2 + 1), (Nat.choose (n + 1) (2 * j) : ℤ) * (-7 : ℤ) ^ j =
          (Nat.choose (n + 1) 0 : ℤ) * (-7 : ℤ) ^ 0 +
          ∑ j ∈ Finset.range ((n + 1) / 2),
            (Nat.choose (n + 1) (2 * (j + 1)) : ℤ) * (-7 : ℤ) ^ (j + 1) := by
        rw [Finset.sum_range_succ']
        ring
      have hshift_n :
          ∑ j ∈ Finset.range ((n + 1) / 2 + 1), (Nat.choose n (2 * j) : ℤ) * (-7 : ℤ) ^ j =
          (Nat.choose n 0 : ℤ) * (-7 : ℤ) ^ 0 +
          ∑ j ∈ Finset.range ((n + 1) / 2),
            (Nat.choose n (2 * (j + 1)) : ℤ) * (-7 : ℤ) ^ (j + 1) := by
        rw [Finset.sum_range_succ']
        ring
      rw [← h1, hshift, hshift_n]
      have hmul :
          -7 * ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j =
          ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ (j + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      have hcomb :
          (Nat.choose n 0 : ℤ) * (-7 : ℤ) ^ 0 +
            ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * (j + 1)) : ℤ) * (-7 : ℤ) ^ (j + 1) -
          7 * ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j =
          (Nat.choose n 0 : ℤ) * (-7 : ℤ) ^ 0 +
            ∑ j ∈ Finset.range ((n + 1) / 2),
              ((Nat.choose n (2 * (j + 1)) : ℤ) + (Nat.choose n (2 * j + 1) : ℤ)) * (-7 : ℤ) ^ (j + 1) := by
        have : -7 * ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j =
            -(7 * ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j) := by ring
        rw [show (Nat.choose n 0 : ℤ) * (-7 : ℤ) ^ 0 +
              ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * (j + 1)) : ℤ) * (-7 : ℤ) ^ (j + 1) -
            7 * ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j =
            (Nat.choose n 0 : ℤ) * (-7 : ℤ) ^ 0 +
              (∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * (j + 1)) : ℤ) * (-7 : ℤ) ^ (j + 1) +
              (-7 * ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j)) by ring]
        rw [hmul, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hcomb]
      simp only [Nat.choose_zero_right, pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hpasc : Nat.choose (n + 1) (2 * (j + 1)) =
          Nat.choose n (2 * j + 1) + Nat.choose n (2 * (j + 1)) := by
        have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [this, Nat.choose_succ_succ]
      rw [hpasc]
      push_cast
      ring
    · -- Odd indices for n + 1
      have hlen1 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      rw [hlen1]
      have h2 :
          ∑ j ∈ Finset.range (n / 2 + 1), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j =
          ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h1' : (m + m) / 2 + 1 = (m + m + 1) / 2 + 1 := by omega
          rw [h1', Finset.sum_range_succ]
          have hgt : m + m < 2 * ((m + m + 1) / 2) + 1 := by omega
          simp [hchoose_zero _ hgt]
        · have : (2 * m + 1) / 2 + 1 = (2 * m + 1 + 1) / 2 := by omega
          rw [this]
      rw [← h2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ]
      push_cast
      ring

private lemma bSeq_binom {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℤ) ^ (n - 1) * bSeq n =
    ∑ j ∈ Finset.range ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
  rw [← (cd_eq_ab n hn).2, (cd_binom n).2]

/- ### Step 4: 7-adic valuation of factorials and LTE for `2^(3 * 7^r) - 1` -/

private lemma fact_v7_step (m : ℕ) :
    (m.factorial).factorization 7 = m / 7 + ((m / 7).factorial).factorization 7 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, ih]
    by_cases h7 : 7 ∣ m + 1
    · obtain ⟨q, hq⟩ := h7
      have hqpos : 1 ≤ q := by omega
      have hdiv1 : (m + 1) / 7 = q := by omega
      have hdiv0 : m / 7 = q - 1 := by omega
      rw [hdiv1, hdiv0, Nat.succ_eq_add_one, hq]
      have hmul : (7 * q).factorization 7 = 1 + q.factorization 7 := by
        rw [Nat.factorization_mul (by decide : 7 ≠ 0) (by omega : q ≠ 0), Finsupp.add_apply,
          Nat.Prime.factorization_self (by decide : Nat.Prime 7)]
      have hfq : (q.factorial).factorization 7 =
          q.factorization 7 + ((q - 1).factorial).factorization 7 := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
          show q - 1 + 1 = q by omega]
      omega
    · have hdiv : (m + 1) / 7 = m / 7 := by omega
      have hv0 : (m + 1).factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd h7
      rw [hdiv, hv0, zero_add]

private lemma fact_v7_bound (m : ℕ) (hm : 1 ≤ m) :
    6 * (m.factorial).factorization 7 < m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [fact_v7_step]
    by_cases hlt : m < 7
    · have h0 : m / 7 = 0 := by omega
      rw [h0]
      simp
      omega
    · have hq1 : 1 ≤ m / 7 := by omega
      have hqm : m / 7 < m := by omega
      have hih := ih (m / 7) hqm hq1
      omega

private lemma fact_v7_lt_j {j : ℕ} (hj : 1 ≤ j) :
    ((2 * j + 1).factorial).factorization 7 < j := by
  have h := fact_v7_bound (2 * j + 1) (by omega)
  omega

private lemma pow_two_three_seven_dvd (r : ℕ) :
    (7 : ℤ) ^ (r + 1) ∣ (2 : ℤ) ^ (3 * 7 ^ r) - 1 := by
  induction r with
  | zero =>
    norm_num
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih
    have heq : (2 : ℤ) ^ (3 * 7 ^ r) = 1 + (7 : ℤ) ^ (r + 1) * q := by linarith
    have hpow : (2 : ℤ) ^ (3 * 7 ^ (r + 1)) = ((2 : ℤ) ^ (3 * 7 ^ r)) ^ 7 := by
      rw [← pow_mul]
      congr 1
      rw [pow_succ]
      ring
    rw [hpow, heq]
    set t : ℤ := (7 : ℤ) ^ (r + 1)
    have h7t : (7 : ℤ) ^ (r + 2) = 7 * t := by
      dsimp [t]
      rw [pow_succ']
    have h7t2 : (7 : ℤ) ^ (r + 2) ∣ t ^ 2 := by
      rw [h7t, sq]
      have h7d : (7 : ℤ) ∣ t := dvd_pow_self 7 (by omega)
      exact mul_dvd_mul h7d (dvd_refl t)
    have hexp :
        (1 + t * q) ^ 7 - 1 =
        (7 * t) * q + t ^ 2 * (21 * q ^ 2 + 35 * t * q ^ 3 + 35 * t ^ 2 * q ^ 4 +
          21 * t ^ 3 * q ^ 5 + 7 * t ^ 4 * q ^ 6 + t ^ 5 * q ^ 7) := by ring
    rw [hexp]
    exact dvd_add ⟨q, by rw [h7t]⟩ (dvd_mul_of_dvd_left h7t2 _)

/- ### Integer falling factorials (avoiding `Nat` subtraction truncation) -/

private def intDescFact (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => intDescFact x k * (x - k)

private lemma intDescFact_eq_nat (n k : ℕ) :
    intDescFact (n : ℤ) k = (Nat.descFactorial n k : ℤ) := by
  induction k with
  | zero => simp [intDescFact]
  | succ k ih =>
    rw [intDescFact, ih, Nat.descFactorial_succ]
    by_cases hk : k ≤ n
    · push_cast [hk]
      ring
    · have h0 : Nat.descFactorial n k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h1 : n - k = 0 := by omega
      simp [h0, h1]

private lemma intDescFact_sub_dvd (x y : ℤ) (k : ℕ) (M : ℤ) (h : M ∣ x - y) :
    M ∣ intDescFact x k - intDescFact y k := by
  induction k with
  | zero => simp [intDescFact]
  | succ k ih =>
    rw [intDescFact, intDescFact]
    have hsplit : intDescFact x k * (x - k) - intDescFact y k * (y - k) =
        (intDescFact x k - intDescFact y k) * (x - k) + intDescFact y k * (x - y) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right h _)

private lemma choose_term_diff_dvd {n m j r : ℕ} (hj : 1 ≤ j)
    (hr : (7 : ℤ) ^ r ∣ (n : ℤ) - m) :
    (7 : ℤ) ^ (r + 1) ∣ ((Nat.choose n (2 * j + 1) : ℤ) - (Nat.choose m (2 * j + 1) : ℤ)) * (-7 : ℤ) ^ j := by
  set k := 2 * j + 1
  have hdesc_n : (k.factorial : ℤ) * (Nat.choose n k : ℤ) = (Nat.descFactorial n k : ℤ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hdesc_m : (k.factorial : ℤ) * (Nat.choose m k : ℤ) = (Nat.descFactorial m k : ℤ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m k).symm
  have hdiff : (7 : ℤ) ^ r ∣ (k.factorial : ℤ) * ((Nat.choose n k : ℤ) - (Nat.choose m k : ℤ)) := by
    have heq : (k.factorial : ℤ) * ((Nat.choose n k : ℤ) - (Nat.choose m k : ℤ)) =
        intDescFact (n : ℤ) k - intDescFact (m : ℤ) k := by
      rw [intDescFact_eq_nat, intDescFact_eq_nat, mul_sub, hdesc_n, hdesc_m]
    rw [heq]
    exact intDescFact_sub_dvd (n : ℤ) (m : ℤ) k ((7 : ℤ) ^ r) hr
  have hmul7 : (7 : ℤ) ^ (r + j) ∣ (k.factorial : ℤ) *
      (((Nat.choose n k : ℤ) - (Nat.choose m k : ℤ)) * (-7 : ℤ) ^ j) := by
    have hpow7 : (7 : ℤ) ^ j ∣ (-7 : ℤ) ^ j := by
      rw [show (-7 : ℤ) = (-1) * 7 by ring, mul_pow]
      exact dvd_mul_left _ _
    have := mul_dvd_mul hdiff hpow7
    rw [← pow_add] at this
    have heq : (k.factorial : ℤ) * ((Nat.choose n k : ℤ) - (Nat.choose m k : ℤ)) * (-7 : ℤ) ^ j =
        (k.factorial : ℤ) * (((Nat.choose n k : ℤ) - (Nat.choose m k : ℤ)) * (-7 : ℤ) ^ j) := by ring
    rwa [heq] at this
  set v := k.factorial.factorization 7
  have hv_lt : v < j := fact_v7_lt_j hj
  have hpow_dvd : 7 ^ v ∣ k.factorial := Nat.ordProj_dvd k.factorial 7
  obtain ⟨q, hq⟩ := hpow_dvd
  have hq_not7 : ¬ (7 ∣ q) := by
    intro h7q
    have h1 : 7 ^ (v + 1) ∣ k.factorial := by
      obtain ⟨q', rfl⟩ := h7q
      exact ⟨q', by rw [hq, pow_succ]; ring⟩
    have h2 : v + 1 ≤ v :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 7)
        (Nat.factorial_ne_zero k)).mp h1
    omega
  have hcop : IsCoprime ((7 : ℤ) ^ (r + 1)) (q : ℤ) := by
    apply IsCoprime.pow_left
    have hnat : Nat.Coprime 7 q := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hq_not7
    exact_mod_cast hnat.isCoprime
  have hqz : (k.factorial : ℤ) = (7 : ℤ) ^ v * (q : ℤ) := by exact_mod_cast hq
  have hle : r + 1 + v ≤ r + j := by omega
  have hstep : (7 : ℤ) ^ (r + 1 + v) ∣ (7 : ℤ) ^ v * ((q : ℤ) *
      (((Nat.choose n k : ℤ) - (Nat.choose m k : ℤ)) * (-7 : ℤ) ^ j)) := by
    have h1 := dvd_trans (pow_dvd_pow (7 : ℤ) hle) hmul7
    rw [hqz, mul_assoc] at h1
    exact h1
  rw [pow_add] at hstep
  have hcancel : (7 : ℤ) ^ (r + 1) ∣ (q : ℤ) *
      (((Nat.choose n k : ℤ) - (Nat.choose m k : ℤ)) * (-7 : ℤ) ^ j) := by
    obtain ⟨w, hw⟩ := hstep
    refine ⟨w, ?_⟩
    have hne : ((7 : ℤ) ^ v) ≠ 0 := by positivity
    have : (7 : ℤ) ^ v * ((q : ℤ) * (((Nat.choose n k : ℤ) - (Nat.choose m k : ℤ)) * (-7 : ℤ) ^ j)) =
        (7 : ℤ) ^ v * ((7 : ℤ) ^ (r + 1) * w) := by linarith
    exact mul_left_cancel₀ hne this
  exact hcop.dvd_of_dvd_mul_left hcancel

private lemma bSeq_unique_mod21 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (heq : bSeq n = bSeq m) (hmod : (21 : ℤ) ∣ (n : ℤ) - m) : n = m := by
  by_contra hne
  set d : ℕ := Int.natAbs ((n : ℤ) - m)
  have hd_pos : 0 < d := Int.natAbs_pos.mpr (by omega)
  have h21d : 21 ∣ d := Int.natCast_dvd.mp hmod
  have h3d : 3 ∣ d := dvd_trans (by decide : 3 ∣ 21) h21d
  have h7d : 7 ∣ d := dvd_trans (by decide : 7 ∣ 21) h21d
  set r : ℕ := d.factorization 7
  have hr_pos : 1 ≤ r :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 7) hd_pos.ne').mp (by simpa using h7d)
  have h7r_d : 7 ^ r ∣ d := Nat.ordProj_dvd d 7
  have h3_7r_d : 3 * 7 ^ r ∣ d := by
    have hcop : Nat.Coprime 3 (7 ^ r) := Nat.Coprime.pow_right r (by decide)
    exact hcop.mul_dvd_of_dvd_of_dvd h3d h7r_d
  have h7r_sub : (7 : ℤ) ^ r ∣ (n : ℤ) - m := by
    have := Int.natCast_dvd.mpr h7r_d
    simpa [d] using this
  -- 1. Show 7^(r+1) ∣ 2^(n-1)*bSeq n - 2^(m-1)*bSeq m
  have hlhs : (7 : ℤ) ^ (r + 1) ∣ (2 : ℤ) ^ (n - 1) * bSeq n - (2 : ℤ) ^ (m - 1) * bSeq m := by
    rw [heq, ← sub_mul]
    apply dvd_mul_of_dvd_left
    have hpow_d : (7 : ℤ) ^ (r + 1) ∣ (2 : ℤ) ^ d - 1 := by
      obtain ⟨t, ht⟩ := h3_7r_d
      rw [ht, pow_mul]
      exact dvd_trans (pow_two_three_seven_dvd r) (sub_one_dvd_pow_sub_one _ t)
    rcases le_total m n with hmn | hnm
    · have hd_eq : n - 1 = (m - 1) + d := by dsimp [d]; omega
      have hfactor : (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ (m - 1) * ((2 : ℤ) ^ d - 1) := by
        rw [hd_eq, pow_add]; ring
      rw [hfactor]
      exact dvd_mul_of_dvd_right hpow_d _
    · have hd_eq : m - 1 = (n - 1) + d := by dsimp [d]; omega
      have hfactor : (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ (m - 1) = -((2 : ℤ) ^ (n - 1) * ((2 : ℤ) ^ d - 1)) := by
        rw [hd_eq, pow_add]; ring
      rw [hfactor]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hpow_d _)
  -- 2. Expand both sides via bSeq_binom up to a common bound K
  set K := max ((n + 1) / 2) ((m + 1) / 2)
  have hK_pos : 1 ≤ K := by omega
  have hpad : ∀ x, 1 ≤ x → (x + 1) / 2 ≤ K →
      ∑ j ∈ Finset.range ((x + 1) / 2), (Nat.choose x (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j =
      ∑ j ∈ Finset.range K, (Nat.choose x (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
    intro x _ hle
    apply Finset.sum_subset (Finset.range_mono hle)
    intro j _ hjnot
    rw [Finset.mem_range] at hjnot
    have hgt : x < 2 * j + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  have hdiff_eq :
      (2 : ℤ) ^ (n - 1) * bSeq n - (2 : ℤ) ^ (m - 1) * bSeq m =
      ((n : ℤ) - m) +
      ∑ j ∈ Finset.Ico 1 K,
        ((Nat.choose n (2 * j + 1) : ℤ) - (Nat.choose m (2 * j + 1) : ℤ)) * (-7 : ℤ) ^ j := by
    rw [bSeq_binom hn, bSeq_binom hm, hpad n hn (le_max_left _ _), hpad m hm (le_max_right _ _),
      ← Finset.sum_sub_distrib]
    have hsplit : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have htail : (7 : ℤ) ^ (r + 1) ∣ ∑ j ∈ Finset.Ico 1 K,
      ((Nat.choose n (2 * j + 1) : ℤ) - (Nat.choose m (2 * j + 1) : ℤ)) * (-7 : ℤ) ^ j := by
    apply Finset.dvd_sum
    intro j hj
    exact choose_term_diff_dvd (Finset.mem_Ico.mp hj).1 h7r_sub
  have h7r1_sub : (7 : ℤ) ^ (r + 1) ∣ (n : ℤ) - m := by
    rw [hdiff_eq] at hlhs
    exact (dvd_add_left htail).mp hlhs
  have h7r1_d : 7 ^ (r + 1) ∣ d := by
    have := Int.natCast_dvd.mp h7r1_sub
    simpa [d] using this
  have hle : r + 1 ≤ r :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 7) hd_pos.ne').mp h7r1_d
  omega

private lemma bSeq_neg_one_mod7 {n : ℕ} (hn : 1 ≤ n) (hb : bSeq n = -1) :
    (7 : ℤ) ∣ (2 : ℤ) ^ (n - 1) + (n : ℤ) := by
  have hbin := bSeq_binom hn
  rw [hb, mul_neg_one] at hbin
  have hK : 1 ≤ (n + 1) / 2 := by omega
  have hsplit : Finset.range ((n + 1) / 2) = insert 0 (Finset.Ico 1 ((n + 1) / 2)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hbin
  simp only [Nat.mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one] at hbin
  have htail : (7 : ℤ) ∣ ∑ j ∈ Finset.Ico 1 ((n + 1) / 2),
      (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
    apply Finset.dvd_sum
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have h7 : (7 : ℤ) ∣ (-7 : ℤ) ^ j := by
      rw [show j = (j - 1) + 1 by omega, pow_succ]
      exact ⟨-((-7 : ℤ) ^ (j - 1)), by ring⟩
    exact dvd_mul_of_dvd_right h7 _
  have heq : (2 : ℤ) ^ (n - 1) + (n : ℤ) =
      -(∑ j ∈ Finset.Ico 1 ((n + 1) / 2), (Nat.choose n (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j) := by
    linarith
  rw [heq]
  exact dvd_neg.mpr htail

private lemma bSeq_val_3 : bSeq 3 = -1 := by decide
private lemma bSeq_val_5 : bSeq 5 = -1 := by decide
private lemma bSeq_val_13 : bSeq 13 = -1 := by decide

theorem main_h1 : H1 := by
  intro u k hodd hu7 hk7 heq
  -- Step 1: Rule out even k
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | h
    · exfalso
      have ht : 4 ≤ t := by omega
      have hpow : 2 ^ (t + t) = (2 ^ t) ^ 2 := by rw [pow_add, sq]
      rw [hpow] at heq
      have h2t : 16 ≤ 2 ^ t := by
        calc 16 = 2 ^ 4 := by decide
             _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
      have hlt : u < 2 ^ t := by nlinarith
      have hfac : (2 ^ t - u) * (2 ^ t + u) = 7 := by
        zify [hlt.le]
        nlinarith
      have hge : 1 ≤ 2 ^ t - u := by omega
      nlinarith
    · exact h
  set n : ℕ := k - 2
  have hn_eq : k = n + 2 := by omega
  have hn5 : 5 ≤ n := by omega
  have hn_odd : Odd n := by
    obtain ⟨t, ht⟩ := hk_odd
    exact ⟨t - 1, by omega⟩
  -- Step 2: Factor in O7
  obtain ⟨m, rfl⟩ := hodd
  let α : O7 := ⟨(m : ℤ), 1⟩
  have hnorm : α.norm = 2 ^ n := by
    unfold O7.norm α
    have heqz : ((2 * m + 1 : ℕ) : ℤ) ^ 2 + 7 = (2 : ℤ) ^ k := by exact_mod_cast heq
    rw [hn_eq, pow_add] at heqz
    push_cast at heqz
    linarith
  have hprim : ¬ (2 ∣ α.a ∧ 2 ∣ α.b) := by
    rintro ⟨_, h2⟩
    change (2 : ℤ) ∣ 1 at h2
    omega
  have hfac := O7.factor_two_pow n α hnorm hprim
  have hb_abs : bSeq n = 1 ∨ bSeq n = -1 := by
    rcases hfac with h | h | h | h
    · left
      have := congrArg O7.b h
      simpa [α, bSeq] using this.symm
    · right
      have := congrArg O7.b h
      simp only [α, O7.neg] at this
      change (ω.pow n).b = -1
      omega
    · right
      have := congrArg O7.b h
      rw [← O7.conj_pow_ω] at this
      simp only [α, O7.conj] at this
      change (ω.pow n).b = -1
      omega
    · left
      have := congrArg O7.b h
      rw [← O7.conj_pow_ω] at this
      simp only [α, O7.neg, O7.conj] at this
      change (ω.pow n).b = 1
      omega
  -- Step 3: Rule out bSeq n = 1 using mod 4
  have hb_neg : bSeq n = -1 := by
    rcases hb_abs with h1 | hneg
    · exact (bSeq_ne_one_of_odd_ge3 hn_odd (by omega) h1).elim
    · exact hneg
  -- Step 4: Determine n mod 21 from 2^(n-1) + n ≡ 0 (mod 7)
  have hmod7 : (7 : ℤ) ∣ (2 : ℤ) ^ (n - 1) + (n : ℤ) := bSeq_neg_one_mod7 (by omega) hb_neg
  have hmod21 : (21 : ℤ) ∣ (n : ℤ) - 3 ∨ (21 : ℤ) ∣ (n : ℤ) - 5 ∨ (21 : ℤ) ∣ (n : ℤ) - 13 := by
    have h2pow : (2 : ℤ) ^ (n - 1) % 7 = (2 : ℤ) ^ ((n - 1) % 3) % 7 := by
      have hdiv : n - 1 = 3 * ((n - 1) / 3) + (n - 1) % 3 := (Nat.div_add_mod (n - 1) 3).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      have h8 : ((2 : ℤ) ^ 3) ^ ((n - 1) / 3) % 7 = 1 := by
        have h8' : ∀ t : ℕ, (8 : ℤ) ^ t % 7 = 1 := by
          intro t
          induction t with
          | zero => decide
          | succ t ih => rw [pow_succ, Int.mul_emod, ih]; decide
        simpa [show (2 : ℤ) ^ 3 = 8 by decide] using h8' ((n - 1) / 3)
      rw [Int.mul_emod, h8, one_mul, Int.emod_emod]
    have hsum7 : ((2 : ℤ) ^ (n - 1) + (n : ℤ)) % 7 = 0 := Int.emod_eq_zero_of_dvd hmod7
    have hr3 : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
    rcases hr3 with h0 | h1 | h2
    · -- n ≡ 1 (mod 3), 2^(n-1) ≡ 1 (mod 7) -> n ≡ 6 (mod 7) -> n ≡ 13 (mod 21)
      rw [h0] at h2pow
      have h2m : (2 : ℤ) ^ (n - 1) % 7 = 1 := by simpa using h2pow
      have hn7 : (n : ℤ) % 7 = 6 := by omega
      have hn3 : (n : ℤ) % 3 = 1 := by omega
      right; right
      omega
    · -- n ≡ 2 (mod 3), 2^(n-1) ≡ 2 (mod 7) -> n ≡ 5 (mod 7) -> n ≡ 5 (mod 21)
      rw [h1] at h2pow
      have h2m : (2 : ℤ) ^ (n - 1) % 7 = 2 := by simpa using h2pow
      have hn7 : (n : ℤ) % 7 = 5 := by omega
      have hn3 : (n : ℤ) % 3 = 2 := by omega
      right; left
      omega
    · -- n ≡ 0 (mod 3), 2^(n-1) ≡ 4 (mod 7) -> n ≡ 3 (mod 7) -> n ≡ 3 (mod 21)
      rw [h2] at h2pow
      have h2m : (2 : ℤ) ^ (n - 1) % 7 = 4 := by simpa using h2pow
      have hn7 : (n : ℤ) % 7 = 3 := by omega
      have hn3 : (n : ℤ) % 3 = 0 := by omega
      left
      omega
  -- Step 5: 7-adic uniqueness forces n ∈ {3, 5, 13}, so n = 5 or n = 13
  rcases hmod21 with h3 | h5 | h13
  · have := bSeq_unique_mod21 (by omega) (by decide) (hb_neg.trans bSeq_val_3.symm) h3
    omega
  · have hn_val : n = 5 := bSeq_unique_mod21 (by omega) (by decide) (hb_neg.trans bSeq_val_5.symm) h5
    left
    have hk_val : k = 7 := by omega
    rw [hk_val] at heq
    have hm_val : m = 5 := by nlinarith
    exact ⟨by omega, hk_val⟩
  · have hn_val : n = 13 := bSeq_unique_mod21 (by omega) (by decide) (hb_neg.trans bSeq_val_13.symm) h13
    right
    have hk_val : k = 15 := by omega
    rw [hk_val] at heq
    have hm_val : m = 90 := by nlinarith
    exact ⟨by omega, hk_val⟩

end RamanujanNagellR3H1

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R3.H1 :=
  RamanujanNagellR3H1.main_h1
