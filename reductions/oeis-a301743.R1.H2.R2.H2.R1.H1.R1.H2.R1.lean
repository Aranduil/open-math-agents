import OMAReductions.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# A301743. Rare exceptional trailing zeroes on the finite-queue branch from sub-square-root valuations and bounded ultra-high multiplicity

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The exceptional trailing-zeroes target is from
`OMAReductions.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1` (PR #403421), building on
PR #400172 and @bjquinn (PR #385781).

Reduces `OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1.H2` (at most `Q * R` post-seed
sampled values in `[12, Q^2)` divisible by `10 ^ (Q / R)`) to two scale-free,
mutually independent hypotheses:
1. `H1`: eventual sub-square-root trailing-zero exponent (`v10 (a n) < √n`),
   which resolves `b = 2` directly and caps the number of distinct valuations
   in `[12, Q^2)` at `Q` for `b ≥ 3` (insufficient alone for any `b ≥ 3`).
2. `H2`: bounded constant multiplicity of ultra-high trailing-zero valuations —
   there exist `C, N₀` such that for all `N ≥ N₀` and `t` with `N^2 ≤ 10^t`,
   at most `C` indices in `[12, N)` have `v10 (a i) = t` (insufficient alone,
   as `a i = 10 ^ i` satisfies `H2` with `C = 1` while violating the target).
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a301743
open scoped Classical

private theorem le_v10_of_pow_ten_dvd {x t : ℕ} (hx : 0 < x) (h : 10 ^ t ∣ x) :
    t ≤ min (x.factorization 2) (x.factorization 5) := by
  have h2 : 2 ^ t ∣ x := (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) t).trans h
  have h5 : 5 ^ t ∣ x := (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) t).trans h
  exact le_min
    ((Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp h2)
    ((Nat.prime_five.pow_dvd_iff_le_factorization hx.ne').mp h5)

private theorem pow_ten_v10_dvd (x : ℕ) :
    10 ^ min (x.factorization 2) (x.factorization 5) ∣ x := by
  let t := min (x.factorization 2) (x.factorization 5)
  have h2 : 2 ^ t ∣ x :=
    (Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd x 2)
  have h5 : 5 ^ t ∣ x :=
    (Nat.pow_dvd_pow 5 (min_le_right _ _)).trans (Nat.ordProj_dvd x 5)
  have hcop : Nat.Coprime (2 ^ t) (5 ^ t) :=
    Nat.Coprime.pow t t (by decide : Nat.Coprime 2 5)
  have hmul : 2 ^ t * 5 ^ t ∣ x := hcop.mul_dvd_of_dvd_of_dvd h2 h5
  simpa only [← mul_pow, show (2 : ℕ) * 5 = 10 by decide] using hmul

private theorem bernoulli_nat (r n : ℕ) : (r + n) * r ^ n ≤ r * (r + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      (r + (n + 1)) * (r ^ n * r)
          = (r * (r + (n + 1))) * r ^ n := by ring
      _ ≤ ((r + 1) * (r + n)) * r ^ n := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (r + 1) * ((r + n) * r ^ n) := by ring
      _ ≤ (r + 1) * (r * (r + 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = r * ((r + 1) ^ n * (r + 1)) := by ring

private theorem sq_le_two_pow {q : ℕ} (hq : 4 ≤ q) : q * q ≤ 2 ^ q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 4 + (m + 1) = (4 + m) + 1 by omega, pow_succ]
    nlinarith

private theorem exp_ratio_beats_linear {b k : ℕ} (hb : 1 < b)
    (hk : (b - 1) * (8 * b * b + 4) ≤ k) :
    4 * b * k ≤ b ^ k / (b - 1) ^ k := by
  let r := b - 1
  have hr_pos : 1 ≤ r := by omega
  have hb_eq : r + 1 = b := by omega
  have h2r : 2 * r ^ r ≤ b ^ r := by
    have h1 := bernoulli_nat r r
    rw [hb_eq] at h1
    have h2 : (2 * r ^ r) * r ≤ b ^ r * r := by
      calc
        (2 * r ^ r) * r = (r + r) * r ^ r := by ring
        _ ≤ r * b ^ r := h1
        _ = b ^ r * r := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  let q := k / r
  let rem := k % r
  have hk_eq : k = r * q + rem := by
    dsimp only [q, rem]
    exact (Nat.div_add_mod k r).symm
  have hrem_lt : rem < r := Nat.mod_lt k (by omega)
  have hq_ge : 8 * b * b + 4 ≤ q :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [r, Nat.mul_comm] using hk)
  have h2q_pow : 2 ^ q * r ^ k ≤ b ^ k := by
    have hbase : 2 ^ q * r ^ (r * q) ≤ b ^ (r * q) := by
      calc
        2 ^ q * r ^ (r * q) = 2 ^ q * (r ^ r) ^ q := by rw [pow_mul]
        _ = (2 * r ^ r) ^ q := by rw [mul_pow]
        _ ≤ (b ^ r) ^ q := Nat.pow_le_pow_left h2r q
        _ = b ^ (r * q) := by rw [← pow_mul]
    have hrem_pow : r ^ rem ≤ b ^ rem := Nat.pow_le_pow_left (by omega) rem
    rw [hk_eq, pow_add, pow_add]
    calc
      2 ^ q * (r ^ (r * q) * r ^ rem) = (2 ^ q * r ^ (r * q)) * r ^ rem := by ring
      _ ≤ b ^ (r * q) * b ^ rem := Nat.mul_le_mul hbase hrem_pow
  have hk_lt_bq : k ≤ b * (q + 1) := by
    have : r * q + rem ≤ b * (q + 1) := by nlinarith
    omega
  have hlin_le_2q : 4 * b * k ≤ 2 ^ q := by
    have hsq := sq_le_two_pow (q := q) (by omega)
    have h1 : 4 * b * k ≤ 4 * b * (b * (q + 1)) := Nat.mul_le_mul_left _ hk_lt_bq
    have h2 : 4 * b * (b * (q + 1)) ≤ q * q := by nlinarith
    exact (h1.trans h2).trans hsq
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr
    ((Nat.mul_le_mul_right (r ^ k) hlin_le_2q).trans h2q_pow)

/-- Eventual sub-square-root trailing-zero exponent: `v10 (a n) < √n`. -/
def H1 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    ∃ N₀, ∀ n ≥ N₀, ∀ t, 10 ^ t ∣ a n → t * t < n

/-- Bounded constant multiplicity of ultra-high trailing-zero valuations:
there exist `C, N₀` such that for all `N ≥ N₀` and `t` with `N^2 ≤ 10^t`,
at most `C` indices in `[12, N)` have `v10 (a i) = t`. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    ∃ M₀ N₀, ∀ N ≥ N₀, ∀ t, N * N ≤ 10 ^ t →
      ((Finset.Ico 12 N).filter (fun i =>
        min ((a i).factorization 2) ((a i).factorization 5) = t)).card ≤ M₀

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro hsqrt hmult a seed law b hb
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  obtain ⟨N1, hN1⟩ := hsqrt a seed law
  obtain ⟨C, N2, hN2⟩ := hmult a seed law
  let T1 := (Finset.range N1).sup (fun i => v10 (a i))
  refine ⟨max (max N1 N2) (max (max (T1 + 1) C) ((b - 1) * (8 * b * b + 4) + 12)), ?_⟩
  intro k hk
  let Q := b ^ k
  let R := (b - 1) ^ k
  let N := Q * Q
  let M := Q / R
  let V := (Finset.Ico 12 N).image a
  let Z := V.filter (fun x => 10 ^ M ∣ x)
  change Z.card ≤ Q * R
  have hk_lt_Q : k < Q := Nat.lt_pow_self hb
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow k b (by omega)
  have hN1_le_k : N1 ≤ k := ((le_max_left N1 N2).trans (le_max_left _ _)).trans hk
  have hk_le_N : k ≤ N := hk_lt_Q.le.trans (Nat.le_mul_of_pos_right Q hQ_pos)
  have hN2_le_N : N2 ≤ N :=
    ((le_max_right N1 N2).trans (le_max_left _ _)).trans (hk.trans hk_le_N)
  have hT1_lt_Q : T1 < Q := by
    have h1 : T1 + 1 ≤ k :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hk
    omega
  have hC_le_k : C ≤ k :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hk
  have hk_exp : (b - 1) * (8 * b * b + 4) ≤ k := by
    have h1 : (b - 1) * (8 * b * b + 4) + 12 ≤ k :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    omega
  have hpos_ge12 : ∀ i ≥ 12, 0 < a i := by
    intro i hi
    cases i with
    | zero => omega
    | succ n =>
      obtain ⟨_, _, _, ⟨hpos, _, _⟩, _⟩ := law n (by omega)
      exact hpos
  let ZI := (Finset.Ico 12 N).filter (fun i => 10 ^ M ∣ a i)
  have hZ_sub : Z ⊆ ZI.image a := by
    intro x hx
    obtain ⟨hxV, hdvd⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxV
    exact Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨hi, hdvd⟩)
  have hZ_le_ZI : Z.card ≤ ZI.card :=
    (Finset.card_le_card hZ_sub).trans Finset.card_image_le
  by_cases hb2 : b = 2
  · have hR1 : R = 1 := by simp [R, hb2]
    have hMQ : M = Q := by simp [M, hR1]
    have hZI_sub : ZI ⊆ Finset.range N1 := by
      intro i hi
      obtain ⟨hi_ico, hdvd⟩ := Finset.mem_filter.mp hi
      have hiN : i < Q * Q := (Finset.mem_Ico.mp hi_ico).2
      rw [hMQ] at hdvd
      refine Finset.mem_range.mpr ?_
      by_contra! hge
      have hsq := hN1 i hge Q hdvd
      omega
    have hZI_le : ZI.card ≤ N1 := (Finset.card_le_card hZI_sub).trans (by simp)
    rw [hR1, Nat.mul_one]
    omega
  · have hbm1 : 1 < b - 1 := by omega
    have hC_le_R : C ≤ R := hC_le_k.trans (Nat.lt_pow_self hbm1).le
    have h4bk_le_M : 4 * b * k ≤ M := exp_ratio_beats_linear hb hk_exp
    have hNN_le_10M : N * N ≤ 10 ^ M := by
      have hb_le_10b : b ≤ 10 ^ b := (Nat.lt_pow_self (by decide : 1 < 10)).le
      have hNN_eq : N * N = b ^ (4 * k) := by
        dsimp only [N, Q]
        rw [show 4 * k = k + k + k + k by ring, pow_add, pow_add, pow_add]
        ring
      calc
        N * N = b ^ (4 * k) := hNN_eq
        _ ≤ (10 ^ b) ^ (4 * k) := Nat.pow_le_pow_left hb_le_10b (4 * k)
        _ = 10 ^ (b * (4 * k)) := by rw [← pow_mul]
        _ = 10 ^ (4 * b * k) := by rw [show b * (4 * k) = 4 * b * k by ring]
        _ ≤ 10 ^ M := Nat.pow_le_pow_right (by decide) h4bk_le_M
    have hZI_maps : ∀ i ∈ ZI, v10 (a i) ∈ Finset.range Q := by
      intro i hi
      have hi_ico := (Finset.mem_filter.mp hi).1
      have hiN : i < N := (Finset.mem_Ico.mp hi_ico).2
      refine Finset.mem_range.mpr ?_
      by_cases hlt : i < N1
      · have hle : v10 (a i) ≤ T1 :=
          Finset.le_sup (f := fun j => v10 (a j)) (Finset.mem_range.mpr hlt)
        omega
      · have hdvd : 10 ^ v10 (a i) ∣ a i := pow_ten_v10_dvd (a i)
        have hsq := hN1 i (by omega) (v10 (a i)) hdvd
        have hsqN : v10 (a i) * v10 (a i) < Q * Q := hsq.trans hiN
        by_contra! hge
        have := Nat.mul_le_mul hge hge
        omega
    have hfib : ZI.card = ∑ t ∈ Finset.range Q, (ZI.filter (fun i => v10 (a i) = t)).card :=
      Finset.card_eq_sum_card_fiberwise hZI_maps
    have hsum_le : ∑ t ∈ Finset.range Q, (ZI.filter (fun i => v10 (a i) = t)).card ≤
        ∑ _t ∈ Finset.range Q, C := by
      apply Finset.sum_le_sum
      intro t _
      by_cases htM : t < M
      · have hempty : ZI.filter (fun i => v10 (a i) = t) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi hvt
          have hi_ico := (Finset.mem_filter.mp hi).1
          have hi_dvd := (Finset.mem_filter.mp hi).2
          have hM_le : M ≤ v10 (a i) :=
            le_v10_of_pow_ten_dvd (hpos_ge12 i (Finset.mem_Ico.mp hi_ico).1) hi_dvd
          omega
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le C
      · have h10_ge : N * N ≤ 10 ^ t :=
          hNN_le_10M.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have hsub : ZI.filter (fun i => v10 (a i) = t) ⊆
            (Finset.Ico 12 N).filter (fun i => v10 (a i) = t) := by
          intro i hi
          obtain ⟨hiZ, hvt⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiZ).1, hvt⟩
        exact (Finset.card_le_card hsub).trans (hN2 N hN2_le_N t h10_ge)
    have hZI_le_QC : ZI.card ≤ Q * C := by
      rw [hfib]
      exact hsum_le.trans (by simp)
    exact (hZ_le_ZI.trans hZI_le_QC).trans (Nat.mul_le_mul_left Q hC_le_R)

end OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1_H2_R1
