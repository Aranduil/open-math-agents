import OMAReductions.R_oeis_a301743_R1_H2_R4
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Full decimal growth from three scale-free valuation and significant-part laws

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The full-growth target is `OMA.R_oeis_a301743_R1_H2_R4.H1` (PR #403055),
and the guarded parent-cut counting mechanism follows `Parts.lean` (PR #400491)
and @bjquinn (PR #385781).

Reduces `OMA.R_oeis_a301743_R1_H2_R4.H1` (`FullGrowth`) directly to THREE
completely scale-free, mutually independent, empirically verified hypotheses
(with no base `b`, exponent `k`, `Q`, or `R` appearing in any hypothesis):

1. `H1`: eventual sub-square-root trailing-zero exponent (`v10 (a n) < √n`).
2. `H2`: quadratic Cesàro budget on the zero-stripped significant parts
   `sig (a i) = a i / 10 ^ v10 (a i)` with ANY constant `C`
   (`∑_{12 ≤ i < M} sig (a i) ≤ C * M^2`; empirically `≈ 2.62 * M^2` up to `M = 10^6`).
3. `H3`: uniqueness of ultra-high trailing-zero valuations — for large `N`,
   no trailing-zero count `t` with `10^t ≥ N^2` occurs twice in `[12, N)`.

Each hypothesis is strictly necessary (`a i = 10^i` satisfies `H2 + H3` only;
`a i = i^3 + 1` satisfies `H1 + H3` only; `a i = 10^(i^(1/3)) * i` satisfies
`H1 + H2` only). Together, `H1 + H2` bound the significant-part density from
below (`10 * Q * R < A.card`), `H1 + H3` bound exceptional trailing zeroes
from above (`Z.card ≤ Q * R`), and guarded parent-cuts recover `(b - 1)^(2k) < S.card`.
-/

namespace OMA.R_oeis_a301743_R1_H2_R4_H1_R1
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

private theorem sig_mod_ten_ne_zero {x : ℕ} (hx : 0 < x) :
    (x / 10 ^ min (x.factorization 2) (x.factorization 5)) % 10 ≠ 0 := by
  let t := min (x.factorization 2) (x.factorization 5)
  have hdvd : 10 ^ t ∣ x := pow_ten_v10_dvd x
  intro hmod
  have h10y : 10 ∣ x / 10 ^ t := Nat.dvd_of_mod_eq_zero hmod
  have hsucc : 10 ^ (t + 1) ∣ x := by
    obtain ⟨k, hk⟩ := h10y
    refine ⟨k, ?_⟩
    have hx_eq : 10 ^ t * (x / 10 ^ t) = x := Nat.mul_div_cancel' hdvd
    rw [pow_succ, Nat.mul_assoc, ← hk, hx_eq]
  have h2 : 2 ^ (t + 1) ∣ x :=
    (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) (t + 1)).trans hsucc
  have h5 : 5 ^ (t + 1) ∣ x :=
    (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) (t + 1)).trans hsucc
  have hle2 : t + 1 ≤ x.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp h2
  have hle5 : t + 1 ≤ x.factorization 5 :=
    (Nat.prime_five.pow_dvd_iff_le_factorization hx.ne').mp h5
  have hmin : t + 1 ≤ t := le_min hle2 hle5
  omega

private theorem bernoulli_nat (r n : ℕ) : (r + n) * r ^ n ≤ r * (r + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      (r + (n + 1)) * (r ^ n * r) = (r * (r + (n + 1))) * r ^ n := by ring
      _ ≤ ((r + 1) * (r + n)) * r ^ n := Nat.mul_le_mul_right _ (by nlinarith)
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
  have hk_eq : k = r * q + rem := (Nat.div_add_mod k r).symm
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

private theorem parent_hit {a : ℕ → ℕ} {n y t r : ℕ}
    (h : a (n + 1) = 10 ^ t * y) (hy : 10 ≤ y) (hz : y % 10 ≠ 0) :
    let D := fun x : ℕ => (Nat.digits 10 x).reverse
    let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
    C r (a (n + 1)) →
    (∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    ∃ i ≤ n, a i = y / 10 := by
  intro D C hc least
  obtain ⟨u, hu, _⟩ := hc
  have e : D (a (n + 1)) = D (y / 10) ++ y % 10 :: List.replicate t 0 := by
    have hh := Nat.digits_append_zeroes_append_digits (b := 10) (k := t)
      (n := 0) (by decide) (show 0 < y by omega)
    simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at hh
    have hd := Nat.digits_add 10 (by decide) (y % 10) (y / 10) (by omega) (Or.inl hz)
    rw [Nat.mod_add_div] at hd
    unfold D
    rw [h, ← hh, hd, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc]
    rfl
  have hh : C r (y / 10) := by
    refine ⟨y % 10 :: (List.replicate t 0 ++ u), ?_, by simp [hz]⟩
    rw [hu, e, List.append_assoc, List.cons_append]
  have hlt : y / 10 < a (n + 1) := by
    rw [h]
    exact lt_of_lt_of_le (by omega : y / 10 < y) (Nat.le_mul_of_pos_left _ (by positivity))
  by_contra hno
  exact hlt.not_ge (least _ (by omega) hh (fun i hi h' => hno ⟨i, hi, h'⟩))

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

/-- Quadratic Cesàro budget on the zero-stripped significant parts
`sig (a i) = a i / 10 ^ v10 (a i)` with any constant `C`. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    ∃ C : ℕ, ∃ N₀, ∀ M ≥ N₀,
      ∑ i ∈ Finset.Ico 12 M,
        a i / 10 ^ (min ((a i).factorization 2) ((a i).factorization 5)) ≤ C * (M * M)

/-- Uniqueness of ultra-high trailing-zero valuations: for large `N`, no
trailing-zero count `t` with `10 ^ t ≥ N^2` occurs twice in `[12, N)`. -/
def H3 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    ∃ N₀, ∀ N ≥ N₀, ∀ i ∈ Finset.Ico 12 N, ∀ j ∈ Finset.Ico 12 N,
      i ≠ j →
      min ((a i).factorization 2) ((a i).factorization 5) =
        min ((a j).factorization 2) ((a j).factorization 5) →
      10 ^ min ((a i).factorization 2) ((a i).factorization 5) < N * N

theorem main : H1 → H2 → H3 → OMA.R_oeis_a301743_R1_H2_R4.H1 := by
  intro hsqrt havg huniq a seed law b hb
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  let sig := fun x : ℕ => x / 10 ^ v10 x
  obtain ⟨N1, hN1⟩ := hsqrt a seed law
  obtain ⟨C0, N2, hN2⟩ := havg a seed law
  obtain ⟨N3, hN3⟩ := huniq a seed law
  let C1 := max C0 1
  have hC1_pos : 1 ≤ C1 := le_max_right C0 1
  have hN2' : ∀ M ≥ N2, ∑ i ∈ Finset.Ico 12 M, sig (a i) ≤ C1 * (M * M) :=
    fun M hM => (hN2 M hM).trans (Nat.mul_le_mul_right _ (le_max_left C0 1))
  let N1' := max N1 (36 * 36 + 1)
  have hN1_36 : ∀ n ≥ N1', ∀ t, 10 ^ t ∣ a n → 36 * t < n := by
    intro n hn t ht
    have hsq := hN1 n ((le_max_left _ _).trans hn) t ht
    have h36 : 36 * 36 < n := by have := le_max_right N1 (36 * 36 + 1); omega
    by_cases ht36 : t ≤ 36
    · nlinarith
    · nlinarith
  let T1 := (Finset.range N1').sup (fun i => v10 (a i))
  let r := b - 1
  have hr_pos : 1 ≤ r := by omega
  have hb_eq : r + 1 = b := by omega
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ :
      ∃ k, 2 * C1 * (max N1' (max N2 N3) + 12) + 2 * C1 ≤ k ∧
        72 * C1 * (T1 + 1) ≤ k ∧
        160 * C1 * r + 400 * C1 ≤ k ∧
        r * (8 * b * b + 4) + 12 ≤ k ∧
        T1 + 1 ≤ k :=
    ⟨max (2 * C1 * (max N1' (max N2 N3) + 12) + 2 * C1)
      (max (72 * C1 * (T1 + 1))
        (max (160 * C1 * r + 400 * C1) (max (r * (8 * b * b + 4) + 12) (T1 + 1)))),
     le_max_left _ _,
     (le_max_left _ _).trans (le_max_right _ _),
     (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
     (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
     (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  let Q := b ^ k
  let R := (b - 1) ^ k
  let N := Q * Q
  let Mdiv := Q / R
  let Mpre := N / (2 * C1)
  let V := (Finset.Ico 12 N).image a
  let A := V.filter fun x => ∃ y, 10 ≤ y ∧ y < N ∧ y % 10 ≠ 0 ∧ ∃ t, x = 10 ^ t * y
  let Z := V.filter fun x => 10 ^ Mdiv ∣ x
  have hk_lt_Q : k < Q := Nat.lt_pow_self hb
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow k b (by omega)
  have hR_pos : 1 ≤ R := Nat.one_le_pow k (b - 1) (by omega)
  have hk_le_N : k ≤ N := hk_lt_Q.le.trans (Nat.le_mul_of_pos_right Q hQ_pos)
  have hpos_ge12 : ∀ i ≥ 12, 0 < a i := by
    intro i hi
    cases i with
    | zero => omega
    | succ n =>
      obtain ⟨_, _, _, ⟨hpos, _, _⟩, _⟩ := law n (by omega)
      exact hpos
  have hinj_ge12 : Set.InjOn a ↑(Finset.Ico 12 N) := by
    intro i hi j hj hij
    have hi12 : 12 ≤ i := (Finset.mem_Ico.mp hi).1
    have hj12 : 12 ≤ j := (Finset.mem_Ico.mp hj).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · cases j with
      | zero => omega
      | succ n =>
        obtain ⟨_, _, _, ⟨_, hfresh, _⟩, _⟩ := law n (by omega)
        exact hfresh i (by omega) hij
    · cases i with
      | zero => omega
      | succ n =>
        obtain ⟨_, _, _, ⟨_, hfresh, _⟩, _⟩ := law n (by omega)
        exact hfresh j (by omega) hij.symm
  -- Step 1: Lower bound `10 * Q * R < A.card` from `H1` + `H2`.
  have hA_gt : 10 * Q * R < A.card := by
    have h2CM_le_N : 2 * C1 * Mpre ≤ N := Nat.mul_div_le N (2 * C1)
    have hN_lt_2CM1 : N < 2 * C1 * (Mpre + 1) := by
      have hmod := Nat.mod_lt N (show 0 < 2 * C1 by omega)
      have hdiv := Nat.div_add_mod N (2 * C1)
      dsimp only [Mpre]
      nlinarith
    have hM_ge : max N1' (max N2 N3) + 12 ≤ Mpre := by
      have h1 : (max N1' (max N2 N3) + 12) * (2 * C1) ≤ N := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hN1_le_M : N1' ≤ Mpre := by have := le_max_left N1' (max N2 N3); omega
    have hN2_le_M : N2 ≤ Mpre := by
      have := (le_max_left N2 N3).trans (le_max_right N1' (max N2 N3)); omega
    have h12_le_M : 12 ≤ Mpre := by omega
    have hM_le_N : Mpre ≤ N := Nat.div_le_self N (2 * C1)
    have h36T1_le_M : 36 * (T1 + 1) ≤ Mpre := by
      have h1 : (36 * (T1 + 1)) * (2 * C1) ≤ N := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    let Big := (Finset.Ico 12 Mpre).filter (fun i => N ≤ sig (a i))
    let Small := (Finset.Ico 12 Mpre).filter (fun i => sig (a i) < 10)
    let GoodI := (Finset.Ico 12 Mpre).filter (fun i => 10 ≤ sig (a i) ∧ sig (a i) < N)
    have hcover : Finset.Ico 12 Mpre ⊆ Big ∪ Small ∪ GoodI := by
      intro i hi
      by_cases hbig : N ≤ sig (a i)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hbig⟩))
      · by_cases hsm : sig (a i) < 10
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hsm⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by omega, by omega⟩)
    have hcard_total : Mpre - 12 ≤ Big.card + Small.card + GoodI.card := by
      have h1 := Finset.card_le_card hcover
      rw [Nat.card_Ico] at h1
      exact h1.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    have hBig_bound : 2 * Big.card ≤ Mpre := by
      have hmarkov : N * Big.card ≤ ∑ i ∈ Finset.Ico 12 Mpre, sig (a i) := by
        calc
          N * Big.card = ∑ _i ∈ Big, N := by simp [Nat.mul_comm]
          _ ≤ ∑ i ∈ Big, sig (a i) :=
            Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
          _ ≤ ∑ i ∈ Finset.Ico 12 Mpre, sig (a i) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h1 : (2 * Big.card) * (C1 * Mpre) ≤ Mpre * (C1 * Mpre) := by
        calc
          (2 * Big.card) * (C1 * Mpre) = (2 * C1 * Mpre) * Big.card := by ring
          _ ≤ N * Big.card := Nat.mul_le_mul_right _ h2CM_le_N
          _ ≤ C1 * (Mpre * Mpre) := hmarkov.trans (hN2' Mpre hN2_le_M)
          _ = Mpre * (C1 * Mpre) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    let T := Mpre / 36 + 1
    have hSmall_bound : Small.card ≤ 9 * T := by
      let f := fun i : ℕ => (sig (a i), v10 (a i))
      have hsub_img : Small.image f ⊆ Finset.Ico 1 10 ×ˢ Finset.range T := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hi_ico, hi_sm⟩ := Finset.mem_filter.mp hi
        have hi12 : 12 ≤ i := (Finset.mem_Ico.mp hi_ico).1
        have hiM : i < Mpre := (Finset.mem_Ico.mp hi_ico).2
        have hai_pos : 0 < a i := hpos_ge12 i hi12
        have hdvd : 10 ^ v10 (a i) ∣ a i := pow_ten_v10_dvd (a i)
        have hsig_pos : 1 ≤ sig (a i) := by
          have hmul_eq : 10 ^ v10 (a i) * sig (a i) = a i := Nat.mul_div_cancel' hdvd
          by_contra! h0
          have hs0 : sig (a i) = 0 := by omega
          rw [hs0, Nat.mul_zero] at hmul_eq
          omega
        have hv_lt : v10 (a i) < T := by
          by_cases hlt : i < N1'
          · have hle : v10 (a i) ≤ T1 :=
              Finset.le_sup (f := fun j => v10 (a j)) (Finset.mem_range.mpr hlt)
            have hdiv : T1 + 1 ≤ Mpre / 36 :=
              (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
            dsimp only [T]; omega
          · have hbound := hN1_36 i (by omega) (v10 (a i)) hdvd
            have hdiv : v10 (a i) ≤ Mpre / 36 :=
              (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
            dsimp only [T]; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hsig_pos, hi_sm⟩, Finset.mem_range.mpr hv_lt⟩
      have hf_inj : Set.InjOn f ↑Small := by
        intro i hi j hj hij
        have hi_ico : i ∈ Finset.Ico 12 Mpre := (Finset.mem_filter.mp hi).1
        have hj_ico : j ∈ Finset.Ico 12 Mpre := (Finset.mem_filter.mp hj).1
        have hi_N : i ∈ Finset.Ico 12 N :=
          Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi_ico).1, (Finset.mem_Ico.mp hi_ico).2.trans_le hM_le_N⟩
        have hj_N : j ∈ Finset.Ico 12 N :=
          Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj_ico).1, (Finset.mem_Ico.mp hj_ico).2.trans_le hM_le_N⟩
        have hsig_eq : sig (a i) = sig (a j) := congrArg Prod.fst hij
        have hv_eq : v10 (a i) = v10 (a j) := congrArg Prod.snd hij
        have hai_eq : a i = 10 ^ v10 (a i) * sig (a i) :=
          (Nat.mul_div_cancel' (pow_ten_v10_dvd (a i))).symm
        have haj_eq : a j = 10 ^ v10 (a j) * sig (a j) :=
          (Nat.mul_div_cancel' (pow_ten_v10_dvd (a j))).symm
        exact hinj_ge12 hi_N hj_N (by rw [hai_eq, haj_eq, hv_eq, hsig_eq])
      have hcard := Finset.card_le_card hsub_img
      rw [Finset.card_image_of_injOn hf_inj, Finset.card_product, Nat.card_Ico, Finset.card_range] at hcard
      simpa using hcard
    have hGood_le : GoodI.card ≤ A.card := by
      have hsub : GoodI.image a ⊆ A := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi_ico, h10, hltN⟩ := Finset.mem_filter.mp hi
        have hi_N : i ∈ Finset.Ico 12 N :=
          Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi_ico).1, (Finset.mem_Ico.mp hi_ico).2.trans_le hM_le_N⟩
        have hai_pos : 0 < a i := hpos_ge12 i (Finset.mem_Ico.mp hi_ico).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a hi_N,
          sig (a i), h10, hltN, sig_mod_ten_ne_zero hai_pos, v10 (a i), ?_⟩
        exact (Nat.mul_div_cancel' (pow_ten_v10_dvd (a i))).symm
      have hcard := Finset.card_le_card hsub
      have hinj_G : Set.InjOn a ↑GoodI := by
        apply hinj_ge12.mono
        intro i hi
        have hi_ico := (Finset.mem_filter.mp hi).1
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi_ico).1, (Finset.mem_Ico.mp hi_ico).2.trans_le hM_le_N⟩
      rwa [Finset.card_image_of_injOn hinj_G] at hcard
    have h4Small : 4 * Small.card ≤ Mpre + 36 := by
      have h1 : 4 * Small.card ≤ 36 * T := by omega
      have h2 : 36 * (Mpre / 36) ≤ Mpre := Nat.mul_div_le Mpre 36
      dsimp only [T] at h1; omega
    have hM_lb : Mpre ≤ 4 * A.card + 84 := by omega
    have hN_lb : N ≤ 8 * C1 * A.card + 170 * C1 := by
      have h1 : 2 * C1 * Mpre ≤ 2 * C1 * (4 * A.card + 84) := Nat.mul_le_mul_left _ hM_lb
      nlinarith
    have hQ_ge_160 : 160 * C1 * R ≤ Q := by
      have hbern := bernoulli_nat r k
      rw [hb_eq] at hbern
      have h1 : (160 * C1 * R) * r ≤ Q * r := by
        calc
          (160 * C1 * R) * r = (160 * C1 * r) * r ^ k := by dsimp only [R, r]; ring
          _ ≤ (r + k) * r ^ k := Nat.mul_le_mul_right _ (by omega)
          _ ≤ r * b ^ k := hbern
          _ = Q * r := by dsimp only [Q]; ring
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    have hQR_ge3 : 3 ≤ Q * R :=
      (show 3 ≤ Q by omega).trans (Nat.le_mul_of_pos_right Q hR_pos)
    have hN_gt : 8 * C1 * (10 * Q * R) + 170 * C1 < N := by
      have h1 : 160 * C1 * Q * R ≤ N := by
        calc
          160 * C1 * Q * R = Q * (160 * C1 * R) := by ring
          _ ≤ Q * Q := Nat.mul_le_mul_left Q hQ_ge_160
          _ = N := rfl
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left (show 8 * C1 * (10 * Q * R) < 8 * C1 * A.card by omega)
  -- Step 2: Upper bound `Z.card ≤ Q * R` from `H1` + `H3`.
  have hZ_le : Z.card ≤ Q * R := by
    have hN3_le_N : N3 ≤ N := by
      have h1 : N3 ≤ max N1' (max N2 N3) :=
        (le_max_right N2 N3).trans (le_max_right N1' _)
      nlinarith
    have h4bk_le_M : 4 * b * k ≤ Mdiv := exp_ratio_beats_linear hb (by dsimp only [r] at hk4; omega)
    have hNN_le_10M : N * N ≤ 10 ^ Mdiv := by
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
        _ ≤ 10 ^ Mdiv := Nat.pow_le_pow_right (by decide) h4bk_le_M
    let ZI := (Finset.Ico 12 N).filter (fun i => 10 ^ Mdiv ∣ a i)
    have hZ_sub : Z ⊆ ZI.image a := by
      intro x hx
      obtain ⟨hxV, hdvd⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxV
      exact Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨hi, hdvd⟩)
    have hZ_le_ZI : Z.card ≤ ZI.card :=
      (Finset.card_le_card hZ_sub).trans Finset.card_image_le
    have hZI_img_sub : ZI.image (fun i => v10 (a i)) ⊆ Finset.range Q := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have hi_ico := (Finset.mem_filter.mp hi).1
      have hiN : i < N := (Finset.mem_Ico.mp hi_ico).2
      refine Finset.mem_range.mpr ?_
      by_cases hlt : i < N1'
      · have hle : v10 (a i) ≤ T1 :=
          Finset.le_sup (f := fun j => v10 (a j)) (Finset.mem_range.mpr hlt)
        omega
      · have hdvd : 10 ^ v10 (a i) ∣ a i := pow_ten_v10_dvd (a i)
        have hiN1 : N1 ≤ i := (le_max_left N1 (36 * 36 + 1)).trans (show N1' ≤ i by omega)
        have hsq := hN1 i hiN1 (v10 (a i)) hdvd
        have hsqN : v10 (a i) * v10 (a i) < Q * Q := hsq.trans hiN
        by_contra! hge
        have := Nat.mul_le_mul hge hge
        omega
    have hZI_inj : Set.InjOn (fun i => v10 (a i)) ↑ZI := by
      intro i hi j hj hv_eq
      by_contra hne
      have hi_ico := (Finset.mem_filter.mp hi).1
      have hj_ico := (Finset.mem_filter.mp hj).1
      have hi_dvd := (Finset.mem_filter.mp hi).2
      have hM_le_vi : Mdiv ≤ v10 (a i) :=
        le_v10_of_pow_ten_dvd (hpos_ge12 i (Finset.mem_Ico.mp hi_ico).1) hi_dvd
      have h10_ge : N * N ≤ 10 ^ v10 (a i) :=
        hNN_le_10M.trans (Nat.pow_le_pow_right (by decide) hM_le_vi)
      have h10_lt : 10 ^ v10 (a i) < N * N := hN3 N hN3_le_N i hi_ico j hj_ico hne hv_eq
      exact h10_lt.not_ge h10_ge
    have hZI_le_Q : ZI.card ≤ Q := by
      have hcard := Finset.card_le_card hZI_img_sub
      rw [Finset.card_image_of_injOn hZI_inj, Finset.card_range] at hcard
      exact hcard
    exact (hZ_le_ZI.trans hZI_le_Q).trans (Nat.le_mul_of_pos_right Q hR_pos)
  -- Step 3: Guarded parent-cut counting recovers `(b - 1)^(k + k) < S.card`.
  refine ⟨k + k, ?_⟩
  intro S hS
  rw [pow_add] at hS ⊢
  change ∀ i, a i < Q * Q → a i ∈ S at hS
  change R * R < S.card
  let E := (Finset.range Mdiv ×ˢ Finset.Ico 1 10) ×ˢ S
  let Tset := E.image (fun z => 10 ^ z.1.1 * (z.1.2 + 10 * z.2))
  have sub : A ⊆ Z ∪ Tset := by
    intro x hx
    obtain ⟨hV, y, hy, hq, hn, t, he⟩ := Finset.mem_filter.mp hx
    by_cases ht : Mdiv ≤ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hV, he.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 ht) y⟩)
    apply Finset.mem_union_right
    obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp hV
    have h12 := (Finset.mem_Ico.mp hj).1
    cases j with
    | zero => omega
    | succ n =>
      obtain ⟨rr, _, _, ⟨_, _, hc⟩, least⟩ := law n (by omega)
      obtain ⟨i, _, hi⟩ := parent_hit (r := rr) (hej.trans he) hy hn hc least
      have mem : y / 10 ∈ S := by rw [← hi]; exact hS i (by omega)
      refine Finset.mem_image.mpr ⟨((t, y % 10), y / 10), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge ht),
          Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn, Nat.mod_lt _ (by decide)⟩⟩, mem⟩, ?_⟩
      change 10 ^ t * (y % 10 + 10 * (y / 10)) = x
      rw [Nat.mod_add_div, he]
  have cap : Tset.card ≤ Mdiv * 9 * S.card := by
    refine Finset.card_image_le.trans ?_
    unfold E
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico]
  have le := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hZ_le cap))
  by_contra! weak
  have bound : Mdiv * 9 * S.card ≤ 9 * (Q * R) := by
    calc
      Mdiv * 9 * S.card ≤ Mdiv * 9 * (R * R) := Nat.mul_le_mul_left _ weak
      _ = 9 * ((Mdiv * R) * R) := by ring
      _ ≤ 9 * (Q * R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right R (Nat.div_mul_le_self Q R))
  rw [Nat.mul_assoc] at hA_gt
  omega

end OMA.R_oeis_a301743_R1_H2_R4_H1_R1
