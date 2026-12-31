import OMAStatements.S_mo_243932_c2
import Mathlib

/-!
Lean proof for mo-243932-c2: `toQ` and `toZ` are inverse bijections between ℤ and ℚ, `toQ` is
continuous for the evenly spaced topology on ℤ, and `toZ` is continuous into it.

Route.
* Mixed-radix digits for any sequence of bases (`gq`, `expand`, `uniq`, `vanish`): an integer is
  its balanced digits plus a multiple of the next place value, digits in the balanced ranges are
  read back, and an integer inside the range of the digit sums has nothing left over.
* With bases k + 2 this gives the integer digits (`fwd_expand`, `fwd_uniq`): two integers agree
  modulo (L+1)! exactly when their first L digits agree (`dig_of_dvd`, `dvd_of_dig`). With the
  bases read downward, L + 1, L, ..., 2, the same lemmas say that `reflect` is injective on digit
  strings of length L (`R_inj`) and give `unreflect` (`rev_read`).
* Finite tail bounds (`tail`, `tl`: top K + lob K = 1 - 1/(K+1)!) give `close` (one class modulo
  (L+1)! has reflections within 1/(L+1)!) and `sep` (reflections within 1/(L+2)! share the first L
  digits), with no irrational numbers and no infinite sums.
* `dig_vanish_len`: the digits of n stop below len (reflect n), since the leftover part of the
  sum times (M+1)! is an integer of absolute value below 1. Then `unreflect_reflect`, and `surj`:
  every rational in [-bot K, top K] is a reflection.
* The piecewise-linear part (`pl`, `inv` and the lemmas after them): `squeeze` is strictly
  increasing and 1-Lipschitz, and `stretch` inverts it on the image of `reflect`.
* Continuity: `toQ` through `close` and the strict monotonicity of `squeeze`; `toZ` through `sep`
  and the Lipschitz bound.
-/


namespace OMA.P_mo_243932_c2
open OMA.S_mo_243932_c2 Finset

/-! ## Mixed-radix digits for an arbitrary sequence of bases -/

def gq (b : ℕ → ℕ) : ℕ → ℤ → ℤ
  | 0, n => n
  | i + 1, n =>
    let q := gq b i n
    (q - bal (b i) q) / (b i : ℤ)

def P (b : ℕ → ℕ) (i : ℕ) : ℤ := ∏ j ∈ range i, (b j : ℤ)

def cc (b : ℕ) : ℤ := ((b : ℤ) - 1) / 2

theorem bal_dvd (b : ℕ) (t : ℤ) : (b : ℤ) ∣ t - bal b t := by
  unfold bal
  have := Int.emod_add_mul_ediv (t + ((b : ℤ) - 1) / 2) (b : ℤ)
  exact ⟨(t + ((b : ℤ) - 1) / 2) / (b : ℤ), by linarith⟩

theorem bal_range {b : ℕ} (hb : 0 < b) (t : ℤ) :
    -cc b ≤ bal b t ∧ bal b t ≤ b - 1 - cc b := by
  unfold bal cc
  have h1 := Int.emod_nonneg (t + ((b : ℤ) - 1) / 2) (by omega : (b : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (t + ((b : ℤ) - 1) / 2) (by omega : (0 : ℤ) < b)
  generalize (t + ((b : ℤ) - 1) / 2) % (b : ℤ) = r at *
  constructor <;> omega

theorem bal_eq {b : ℕ} (_hb : 0 < b) {t e : ℤ} (h1 : -cc b ≤ e) (h2 : e ≤ b - 1 - cc b)
    (h : (b : ℤ) ∣ t - e) : bal b t = e := by
  obtain ⟨k, hk⟩ := h
  unfold bal
  have : t + ((b : ℤ) - 1) / 2 = (e + ((b : ℤ) - 1) / 2) + (b : ℤ) * k := by linarith
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt]
  · ring
  · unfold cc at h1; omega
  · unfold cc at h2; omega

theorem bal_zero {b : ℕ} (hb : 0 < b) : bal b 0 = 0 :=
  bal_eq hb (by unfold cc; omega) (by unfold cc; omega) (by simp)

theorem gq_succ (b : ℕ → ℕ) (i : ℕ) (n : ℤ) :
    gq b (i + 1) n = (gq b i n - bal (b i) (gq b i n)) / (b i : ℤ) := rfl

theorem gq_succ' (b : ℕ → ℕ) (i : ℕ) (n : ℤ) :
    gq b (i + 1) n = gq (fun j => b (j + 1)) i ((n - bal (b 0) n) / (b 0 : ℤ)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show (gq b (i + 1) n - bal (b (i + 1)) (gq b (i + 1) n)) / (b (i + 1) : ℤ) = _
    rw [ih]; rfl

theorem P_zero (b : ℕ → ℕ) : P b 0 = 1 := by simp [P]

theorem P_succ (b : ℕ → ℕ) (i : ℕ) : P b (i + 1) = P b i * b i := by
  simp [P, prod_range_succ]

theorem P_succ' (b : ℕ → ℕ) (i : ℕ) : P b (i + 1) = b 0 * P (fun j => b (j + 1)) i := by
  simp [P, prod_range_succ', mul_comm]

theorem P_pos (b : ℕ → ℕ) (L : ℕ) (hb : ∀ i < L, 0 < b i) : ∀ i ≤ L, 0 < P b i := by
  intro i hi
  induction i with
  | zero => simp [P]
  | succ i ih =>
    rw [P_succ]
    have := hb i (by omega)
    exact mul_pos (ih (by omega)) (by exact_mod_cast this)

/-- Every integer is its digits plus a multiple of the next place value. -/
theorem expand (b : ℕ → ℕ) (n : ℤ) (L : ℕ) (hb : ∀ i < L, 0 < b i) :
    n = ∑ i ∈ range L, bal (b i) (gq b i n) * P b i + P b L * gq b L n := by
  induction L with
  | zero => simp [P, gq]
  | succ L ih =>
    rw [sum_range_succ, P_succ]
    obtain ⟨k, hk⟩ := bal_dvd (b L) (gq b L n)
    have hbL : (b L : ℤ) ≠ 0 := by have := hb L (by omega); omega
    have hq : gq b (L + 1) n = k := by
      rw [gq_succ, hk, Int.mul_ediv_cancel_left _ hbL]
    rw [hq]
    linear_combination ih (fun i hi => hb i (by omega)) + P b L * hk

/-- Digits in the balanced ranges are read back. -/
theorem uniq (L : ℕ) : ∀ (b : ℕ → ℕ) (e : ℕ → ℤ) (q : ℤ), (∀ i < L, 0 < b i) →
    (∀ i < L, -cc (b i) ≤ e i ∧ e i ≤ b i - 1 - cc (b i)) →
    (∀ i < L, bal (b i) (gq b i (∑ j ∈ range L, e j * P b j + P b L * q)) = e i) ∧
    gq b L (∑ j ∈ range L, e j * P b j + P b L * q) = q := by
  induction L with
  | zero => intro b e q _ _; simp [P, gq]
  | succ L ih =>
    intro b e q hb he
    have hs : ∑ j ∈ range L, e (j + 1) * P b (j + 1) =
        b 0 * ∑ j ∈ range L, e (j + 1) * P (fun j => b (j + 1)) j := by
      rw [mul_sum]; refine sum_congr rfl (fun j _ => ?_); rw [P_succ']; ring
    set n' := ∑ j ∈ range L, e (j + 1) * P (fun j => b (j + 1)) j +
      P (fun j => b (j + 1)) L * q with hn'
    have hn : ∑ j ∈ range (L + 1), e j * P b j + P b (L + 1) * q = e 0 + b 0 * n' := by
      rw [sum_range_succ', hs, P_succ' b L, P_zero, hn']; ring
    rw [hn]
    have hb0 : 0 < b 0 := hb 0 (by omega)
    have h0 : bal (b 0) (e 0 + b 0 * n') = e 0 :=
      bal_eq hb0 (he 0 (by omega)).1 (he 0 (by omega)).2 ⟨n', by ring⟩
    have hstep : (e 0 + b 0 * n' - bal (b 0) (e 0 + b 0 * n')) / (b 0 : ℤ) = n' := by
      rw [h0, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by omega)]
    obtain ⟨ih1, ih2⟩ := ih (fun j => b (j + 1)) (fun j => e (j + 1)) q
      (fun i hi => hb (i + 1) (by omega)) (fun i hi => he (i + 1) (by omega))
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases i with _ | i
      · exact h0
      · rw [gq_succ', hstep]; exact ih1 i (by omega)
    · rw [gq_succ', hstep]; exact ih2

theorem tele (b : ℕ → ℕ) (L : ℕ) :
    ∑ i ∈ range L, ((b i : ℤ) - 1) * P b i = P b L - 1 := by
  induction L with
  | zero => simp [P]
  | succ L ih => rw [sum_range_succ, ih, P_succ]; ring

/-- An integer inside the range of the digit sums has nothing left at place `L`. -/
theorem vanish (L : ℕ) (b : ℕ → ℕ) (hb : ∀ i < L, 0 < b i) (n : ℤ)
    (h1 : -∑ i ∈ range L, cc (b i) * P b i ≤ n)
    (h2 : n ≤ ∑ i ∈ range L, ((b i : ℤ) - 1 - cc (b i)) * P b i) : gq b L n = 0 := by
  have hA := expand b n L hb
  have hP := P_pos b L hb
  have s1 : -∑ i ∈ range L, cc (b i) * P b i ≤ ∑ i ∈ range L, bal (b i) (gq b i n) * P b i := by
    rw [← sum_neg_distrib]; refine sum_le_sum (fun i hi => ?_)
    have := (bal_range (hb i (mem_range.1 hi)) (gq b i n)).1
    have := hP i (by have := mem_range.1 hi; omega)
    nlinarith
  have s2 : ∑ i ∈ range L, bal (b i) (gq b i n) * P b i ≤
      ∑ i ∈ range L, ((b i : ℤ) - 1 - cc (b i)) * P b i := by
    refine sum_le_sum (fun i hi => ?_)
    have := (bal_range (hb i (mem_range.1 hi)) (gq b i n)).2
    have := hP i (by have := mem_range.1 hi; omega)
    nlinarith
  have ht : ∑ i ∈ range L, cc (b i) * P b i + ∑ i ∈ range L, ((b i : ℤ) - 1 - cc (b i)) * P b i
      = P b L - 1 := by
    rw [← sum_add_distrib, ← tele b L]; refine sum_congr rfl (fun i _ => ?_); ring
  have hPL := hP L le_rfl
  generalize ∑ i ∈ range L, bal (b i) (gq b i n) * P b i = S at *
  generalize ∑ i ∈ range L, cc (b i) * P b i = A at *
  generalize ∑ i ∈ range L, ((b i : ℤ) - 1 - cc (b i)) * P b i = B at *
  generalize gq b L n = q at *
  rcases lt_trichotomy q 0 with h | h | h
  · nlinarith
  · exact h
  · nlinarith


/-! ## The integer digits: bases `k + 2`, place values `(k+1)!` -/

def lo (k : ℕ) : ℤ := ((k + 1) / 2 : ℕ)

def hi (k : ℕ) : ℤ := ((k + 2) / 2 : ℕ)

def valid (L : ℕ) (d : ℕ → ℤ) : Prop := ∀ k < L, -lo k ≤ d k ∧ d k ≤ hi k

def R (d : ℕ → ℤ) (L : ℕ) : ℚ := ∑ k ∈ range L, (d k : ℚ) / ((k + 2).factorial : ℚ)

def dig (n : ℤ) : ℕ → ℤ := fun k => digit k n

def Nrev (L : ℕ) (d : ℕ → ℤ) : ℤ := ∑ j ∈ range L, d (L - 1 - j) * ((L + 1).descFactorial j : ℤ)

theorem cc_two (k : ℕ) : cc (k + 2) = lo k := by unfold cc lo; push_cast; omega

theorem cc_two' (k : ℕ) : ((k + 2 : ℕ) : ℤ) - 1 - cc (k + 2) = hi k := by
  unfold cc hi; push_cast; omega

theorem lo_nonneg (k : ℕ) : 0 ≤ lo k := by unfold lo; positivity

theorem hi_pos (k : ℕ) : 1 ≤ hi k := by unfold hi; omega

theorem quo_eq (k : ℕ) (n : ℤ) : quo k n = gq (fun i => i + 2) k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (quo k n - bal (k + 2) (quo k n)) / ((k : ℤ) + 2) =
      (gq (fun i => i + 2) k n - bal (k + 2) (gq (fun i => i + 2) k n)) / (((k + 2 : ℕ)) : ℤ)
    rw [ih]; push_cast; rfl

theorem Pf (i : ℕ) : P (fun i => i + 2) i = ((i + 1).factorial : ℤ) := by
  induction i with
  | zero => simp [P]
  | succ i ih => rw [P_succ, ih, Nat.factorial_succ (i + 1)]; push_cast; ring

theorem digit_range (k : ℕ) (n : ℤ) : -lo k ≤ digit k n ∧ digit k n ≤ hi k := by
  obtain ⟨h1, h2⟩ := bal_range (b := k + 2) (by omega) (quo k n)
  exact ⟨by unfold digit; linarith [cc_two k], by unfold digit; linarith [cc_two' k]⟩

theorem valid_dig (L : ℕ) (n : ℤ) : valid L (dig n) := fun k _ => digit_range k n

theorem fwd_expand (n : ℤ) (L : ℕ) :
    n = ∑ k ∈ range L, digit k n * ((k + 1).factorial : ℤ) +
      ((L + 1).factorial : ℤ) * quo L n := by
  have h := expand (fun i => i + 2) n L (fun i _ => by omega)
  simp only [Pf, ← quo_eq] at h
  exact h

theorem fwd_uniq (L : ℕ) (d : ℕ → ℤ) (q : ℤ) (hd : valid L d) :
    (∀ k < L, digit k (∑ j ∈ range L, d j * ((j + 1).factorial : ℤ) +
      ((L + 1).factorial : ℤ) * q) = d k) ∧
    quo L (∑ j ∈ range L, d j * ((j + 1).factorial : ℤ) + ((L + 1).factorial : ℤ) * q) = q := by
  have h := uniq L (fun i => i + 2) d q (fun i _ => by omega) (fun i hi => by
    show -cc (i + 2) ≤ d i ∧ d i ≤ ((i + 2 : ℕ) : ℤ) - 1 - cc (i + 2)
    rw [cc_two', cc_two]; exact hd i hi)
  simp only [Pf, ← quo_eq] at h
  exact h

theorem dig_of_dvd {m n : ℤ} {L : ℕ} (h : ((L + 1).factorial : ℤ) ∣ m - n) :
    ∀ k < L, digit k m = digit k n := by
  obtain ⟨t, ht⟩ := h
  have hn := fwd_expand n L
  have hm : m = ∑ k ∈ range L, digit k n * ((k + 1).factorial : ℤ) +
      ((L + 1).factorial : ℤ) * (quo L n + t) := by linear_combination ht + hn
  intro k hk
  rw [hm]
  exact (fwd_uniq L (dig n) (quo L n + t) (valid_dig L n)).1 k hk

theorem dvd_of_dig {m n : ℤ} {L : ℕ} (h : ∀ k < L, digit k m = digit k n) :
    ((L + 1).factorial : ℤ) ∣ m - n := by
  have hm := fwd_expand m L
  have hn := fwd_expand n L
  have hs : ∑ k ∈ range L, digit k m * ((k + 1).factorial : ℤ) =
      ∑ k ∈ range L, digit k n * ((k + 1).factorial : ℤ) :=
    sum_congr rfl (fun k hk => by rw [h k (mem_range.1 hk)])
  exact ⟨quo L m - quo L n, by linear_combination hm - hn + hs⟩

theorem quo_zero_of {n : ℤ} {L : ℕ} (h : quo L n = 0) : ∀ k, L ≤ k → quo k n = 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    show (quo k n - bal (k + 2) (quo k n)) / ((k : ℤ) + 2) = 0
    rw [ih, bal_zero (by omega)]; simp

theorem digit_zero_of {n : ℤ} {L : ℕ} (h : quo L n = 0) : ∀ k, L ≤ k → digit k n = 0 := by
  intro k hk
  unfold digit; rw [quo_zero_of h k hk, bal_zero (by omega)]

theorem quo_width (n : ℤ) : quo (width n + 1) n = 0 := by
  have hw : n.natAbs < (width n + 1).factorial := by
    unfold width; exact Nat.find_spec (p := fun K => n.natAbs < (K + 1).factorial) _
  set W := width n
  have hF : ((n.natAbs : ℕ) : ℤ) < ((W + 1).factorial : ℤ) := by exact_mod_cast hw
  have hA : ((n.natAbs : ℕ) : ℤ) ≤ ∑ i ∈ range (W + 1), lo i * ((i + 1).factorial : ℤ) := by
    rcases Nat.eq_zero_or_pos W with h0 | hpos
    · have : n.natAbs = 0 := by rw [h0] at hw; simpa using hw
      rw [this]; push_cast
      exact sum_nonneg (fun i _ => mul_nonneg (lo_nonneg i) (by positivity))
    · have h1 := single_le_sum (f := fun i => lo i * ((i + 1).factorial : ℤ))
        (fun i _ => mul_nonneg (lo_nonneg i) (by positivity)) (mem_range.2 (by omega : W < W + 1))
      have : 1 ≤ lo W := by unfold lo; omega
      have : (0 : ℤ) < ((W + 1).factorial : ℤ) := by positivity
      nlinarith
  have hB : ((n.natAbs : ℕ) : ℤ) ≤ ∑ i ∈ range (W + 1), hi i * ((i + 1).factorial : ℤ) := by
    have h1 := single_le_sum (f := fun i => hi i * ((i + 1).factorial : ℤ))
      (fun i _ => mul_nonneg (by linarith [hi_pos i]) (by positivity))
      (mem_range.2 (by omega : W < W + 1))
    have := hi_pos W
    have : (0 : ℤ) < ((W + 1).factorial : ℤ) := by positivity
    nlinarith
  rw [Int.natCast_natAbs] at hA hB
  rw [quo_eq]
  refine vanish (W + 1) (fun i => i + 2) (fun i _ => by omega) n ?_ ?_
  · have e : ∑ i ∈ range (W + 1), cc (i + 2) * P (fun i => i + 2) i =
        ∑ i ∈ range (W + 1), lo i * ((i + 1).factorial : ℤ) :=
      sum_congr rfl (fun i _ => by rw [cc_two, Pf])
    show -∑ i ∈ range (W + 1), cc (i + 2) * P (fun i => i + 2) i ≤ n
    rw [e]; linarith [neg_abs_le n]
  · have e : ∑ i ∈ range (W + 1), (((i + 2 : ℕ) : ℤ) - 1 - cc (i + 2)) * P (fun i => i + 2) i =
        ∑ i ∈ range (W + 1), hi i * ((i + 1).factorial : ℤ) :=
      sum_congr rfl (fun i _ => by rw [cc_two', Pf])
    show n ≤ ∑ i ∈ range (W + 1), (((i + 2 : ℕ) : ℤ) - 1 - cc (i + 2)) * P (fun i => i + 2) i
    rw [e]; linarith [le_abs_self n]

/-! ## The same digits read downward: bases `L + 1 - j` -/

theorem rquo_eq (M j : ℕ) (N : ℤ) : rquo M j N = gq (fun i => M + 1 - i) j N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (rquo M j N - bal (M + 1 - j) (rquo M j N)) / ((M + 1 - j : ℕ) : ℤ) = _
    rw [ih]; rfl

theorem Pr (L j : ℕ) : P (fun i => L + 1 - i) j = ((L + 1).descFactorial j : ℤ) := by
  induction j with
  | zero => simp [P]
  | succ j ih => rw [P_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]; ring

theorem nrev_cast (L : ℕ) (d : ℕ → ℤ) :
    (Nrev L d : ℚ) = ((L + 1).factorial : ℚ) * R d L := by
  unfold Nrev R
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [mul_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl (fun j hj => ?_)
  have hj := mem_range.1 hj
  have key : ((L - 1 - j + 2).factorial : ℚ) * ((L + 1).descFactorial j : ℚ) =
      ((L + 1).factorial : ℚ) := by
    have := Nat.factorial_mul_descFactorial (show j ≤ L + 1 by omega)
    rw [show L + 1 - j = L - 1 - j + 2 by omega] at this
    exact_mod_cast this
  rw [← key]
  have : ((L - 1 - j + 2).factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem rev_read (L : ℕ) (e : ℕ → ℤ) (he : valid L e) :
    ∀ j < L, bal (L + 1 - j) (gq (fun i => L + 1 - i) j (Nrev L e)) = e (L - 1 - j) := by
  intro j hj
  have h := (uniq L (fun i => L + 1 - i) (fun j => e (L - 1 - j)) 0 (fun i hi => by
    show 0 < L + 1 - i; omega) (fun i hi => by
    show -cc (L + 1 - i) ≤ e (L - 1 - i) ∧ e (L - 1 - i) ≤ ((L + 1 - i : ℕ) : ℤ) - 1 - cc (L + 1 - i)
    rw [show L + 1 - i = (L - 1 - i) + 2 by omega, cc_two', cc_two]
    exact he _ (by omega))).1 j hj
  have hs : ∑ j ∈ range L, e (L - 1 - j) * P (fun i => L + 1 - i) j +
      P (fun i => L + 1 - i) L * 0 = Nrev L e := by
    simp only [Pr, mul_zero, add_zero]; rfl
  rw [hs] at h
  exact h

theorem R_inj {L : ℕ} {d d' : ℕ → ℤ} (hd : valid L d) (hd' : valid L d') (h : R d L = R d' L) :
    ∀ k < L, d k = d' k := by
  have hN : Nrev L d = Nrev L d' := by
    have : (Nrev L d : ℚ) = Nrev L d' := by rw [nrev_cast, nrev_cast, h]
    exact_mod_cast this
  intro k hk
  have h1 := rev_read L d hd (L - 1 - k) (by omega)
  have h2 := rev_read L d' hd' (L - 1 - k) (by omega)
  rw [hN, h2, show L - 1 - (L - 1 - k) = k by omega] at h1
  exact h1.symm

theorem R_stable {d : ℕ → ℤ} {L : ℕ} (h : ∀ k, L ≤ k → d k = 0) :
    ∀ L', L ≤ L' → R d L' = R d L := by
  intro L' hL
  induction L', hL using Nat.le_induction with
  | base => rfl
  | succ L' hL ih => unfold R at *; rw [sum_range_succ, ih, h L' hL]; simp


/-! ## The rational side -/

def lob (L : ℕ) : ℚ := ∑ k ∈ range L, (((k + 1) / 2 : ℕ) : ℚ) / ((k + 2).factorial : ℚ)

theorem top_eq (L : ℕ) : top L = R hi L := by simp only [top, R, hi, Int.cast_natCast]

theorem lob_eq (L : ℕ) : lob L = R lo L := by simp only [lob, R, lo, Int.cast_natCast]

theorem bot_eq (K : ℕ) : bot K = lob (K + 1) := rfl

theorem top_succ (K : ℕ) :
    top (K + 1) = top K + (hi K : ℚ) / ((K + 2).factorial : ℚ) := by
  rw [top_eq, top_eq]; unfold R; rw [sum_range_succ]

theorem lob_succ (K : ℕ) :
    lob (K + 1) = lob K + (lo K : ℚ) / ((K + 2).factorial : ℚ) := by
  rw [lob_eq, lob_eq]; unfold R; rw [sum_range_succ]

theorem top_mono : Monotone top := monotone_nat_of_le_succ (fun K => by
  rw [top_succ]; have := hi_pos K
  have : (0 : ℚ) ≤ (hi K : ℚ) / ((K + 2).factorial : ℚ) := by
    apply div_nonneg <;> [exact_mod_cast (by omega : (0 : ℤ) ≤ hi K); positivity]
  linarith)

theorem lob_mono : Monotone lob := monotone_nat_of_le_succ (fun K => by
  rw [lob_succ]; have := lo_nonneg K
  have : (0 : ℚ) ≤ (lo K : ℚ) / ((K + 2).factorial : ℚ) := by
    apply div_nonneg <;> [exact_mod_cast this; positivity]
  linarith)

theorem tl (K : ℕ) : top K + lob K = 1 - 1 / ((K + 1).factorial : ℚ) := by
  induction K with
  | zero => simp [top, lob]
  | succ K ih =>
    rw [top_succ, lob_succ]
    have e : (hi K : ℚ) + (lo K : ℚ) = (K : ℚ) + 1 := by
      unfold hi lo; push_cast; norm_cast; omega
    have hf : ((K + 1 + 1).factorial : ℚ) = ((K : ℚ) + 2) * ((K + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ (K + 1)]; push_cast; ring
    have : top K + (hi K : ℚ) / ((K + 2).factorial : ℚ) + (lob K + (lo K : ℚ) / ((K + 2).factorial : ℚ))
        = (top K + lob K) + ((hi K : ℚ) + (lo K : ℚ)) / ((K + 2).factorial : ℚ) := by ring
    rw [this, ih, e, hf]
    have : ((K + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

theorem dsum {f g : ℕ → ℚ} {K L : ℕ} (hKL : K ≤ L) (h : ∀ k, K ≤ k → k < L → f k ≤ g k) :
    ∑ k ∈ range L, f k - ∑ k ∈ range K, f k ≤ ∑ k ∈ range L, g k - ∑ k ∈ range K, g k := by
  induction L, hKL using Nat.le_induction with
  | base => simp
  | succ L hKL ih =>
    rw [sum_range_succ, sum_range_succ]
    have h1 := h L hKL (by omega)
    have h2 := ih (fun k h1 h2 => h k h1 (by omega))
    linarith

theorem tail (d : ℕ → ℤ) (L' K : ℕ) (hd : valid L' d) (hK : K ≤ L') :
    -(lob L' - lob K) ≤ R d L' - R d K ∧ R d L' - R d K ≤ top L' - top K := by
  rw [top_eq, top_eq, lob_eq, lob_eq]
  unfold R
  constructor
  · have := dsum (f := fun k => -((lo k : ℚ) / ((k + 2).factorial : ℚ)))
      (g := fun k => (d k : ℚ) / ((k + 2).factorial : ℚ)) hK (fun k _ hk => by
        have h := (hd k hk).1
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))
    simp only [sum_neg_distrib] at this
    linarith
  · exact dsum hK (fun k _ hk => div_le_div_of_nonneg_right (by exact_mod_cast (hd k hk).2)
      (by positivity))

theorem reflect_eq {n : ℤ} {L : ℕ} (h : quo L n = 0) : reflect n = R (dig n) L := by
  have h0 : reflect n = R (dig n) (width n + 1) := rfl
  rw [h0, ← R_stable (d := dig n) (digit_zero_of (quo_width n)) (L + (width n + 1)) (by omega),
    R_stable (d := dig n) (digit_zero_of h) _ (by omega)]

theorem int_of_abs_lt {z : ℤ} (h : |(z : ℚ)| < 1) : z = 0 := by
  have : |z| < 1 := by exact_mod_cast h
  rw [abs_lt] at this; omega

/-- Integers in one class modulo `(L+1)!` have reflections closer than `1/(L+1)!`. -/
theorem close {m n : ℤ} {L : ℕ} (h : ((L + 1).factorial : ℤ) ∣ m - n) :
    |reflect m - reflect n| < 1 / ((L + 1).factorial : ℚ) := by
  have hd := dig_of_dvd h
  have hm : reflect m = R (dig m) (L + width m + width n + 2) :=
    reflect_eq (quo_zero_of (quo_width m) _ (by omega))
  have hn : reflect n = R (dig n) (L + width m + width n + 2) :=
    reflect_eq (quo_zero_of (quo_width n) _ (by omega))
  have hK : R (dig m) L = R (dig n) L := by
    unfold R; exact sum_congr rfl (fun k hk => by simp only [dig]; rw [hd k (mem_range.1 hk)])
  obtain ⟨a1, a2⟩ := tail (dig m) (L + width m + width n + 2) L (valid_dig _ m) (by omega)
  obtain ⟨b1, b2⟩ := tail (dig n) (L + width m + width n + 2) L (valid_dig _ n) (by omega)
  have ht := tl (L + width m + width n + 2)
  have ht' := tl L
  have hF : (0 : ℚ) < 1 / ((L + width m + width n + 2 + 1).factorial : ℚ) := by positivity
  rw [abs_sub_lt_iff, hm, hn]
  constructor <;> linarith

/-- Reflections closer than `1/(L+2)!` share their first `L` digits, when the second integer has
no digit from place `L` on. -/
theorem sep {m n : ℤ} {L : ℕ} (hL : 1 ≤ L) (hn : quo L n = 0)
    (h : |reflect m - reflect n| < 1 / ((L + 2).factorial : ℚ)) :
    ∀ k < L, digit k m = digit k n := by
  have hm : reflect m = R (dig m) (L + width m + 1) :=
    reflect_eq (quo_zero_of (quo_width m) _ (by omega))
  rw [reflect_eq hn, hm, abs_lt] at h
  obtain ⟨a1, a2⟩ := tail (dig m) (L + width m + 1) L (valid_dig _ m) (by omega)
  have t1 : top (L + 1) ≤ top (L + width m + 1) := top_mono (by omega)
  have l1 : lob (L + 1) ≤ lob (L + width m + 1) := lob_mono (by omega)
  have t2 := top_succ L
  have l2 := lob_succ L
  have hF2 : (0 : ℚ) < ((L + 2).factorial : ℚ) := by positivity
  have hF1 : (0 : ℚ) < ((L + 1).factorial : ℚ) := by positivity
  have hhi : 1 / ((L + 2).factorial : ℚ) ≤ (hi L : ℚ) / ((L + 2).factorial : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hi_pos L) hF2.le
  have hlo : 1 / ((L + 2).factorial : ℚ) ≤ (lo L : ℚ) / ((L + 2).factorial : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show (1 : ℤ) ≤ lo L by unfold lo; omega))
      hF2.le
  have ht := tl (L + width m + 1)
  have ht' := tl L
  have hw : (0 : ℚ) < 1 / ((L + width m + 1 + 1).factorial : ℚ) := by positivity
  have hD1 : R (dig m) L - R (dig n) L < 1 / ((L + 1).factorial : ℚ) := by linarith
  have hD2 : -(1 / ((L + 1).factorial : ℚ)) < R (dig m) L - R (dig n) L := by linarith
  rw [lt_div_iff₀ hF1] at hD1
  rw [← neg_div, div_lt_iff₀ hF1] at hD2
  have hz : ((Nrev L (dig m) - Nrev L (dig n) : ℤ) : ℚ) =
      (R (dig m) L - R (dig n) L) * ((L + 1).factorial : ℚ) := by
    push_cast; rw [nrev_cast, nrev_cast]; ring
  have h0 := int_of_abs_lt (z := Nrev L (dig m) - Nrev L (dig n)) (by
    rw [hz, abs_lt]; constructor <;> linarith)
  have hR : R (dig m) L = R (dig n) L := by
    have : (R (dig m) L - R (dig n) L) * ((L + 1).factorial : ℚ) = 0 := by
      rw [← hz, h0]; simp
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hF1.ne'
  exact R_inj (valid_dig L m) (valid_dig L n) hR


/-! ## `unreflect` inverts `reflect`, and the image of `reflect` -/

theorem num_mul (x : ℚ) (M : ℕ) (h : x.den ∣ M.factorial) :
    ((x.num * ((M.factorial / x.den : ℕ) : ℤ) : ℤ) : ℚ) = x * (M.factorial : ℚ) := by
  obtain ⟨c, hc⟩ := h
  rw [hc, Nat.mul_div_cancel_left _ x.den_pos]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

theorem len_spec (x : ℚ) : x.den ∣ (len x + 1).factorial := by
  unfold len; exact Nat.find_spec (p := fun m => x.den ∣ (m + 1).factorial) _

theorem isum_stable {f : ℕ → ℤ} {M : ℕ} (h : ∀ k, M ≤ k → f k = 0) :
    ∀ L, M ≤ L → ∑ k ∈ range L, f k = ∑ k ∈ range M, f k := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => rfl
  | succ L hL ih => rw [sum_range_succ, ih, h L hL, add_zero]

/-- The digits of `n` stop below `len (reflect n)`. -/
theorem dig_vanish_len (n : ℤ) : ∀ k, len (reflect n) ≤ k → digit k n = 0 := by
  set M := len (reflect n) with hM
  have hq : quo (M + width n + 1) n = 0 := quo_zero_of (quo_width n) _ (by omega)
  have hx : reflect n = R (dig n) (M + width n + 1) := reflect_eq hq
  have hz := num_mul (reflect n) (M + 1) (len_spec _)
  have hA := nrev_cast M (dig n)
  obtain ⟨a1, a2⟩ := tail (dig n) (M + width n + 1) M (valid_dig _ n) (by omega)
  have ht := tl (M + width n + 1)
  have ht' := tl M
  have m1 := top_mono (show M ≤ M + width n + 1 by omega)
  have m2 := lob_mono (show M ≤ M + width n + 1 by omega)
  have hF : (0 : ℚ) < ((M + 1).factorial : ℚ) := by positivity
  have hw : (0 : ℚ) < 1 / ((M + width n + 1 + 1).factorial : ℚ) := by positivity
  set z : ℤ := (reflect n).num * (((M + 1).factorial / (reflect n).den : ℕ) : ℤ)
  have hD1 : R (dig n) (M + width n + 1) - R (dig n) M < 1 / ((M + 1).factorial : ℚ) := by
    linarith
  have hD2 : -(1 / ((M + 1).factorial : ℚ)) < R (dig n) (M + width n + 1) - R (dig n) M := by
    linarith
  rw [lt_div_iff₀ hF] at hD1
  rw [← neg_div, div_lt_iff₀ hF] at hD2
  have h0 := int_of_abs_lt (z := z - Nrev M (dig n)) (by
    push_cast; rw [hz, hA, hx, abs_lt]; constructor <;> nlinarith)
  have hRR : R (dig n) (M + width n + 1) = R (dig n) M := by
    have : (z : ℚ) - Nrev M (dig n) = 0 := by exact_mod_cast h0
    rw [hz, hA, hx] at this
    have : (R (dig n) (M + width n + 1) - R (dig n) M) * ((M + 1).factorial : ℚ) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hF.ne'
  set d' : ℕ → ℤ := fun k => if k < M then digit k n else 0 with hd'
  have vd' : valid (M + width n + 1) d' := fun k _ => by
    simp only [hd']; split_ifs
    · exact digit_range k n
    · exact ⟨by linarith [lo_nonneg k], by linarith [hi_pos k]⟩
  have hR' : R d' (M + width n + 1) = R d' M :=
    R_stable (fun k hk => by simp only [hd']; rw [if_neg (by omega)]) _ (by omega)
  have hR'' : R d' M = R (dig n) M := by
    unfold R; exact sum_congr rfl (fun k hk => by
      simp only [hd', dig]; rw [if_pos (mem_range.1 hk)])
  have heq := R_inj (valid_dig _ n) vd' (by rw [hRR, hR', hR''])
  intro k hk
  by_cases hkL : k < M + width n + 1
  · have := heq k hkL; simp only [dig, hd'] at this; rw [if_neg (by omega)] at this; exact this
  · exact digit_zero_of hq k (by omega)

theorem reflect_len (n : ℤ) : reflect n = R (dig n) (len (reflect n)) := by
  have h := reflect_eq (n := n) (quo_zero_of (quo_width n) (len (reflect n) + width n + 1) (by omega))
  rw [R_stable (d := dig n) (dig_vanish_len n) (len (reflect n) + width n + 1) (by omega)] at h
  exact h

theorem reflect_bounds (n : ℤ) :
    -bot (len (reflect n)) ≤ reflect n ∧ reflect n ≤ top (len (reflect n)) := by
  have h := reflect_len n
  obtain ⟨a1, a2⟩ := tail (dig n) (len (reflect n)) 0 (valid_dig _ n) (by omega)
  have : R (dig n) 0 = 0 := by simp [R]
  have h0 : top 0 = 0 := by simp [top]
  have h0' : lob 0 = 0 := by simp [lob]
  have hb : lob (len (reflect n)) ≤ bot (len (reflect n)) := by
    rw [bot_eq]; exact lob_mono (by omega)
  constructor <;> linarith

theorem unreflect_reflect (n : ℤ) : unreflect (reflect n) = n := by
  set M := len (reflect n) with hM
  have hN : (reflect n).num * (((M + 1).factorial / (reflect n).den : ℕ) : ℤ) = Nrev M (dig n) := by
    have h1 := num_mul (reflect n) (M + 1) (len_spec _)
    have h2 := nrev_cast M (dig n)
    rw [← reflect_len n] at h2
    have : (((reflect n).num * (((M + 1).factorial / (reflect n).den : ℕ) : ℤ) : ℤ) : ℚ) =
        (Nrev M (dig n) : ℚ) := by rw [h1, h2]; ring
    exact_mod_cast this
  show ∑ j ∈ range (len (reflect n)), bal (len (reflect n) + 1 - j)
      (rquo (len (reflect n)) j ((reflect n).num *
        (((len (reflect n) + 1).factorial / (reflect n).den : ℕ) : ℤ))) *
      ((len (reflect n) - j).factorial : ℤ) = n
  rw [← hM, hN]
  have hs : ∀ j ∈ range M, bal (M + 1 - j) (rquo M j (Nrev M (dig n))) * ((M - j).factorial : ℤ)
      = (fun k => digit k n * ((k + 1).factorial : ℤ)) (M - 1 - j) := by
    intro j hj
    have hj := mem_range.1 hj
    rw [rquo_eq, rev_read M (dig n) (valid_dig _ n) j hj]
    simp only [dig]
    rw [show M - 1 - j + 1 = M - j by omega]
  rw [sum_congr rfl hs, Finset.sum_range_reflect (fun k => digit k n * ((k + 1).factorial : ℤ)) M]
  have hq : quo (M + width n + 1) n = 0 := quo_zero_of (quo_width n) _ (by omega)
  have h1 := fwd_expand n (M + width n + 1)
  rw [hq, mul_zero, add_zero,
    isum_stable (f := fun k => digit k n * ((k + 1).factorial : ℤ))
      (fun k hk => by show digit k n * _ = 0; rw [dig_vanish_len n k hk, zero_mul])
      (M + width n + 1) (by omega)] at h1
  exact h1.symm

/-- Every rational between `-bot K` and `top K` is a reflection. -/
theorem surj (x : ℚ) (K : ℕ) (h1 : -bot K ≤ x) (h2 : x ≤ top K) : ∃ n, reflect n = x := by
  set L := len x + K + 1 with hL
  have hden : x.den ∣ (L + 1).factorial :=
    (len_spec x).trans (Nat.factorial_dvd_factorial (by omega))
  set N : ℤ := x.num * (((L + 1).factorial / x.den : ℕ) : ℤ) with hN
  have hNq : (N : ℚ) = x * ((L + 1).factorial : ℚ) := num_mul x (L + 1) hden
  have hb : bot K ≤ lob L := by rw [bot_eq]; exact lob_mono (by omega)
  have ht : top K ≤ top L := top_mono (by omega)
  have hF : (0 : ℚ) < ((L + 1).factorial : ℚ) := by positivity
  have elo : ∑ i ∈ range L, cc (L + 1 - i) * P (fun i => L + 1 - i) i = Nrev L lo := by
    unfold Nrev; refine sum_congr rfl (fun i hi => ?_)
    rw [Pr, show L + 1 - i = (L - 1 - i) + 2 by have := mem_range.1 hi; omega, cc_two]
  have ehi : ∑ i ∈ range L, (((L + 1 - i : ℕ) : ℤ) - 1 - cc (L + 1 - i)) *
      P (fun i => L + 1 - i) i = Nrev L hi := by
    unfold Nrev; refine sum_congr rfl (fun i hi => ?_)
    rw [Pr, show L + 1 - i = (L - 1 - i) + 2 by have := mem_range.1 hi; omega, cc_two']
  have hlo : (Nrev L lo : ℚ) = ((L + 1).factorial : ℚ) * lob L := by rw [nrev_cast, lob_eq]
  have hhi : (Nrev L hi : ℚ) = ((L + 1).factorial : ℚ) * top L := by rw [nrev_cast, top_eq]
  have v1 : -Nrev L lo ≤ N := by
    have : (-Nrev L lo : ℚ) ≤ N := by rw [hlo, hNq]; nlinarith
    exact_mod_cast this
  have v2 : N ≤ Nrev L hi := by
    have : (N : ℚ) ≤ Nrev L hi := by rw [hhi, hNq]; nlinarith
    exact_mod_cast this
  have hpos : ∀ i < L, 0 < (fun i => L + 1 - i) i := fun i hi => by show 0 < L + 1 - i; omega
  have hv := vanish L (fun i => L + 1 - i) hpos N (by rw [elo]; exact v1) (by rw [ehi]; exact v2)
  have hex := expand (fun i => L + 1 - i) N L hpos
  rw [hv, mul_zero, add_zero] at hex
  set d : ℕ → ℤ := fun k => bal (L + 1 - (L - 1 - k)) (gq (fun i => L + 1 - i) (L - 1 - k) N)
    with hd
  have vd : valid L d := fun k hk => by
    have := bal_range (b := L + 1 - (L - 1 - k)) (by omega) (gq (fun i => L + 1 - i) (L - 1 - k) N)
    simp only [hd]
    rw [show L + 1 - (L - 1 - k) = k + 2 by omega] at this ⊢
    rw [cc_two', cc_two] at this
    exact this
  have hNd : Nrev L d = N := by
    unfold Nrev
    rw [hex]
    refine sum_congr rfl (fun j hj => ?_)
    have hj := mem_range.1 hj
    simp only [hd]
    rw [show L - 1 - (L - 1 - j) = j by omega, Pr]
  obtain ⟨u1, u2⟩ := fwd_uniq L d 0 vd
  refine ⟨∑ j ∈ range L, d j * ((j + 1).factorial : ℤ) + ((L + 1).factorial : ℤ) * 0, ?_⟩
  rw [reflect_eq u2]
  have hRd : R (dig (∑ j ∈ range L, d j * ((j + 1).factorial : ℤ) + ((L + 1).factorial : ℤ) * 0))
      L = R d L := by
    unfold R; exact sum_congr rfl (fun k hk => by simp only [dig]; rw [u1 k (mem_range.1 hk)])
  rw [hRd]
  have := nrev_cast L d
  rw [hNd, hNq] at this
  have : (x - R d L) * ((L + 1).factorial : ℚ) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hF.ne'

end OMA.P_mo_243932_c2

namespace OMA.P_mo_243932_c2
open OMA.S_mo_243932_c2

def pl (f : ℕ → ℚ) (y : ℚ) : ℚ :=
  f ⌊y⌋.toNat + (y - ⌊y⌋.toNat) * (f (⌊y⌋.toNat + 1) - f ⌊y⌋.toNat)

def inv (f : ℕ → ℚ) (x : ℚ) (M : ℕ) : ℚ :=
  ((Finset.range (M + 1)).filter (fun k => f (k + 1) ≤ x)).card +
    (x - f ((Finset.range (M + 1)).filter (fun k => f (k + 1) ≤ x)).card) /
      (f (((Finset.range (M + 1)).filter (fun k => f (k + 1) ≤ x)).card + 1) -
        f ((Finset.range (M + 1)).filter (fun k => f (k + 1) ≤ x)).card)

/-- The integer part of a nonnegative rational, as a natural number. -/
lemma floor_bounds {y : ℚ} (hy : 0 ≤ y) :
    ((⌊y⌋.toNat : ℕ) : ℚ) ≤ y ∧ y < ((⌊y⌋.toNat : ℕ) : ℚ) + 1 := by
  have h0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.2 hy
  have hc : ((⌊y⌋.toNat : ℕ) : ℚ) = ((⌊y⌋ : ℤ) : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [hc]
  exact ⟨Int.floor_le y, Int.lt_floor_add_one y⟩

lemma floor_toNat_eq {K : ℕ} {t : ℚ} (h0 : 0 ≤ t) (h1 : t < 1) : ⌊(K : ℚ) + t⌋.toNat = K := by
  have : ⌊(K : ℚ) + t⌋ = (K : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [this, Int.toNat_natCast]

lemma gap_pos {f : ℕ → ℚ} (hf : StrictMono f) (k : ℕ) : 0 < f (k + 1) - f k :=
  sub_pos.2 (hf (Nat.lt_succ_self k))

theorem pl_piece {f : ℕ → ℚ} (hf : StrictMono f) {y : ℚ} (hy : 0 ≤ y) :
    f ⌊y⌋.toNat ≤ pl f y ∧ pl f y < f (⌊y⌋.toNat + 1) := by
  obtain ⟨h1, h2⟩ := floor_bounds hy
  have hd := gap_pos hf ⌊y⌋.toNat
  unfold pl
  constructor
  · nlinarith
  · nlinarith

theorem pl_lt {f : ℕ → ℚ} (hf : StrictMono f) {y y' : ℚ} (hy : 0 ≤ y) (h : y < y') :
    pl f y < pl f y' := by
  have hy' : 0 ≤ y' := le_of_lt (lt_of_le_of_lt hy h)
  have hn : ⌊y⌋.toNat ≤ ⌊y'⌋.toNat := Int.toNat_le_toNat (Int.floor_le_floor h.le)
  rcases hn.lt_or_eq with hlt | heq
  · calc pl f y < f (⌊y⌋.toNat + 1) := (pl_piece hf hy).2
      _ ≤ f ⌊y'⌋.toNat := hf.monotone hlt
      _ ≤ pl f y' := (pl_piece hf hy').1
  · unfold pl
    rw [← heq]
    have hd := gap_pos hf ⌊y⌋.toNat
    nlinarith

theorem pl_lip {f : ℕ → ℚ} (_hf : StrictMono f) (hg : ∀ k, f (k + 1) - f k ≤ 1) {y y' : ℚ}
    (hy : 0 ≤ y) (h : y ≤ y') : pl f y' - pl f y ≤ y' - y := by
  set g : ℕ → ℚ := fun k => f k - k with hgdef
  have hanti : Antitone g := by
    refine antitone_nat_of_succ_le fun k => ?_
    simp only [hgdef]
    push_cast
    linarith [hg k]
  have hy' : 0 ≤ y' := le_trans hy h
  -- `pl f z - z` is the linear interpolation of `g`
  have key : ∀ z : ℚ, 0 ≤ z → pl f z - z =
      (1 - (z - ⌊z⌋.toNat)) * g ⌊z⌋.toNat + (z - ⌊z⌋.toNat) * g (⌊z⌋.toNat + 1) := by
    intro z _
    simp only [pl, hgdef]
    push_cast
    ring
  have hn : ⌊y⌋.toNat ≤ ⌊y'⌋.toNat := Int.toNat_le_toNat (Int.floor_le_floor h)
  obtain ⟨a1, a2⟩ := floor_bounds hy
  obtain ⟨b1, b2⟩ := floor_bounds hy'
  suffices pl f y' - y' ≤ pl f y - y by linarith
  rw [key y hy, key y' hy']
  rcases hn.lt_or_eq with hlt | heq
  · have e1 := hanti (Nat.le_succ ⌊y⌋.toNat)
    have e2 := hanti (Nat.le_succ ⌊y'⌋.toNat)
    have e3 : g ⌊y'⌋.toNat ≤ g (⌊y⌋.toNat + 1) := hanti hlt
    nlinarith
  · rw [← heq] at b1 b2 ⊢
    have hd := hg ⌊y⌋.toNat
    simp only [hgdef]
    push_cast
    nlinarith

/-- The counted breakpoints are exactly those below the piece of `x`. -/
lemma filter_eq {f : ℕ → ℚ} (hf : StrictMono f) {x : ℚ} {K M : ℕ} (hK1 : f K ≤ x)
    (hK2 : x < f (K + 1)) (hKM : K ≤ M + 1) :
    (Finset.range (M + 1)).filter (fun k => f (k + 1) ≤ x) = Finset.range K := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, hk⟩
    by_contra hlt
    push Not at hlt
    have : f (K + 1) ≤ f (k + 1) := hf.monotone (by omega)
    linarith
  · intro hk
    exact ⟨by omega, le_trans (hf.monotone (by omega : k + 1 ≤ K)) hK1⟩

lemma inv_eq {f : ℕ → ℚ} (hf : StrictMono f) {x : ℚ} {K M : ℕ} (hK1 : f K ≤ x)
    (hK2 : x < f (K + 1)) (hKM : K ≤ M + 1) :
    inv f x M = K + (x - f K) / (f (K + 1) - f K) := by
  unfold inv
  rw [filter_eq hf hK1 hK2 hKM, Finset.card_range]

theorem inv_pl {f : ℕ → ℚ} (hf : StrictMono f) {y : ℚ} (hy : 0 ≤ y) {M : ℕ}
    (hM : ⌊y⌋.toNat ≤ M + 1) : inv f (pl f y) M = y := by
  obtain ⟨h1, h2⟩ := pl_piece hf hy
  rw [inv_eq hf h1 h2 hM]
  have hd := gap_pos hf ⌊y⌋.toNat
  unfold pl
  field_simp
  ring

theorem pl_inv {f : ℕ → ℚ} (hf : StrictMono f) {x : ℚ} {M : ℕ} (h0 : f 0 ≤ x)
    (h1 : x < f (M + 1)) : 0 ≤ inv f x M ∧ pl f (inv f x M) = x := by
  have hex : ∃ K, x < f (K + 1) := ⟨M, h1⟩
  set K := Nat.find hex with hKdef
  have hK2 : x < f (K + 1) := Nat.find_spec hex
  have hKM : K ≤ M := Nat.find_min' hex h1
  have hK1 : f K ≤ x := by
    rcases Nat.eq_zero_or_eq_succ_pred K with hz | hs
    · rw [hz]; exact h0
    · have := Nat.find_min hex (show K - 1 < K by omega)
      push Not at this
      rwa [show K - 1 + 1 = K by omega] at this
  rw [inv_eq hf hK1 hK2 (by omega)]
  have hd := gap_pos hf K
  have t0 : 0 ≤ (x - f K) / (f (K + 1) - f K) := div_nonneg (by linarith) hd.le
  have t1 : (x - f K) / (f (K + 1) - f K) < 1 := by
    rw [div_lt_one hd]; linarith
  refine ⟨by positivity, ?_⟩
  unfold pl
  rw [floor_toNat_eq t0 t1]
  field_simp
  ring


/-! ## Piece 2 for lane 1: top, bot, squeeze and stretch. Prove these; keep the statements. -/

lemma top_step (k : ℕ) :
    top (k + 1) = top k + (((k + 2) / 2 : ℕ) : ℚ) / ((k + 2).factorial : ℚ) := by
  simp only [top, Finset.sum_range_succ]

lemma bot_succ (k : ℕ) :
    bot (k + 1) = bot k + (((k + 2) / 2 : ℕ) : ℚ) / ((k + 3).factorial : ℚ) := by
  simp only [bot, Finset.sum_range_succ (n := k + 1)]

lemma half_pos (k : ℕ) : (0 : ℚ) < (((k + 2) / 2 : ℕ) : ℚ) := by
  have : 1 ≤ (k + 2) / 2 := by omega
  exact_mod_cast this

lemma half_le_fact (k j : ℕ) (hj : k + 2 ≤ j) :
    (((k + 2) / 2 : ℕ) : ℚ) / (j.factorial : ℚ) ≤ 1 := by
  have hpos : (0 : ℚ) < (j.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos j
  rw [div_le_one hpos]
  have h1 : (k + 2) / 2 ≤ j.factorial :=
    le_trans (Nat.div_le_self _ _) (le_trans hj (Nat.self_le_factorial j))
  exact_mod_cast h1

theorem top_zero : top 0 = 0 := by
  simp [top]

theorem bot_zero : bot 0 = 0 := by
  simp [bot]

theorem top_strict : StrictMono top := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [top_step]
  have := half_pos k
  have : (0 : ℚ) < ((k + 2).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  have : (0 : ℚ) < (((k + 2) / 2 : ℕ) : ℚ) / ((k + 2).factorial : ℚ) := by positivity
  linarith

theorem bot_strict : StrictMono bot := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [bot_succ]
  have := half_pos k
  have : (0 : ℚ) < ((k + 3).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  have : (0 : ℚ) < (((k + 2) / 2 : ℕ) : ℚ) / ((k + 3).factorial : ℚ) := by positivity
  linarith

theorem top_gap (k : ℕ) : top (k + 1) - top k ≤ 1 := by
  rw [top_step]
  have := half_le_fact k (k + 2) le_rfl
  linarith

theorem bot_gap (k : ℕ) : bot (k + 1) - bot k ≤ 1 := by
  rw [bot_succ]
  have := half_le_fact k (k + 3) (by omega)
  linarith

lemma squeeze_eq (y : ℚ) : squeeze y = if 0 ≤ y then pl top y else -(pl bot (-y)) := rfl

lemma stretch_eq (x : ℚ) :
    stretch x = if 0 ≤ x then inv top x (len x) else -(inv bot (-x) (len x)) := rfl

lemma pl_zero (f : ℕ → ℚ) : pl f 0 = f 0 := by
  simp [pl]

lemma pl_nonneg {f : ℕ → ℚ} (hf : StrictMono f) (h0 : f 0 = 0) {y : ℚ} (hy : 0 ≤ y) :
    0 ≤ pl f y := by
  have := (pl_piece hf hy).1
  have : f 0 ≤ f ⌊y⌋.toNat := hf.monotone (Nat.zero_le _)
  linarith

lemma pl_pos {f : ℕ → ℚ} (hf : StrictMono f) (h0 : f 0 = 0) {y : ℚ} (hy : 0 < y) :
    0 < pl f y := by
  have := pl_lt hf le_rfl hy
  rwa [pl_zero, h0] at this

theorem squeeze_strict : StrictMono squeeze := by
  intro y y' h
  rw [squeeze_eq, squeeze_eq]
  by_cases hy : 0 ≤ y
  · rw [if_pos hy, if_pos (le_trans hy h.le)]
    exact pl_lt top_strict hy h
  · rw [if_neg hy]
    push Not at hy
    by_cases hy' : 0 ≤ y'
    · rw [if_pos hy']
      have := pl_pos bot_strict bot_zero (neg_pos.2 hy)
      have := pl_nonneg top_strict top_zero hy'
      linarith
    · rw [if_neg hy']
      push Not at hy'
      have := pl_lt bot_strict (neg_nonneg.2 hy'.le) (neg_lt_neg h)
      linarith

theorem squeeze_lip {y y' : ℚ} (h : y ≤ y') : squeeze y' - squeeze y ≤ y' - y := by
  rw [squeeze_eq, squeeze_eq]
  by_cases hy : 0 ≤ y
  · rw [if_pos hy, if_pos (le_trans hy h)]
    exact pl_lip top_strict top_gap hy h
  · rw [if_neg hy]
    push Not at hy
    by_cases hy' : 0 ≤ y'
    · rw [if_pos hy']
      have h1 := pl_lip top_strict top_gap le_rfl hy'
      have h2 := pl_lip bot_strict bot_gap le_rfl (neg_nonneg.2 hy.le)
      rw [pl_zero, top_zero] at h1
      rw [pl_zero, bot_zero] at h2
      linarith
    · rw [if_neg hy']
      push Not at hy'
      have := pl_lip bot_strict bot_gap (neg_nonneg.2 hy'.le) (neg_le_neg h)
      linarith

lemma top_nonneg (K : ℕ) : 0 ≤ top K := by
  have := top_strict.monotone (Nat.zero_le K); rwa [top_zero] at this

lemma bot_nonneg (K : ℕ) : 0 ≤ bot K := by
  have := bot_strict.monotone (Nat.zero_le K); rwa [bot_zero] at this

theorem squeeze_mem (y : ℚ) : ∃ K : ℕ, -bot K ≤ squeeze y ∧ squeeze y ≤ top K := by
  rw [squeeze_eq]
  by_cases hy : 0 ≤ y
  · rw [if_pos hy]
    refine ⟨⌊y⌋.toNat + 1, ?_, (pl_piece top_strict hy).2.le⟩
    have := pl_nonneg top_strict top_zero hy
    have := bot_nonneg (⌊y⌋.toNat + 1)
    linarith
  · rw [if_neg hy]
    push Not at hy
    have hny : 0 ≤ -y := neg_nonneg.2 hy.le
    refine ⟨⌊-y⌋.toNat + 1, ?_, ?_⟩
    · have := (pl_piece bot_strict hny).2
      linarith
    · have := pl_nonneg bot_strict bot_zero hny
      have := top_nonneg (⌊-y⌋.toNat + 1)
      linarith

theorem stretch_squeeze {y : ℚ}
    (h : -bot (len (squeeze y)) ≤ squeeze y ∧ squeeze y ≤ top (len (squeeze y))) :
    stretch (squeeze y) = y := by
  set x := squeeze y with hx
  rw [stretch_eq]
  by_cases hy : 0 ≤ y
  · have hxe : x = pl top y := by rw [hx, squeeze_eq, if_pos hy]
    have hx0 : 0 ≤ x := hxe ▸ pl_nonneg top_strict top_zero hy
    rw [if_pos hx0]
    have hM : ⌊y⌋.toNat ≤ len x + 1 := by
      by_contra hlt
      push Not at hlt
      have h1 := (pl_piece top_strict hy).1
      have h2 : top (len x) < top ⌊y⌋.toNat := top_strict (by omega)
      rw [← hxe] at h1
      linarith [h.2]
    rw [congrArg (fun z => inv top z (len x)) hxe]
    exact inv_pl top_strict hy hM
  · push Not at hy
    have hny : 0 ≤ -y := neg_nonneg.2 hy.le
    have hxe : x = -(pl bot (-y)) := by rw [hx, squeeze_eq, if_neg (not_le.2 hy)]
    have hp := pl_pos bot_strict bot_zero (neg_pos.2 hy)
    have hx0 : ¬ 0 ≤ x := by rw [hxe]; linarith
    rw [if_neg hx0]
    have hnx : -x = pl bot (-y) := by rw [hxe, neg_neg]
    rw [hnx]
    have : inv bot (pl bot (-y)) (len x) = -y := by
      refine inv_pl bot_strict hny ?_
      by_contra hlt
      push Not at hlt
      have h1 := (pl_piece bot_strict hny).1
      have h2 : bot (len x) < bot ⌊-y⌋.toNat := bot_strict (by omega)
      have h3 := h.1
      rw [hxe] at h3
      linarith
    rw [this, neg_neg]

theorem squeeze_stretch {x : ℚ} (h : -bot (len x) ≤ x ∧ x ≤ top (len x)) :
    squeeze (stretch x) = x := by
  rw [stretch_eq]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx]
    obtain ⟨h0, h1⟩ := pl_inv top_strict (M := len x) (by rw [top_zero]; exact hx)
      (lt_of_le_of_lt h.2 (top_strict (Nat.lt_succ_self _)))
    rw [squeeze_eq, if_pos h0, h1]
  · rw [if_neg hx]
    push Not at hx
    obtain ⟨h0, h1⟩ := pl_inv bot_strict (M := len x) (x := -x) (by rw [bot_zero]; linarith)
      (lt_of_le_of_lt (by linarith [h.1]) (bot_strict (Nat.lt_succ_self _)))
    set z := inv bot (-x) (len x) with hz
    have hzpos : 0 < z := by
      rcases h0.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, pl_zero, bot_zero] at h1; linarith
    rw [squeeze_eq, if_neg (by linarith), neg_neg, h1, neg_neg]

end OMA.P_mo_243932_c2

/-! ## The two maps -/

namespace OMA.P_mo_243932_c2
open OMA.S_mo_243932_c2 Finset

theorem toZ_toQ (n : ℤ) : toZ (toQ n) = n := by
  unfold S_mo_243932_c2.toZ toQ
  rw [squeeze_stretch (reflect_bounds n), unreflect_reflect]

theorem reflect_toZ (y : ℚ) : reflect (toZ y) = squeeze y := by
  obtain ⟨K, h1, h2⟩ := squeeze_mem y
  obtain ⟨n, hn⟩ := surj (squeeze y) K h1 h2
  unfold S_mo_243932_c2.toZ; rw [← hn, unreflect_reflect]

theorem toQ_toZ (y : ℚ) : toQ (toZ y) = y := by
  unfold toQ
  rw [reflect_toZ]
  apply stretch_squeeze
  rw [← reflect_toZ]
  exact reflect_bounds _

theorem fact_small {η : ℚ} (hη : 0 < η) : ∃ K : ℕ, 1 / ((K + 1).factorial : ℚ) < η := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
  refine ⟨K, ?_⟩
  have h1 : (K : ℚ) + 1 ≤ ((K + 1).factorial : ℚ) := by
    exact_mod_cast Nat.self_le_factorial (K + 1)
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hη] at hK
  nlinarith

theorem toQ_cont : @Continuous ℤ ℚ evenlySpaced inferInstance toQ := by
  rw [@Metric.continuous_iff' ℚ ℤ _ evenlySpaced toQ]
  intro n ε hε
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hs := squeeze_strict
  have hη : 0 < min (squeeze (toQ n) - squeeze (toQ n - q)) (squeeze (toQ n + q) - squeeze (toQ n)) :=
    lt_min (by linarith [hs (show toQ n - q < toQ n by linarith)])
      (by linarith [hs (show toQ n < toQ n + q by linarith)])
  have hη1 := min_le_left (squeeze (toQ n) - squeeze (toQ n - q)) (squeeze (toQ n + q) - squeeze (toQ n))
  have hη2 := min_le_right (squeeze (toQ n) - squeeze (toQ n - q)) (squeeze (toQ n + q) - squeeze (toQ n))
  obtain ⟨K, hK⟩ := fact_small hη
  have hopen : @IsOpen ℤ evenlySpaced {m | ((K + 1).factorial : ℤ) ∣ m - n} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨n, ((K + 1).factorial : ℤ), by positivity, rfl⟩
  filter_upwards [@IsOpen.mem_nhds ℤ evenlySpaced n _ hopen (by simp)] with m hm
  have hc := close hm
  have e1 : squeeze (toQ m) = reflect m := squeeze_stretch (reflect_bounds m)
  have e2 : squeeze (toQ n) = reflect n := squeeze_stretch (reflect_bounds n)
  rw [abs_sub_lt_iff] at hc
  have key : |toQ m - toQ n| < q := by
    rw [abs_sub_lt_iff]
    constructor
    · by_contra hcon
      have := hs.monotone (show toQ n + q ≤ toQ m by linarith [not_lt.mp hcon])
      linarith
    · by_contra hcon
      have := hs.monotone (show toQ m ≤ toQ n - q by linarith [not_lt.mp hcon])
      linarith
  rw [Rat.dist_eq]
  have h' : ((|toQ m - toQ n| : ℚ) : ℝ) < (q : ℝ) := by exact_mod_cast key
  push_cast at h'
  linarith

theorem toZ_cont : @Continuous ℚ ℤ inferInstance evenlySpaced toZ := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s ⟨a, b, hb, rfl⟩
  rw [Metric.isOpen_iff]
  intro y hy
  have hya : b ∣ toZ y - a := hy
  have hq : quo (width (toZ y) + 1 + b.toNat) (toZ y) = 0 :=
    quo_zero_of (quo_width (toZ y)) _ (by omega)
  refine ⟨((1 / ((width (toZ y) + 1 + b.toNat + 2).factorial : ℚ) : ℚ) : ℝ), by positivity,
    fun y' hy' => ?_⟩
  rw [Metric.mem_ball, Rat.dist_eq] at hy'
  have h1 : |y' - y| < 1 / ((width (toZ y) + 1 + b.toNat + 2).factorial : ℚ) := by
    exact_mod_cast hy'
  have hlip : |squeeze y' - squeeze y| ≤ |y' - y| := by
    rcases le_total y y' with h | h
    · have l := squeeze_lip h
      have m := squeeze_strict.monotone h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have l := squeeze_lip h
      have m := squeeze_strict.monotone h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have h2 : |reflect (toZ y') - reflect (toZ y)| <
      1 / ((width (toZ y) + 1 + b.toNat + 2).factorial : ℚ) := by
    rw [reflect_toZ, reflect_toZ]; linarith
  have hdvd := dvd_of_dig (sep (by omega) hq h2)
  have hbF : b ∣ ((width (toZ y) + 1 + b.toNat + 1).factorial : ℤ) := by
    have e1 : b.toNat ∣ (width (toZ y) + 1 + b.toNat + 1).factorial :=
      Nat.dvd_factorial (by omega) (by omega)
    have e2 : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← e2]; exact_mod_cast e1
  show b ∣ toZ y' - a
  have := dvd_add (dvd_trans hbF hdvd) hya
  rwa [sub_add_sub_cancel] at this

theorem homeo_pair :
    Function.LeftInverse toZ toQ ∧ Function.RightInverse toZ toQ ∧
      @Continuous ℤ ℚ evenlySpaced inferInstance toQ ∧
      @Continuous ℚ ℤ inferInstance evenlySpaced toZ :=
  ⟨toZ_toQ, toQ_toZ, toQ_cont, toZ_cont⟩

end OMA.P_mo_243932_c2

theorem OMA.solution : type_of% @OMA.S_mo_243932_c2.main :=
  OMA.P_mo_243932_c2.homeo_pair
