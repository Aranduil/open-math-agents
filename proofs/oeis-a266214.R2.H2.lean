import OMAReductions.R_oeis_a266214_R2
import Mathlib

open OMA.S_oeis_a266214

namespace OMA.P_oeis_a266214_R2

lemma faulhaber_two (p : ℕ) (hp : 0 < p) :
    (∑ i ∈ Finset.range p, 2 * bernoulli i * ((p + 1).choose i : ℚ) * 2 ^ (p - i)) +
      2 * bernoulli p * ((p : ℚ) + 1) = (p : ℚ) + 1 := by
  have h := sum_range_pow 2 p
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, Nat.cast_one, zero_pow hp.ne', one_pow, zero_add,
    Nat.cast_ofNat, ← Finset.sum_div] at h
  have h' := (eq_div_iff (by positivity : (p : ℚ) + 1 ≠ 0)).mp h
  rw [one_mul, Finset.sum_range_succ] at h'
  refine Eq.trans ?_ h'.symm
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show p + 1 - i = p - i + 1 by omega, pow_succ]
    ring
  · rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one,
      show p + 1 - p = 1 by omega, pow_one]
    ring

lemma val_sum {s : Finset ℕ} {f : ℕ → ℚ}
    (h : ∀ i ∈ s, f i ≠ 0 → 1 ≤ padicValRat 2 (f i))
    (hne : ∑ i ∈ s, f i ≠ 0) : 1 ≤ padicValRat 2 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hne ⊢
    by_cases ha0 : f a = 0
    · rw [ha0, zero_add] at hne ⊢
      exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hne
    have hva := h a (Finset.mem_insert_self _ _) ha0
    by_cases hs0 : ∑ i ∈ s, f i = 0
    · rwa [hs0, add_zero]
    have hvs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hs0
    rcases le_total (padicValRat 2 (f a)) (padicValRat 2 (∑ i ∈ s, f i)) with hl | hl
    · exact hva.trans (padicValRat.le_padicValRat_add_of_le hne hl)
    · rw [add_comm] at hne ⊢
      exact hvs.trans (padicValRat.le_padicValRat_add_of_le hne hl)

lemma val_two : padicValRat 2 2 = 1 := by
  change padicValRat 2 (↑(2 : ℕ) : ℚ) = 1
  rw [padicValRat.of_nat, padicValNat.self (by decide : 1 < 2)]
  norm_num

lemma bern_unit (p : ℕ) (hp : 0 < p) (he : Even p) :
    2 * bernoulli p ≠ 0 ∧ padicValRat 2 (2 * bernoulli p) = 0 := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    let f := fun i : ℕ => 2 * bernoulli i * ((p + 1).choose i : ℚ) * 2 ^ (p - i)
    have hf : ∀ i ∈ Finset.range p, f i ≠ 0 → 1 ≤ padicValRat 2 (f i) := by
      intro i hi hne
      have hip := Finset.mem_range.mp hi
      dsimp [f] at hne ⊢
      have hmul := left_ne_zero_of_mul hne
      have hb := left_ne_zero_of_mul hmul
      have hc := right_ne_zero_of_mul hmul
      have hv : 0 ≤ padicValRat 2 (2 * bernoulli i) := by
        by_cases hi0 : i = 0
        · rw [hi0, bernoulli_zero, mul_one, val_two]
          decide
        rcases Nat.even_or_odd i with hie | hio
        · exact le_of_eq (ih i hip (by omega) hie).2.symm
        by_cases hi1 : i = 1
        · rw [hi1, bernoulli_one]
          norm_num
        rw [bernoulli_eq_zero_of_odd hio (by omega), mul_zero] at hb
        exact (hb rfl).elim
      rw [padicValRat.mul hmul (by positivity), padicValRat.mul hb hc,
        padicValRat.of_nat, padicValRat.pow, val_two, mul_one]
      omega
    have hodd : ¬ 2 ∣ p + 1 := by
      have := even_iff_two_dvd.mp he
      omega
    have hvp : padicValRat 2 ((p : ℚ) + 1) = 0 := by
      rw [← Nat.cast_add_one, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hodd]
      rfl
    let s := ∑ i ∈ Finset.range p, f i
    have heq : 2 * bernoulli p * ((p : ℚ) + 1) = ((p : ℚ) + 1) + -s := by
      have h : s + 2 * bernoulli p * ((p : ℚ) + 1) = (p : ℚ) + 1 := faulhaber_two p hp
      linarith
    have hu : ((p : ℚ) + 1) + -s ≠ 0 ∧ padicValRat 2 (((p : ℚ) + 1) + -s) = 0 := by
      by_cases hs : s = 0
      · rw [hs, neg_zero, add_zero]
        exact ⟨by positivity, hvp⟩
      have hvs : 1 ≤ padicValRat 2 s := val_sum hf hs
      have hn : ((p : ℚ) + 1) + -s ≠ 0 := by
        intro h
        have h' : (p : ℚ) + 1 = s := by linarith
        rw [← h', hvp] at hvs
        omega
      refine ⟨hn, (padicValRat.add_eq_of_lt hn (by positivity) (neg_ne_zero.mpr hs) ?_).trans hvp⟩
      rw [padicValRat.neg, hvp]
      omega
    rw [← heq] at hu
    have hb := left_ne_zero_of_mul hu.1
    refine ⟨hb, ?_⟩
    have hv := hu.2
    rw [padicValRat.mul hb (by positivity), hvp, add_zero] at hv
    exact hv

lemma numerator_even (q : ℚ) (hq : q ≠ 0) :
    2 ∣ q.num.natAbs ↔ 0 < padicValRat 2 q := by
  change 2 ∣ q.num.natAbs ↔
    0 < (padicValNat 2 q.num.natAbs : ℤ) - padicValNat 2 q.den
  constructor
  · intro hd
    have hden : ¬ 2 ∣ q.den := by
      intro h
      have hh := Nat.dvd_gcd hd h
      rw [q.reduced.gcd_eq_one] at hh
      norm_num at hh
    have hn : q.num.natAbs ≠ 0 := by simpa using hq
    have hv : 1 ≤ padicValNat 2 q.num.natAbs := one_le_padicValNat_of_dvd hn hd
    rw [padicValNat.eq_zero_of_not_dvd hden]
    omega
  · intro hv
    by_contra hd
    rw [padicValNat.eq_zero_of_not_dvd hd] at hv
    omega

lemma ds_two_mul (m : ℕ) : (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * m),
    Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2), List.sum_cons, zero_add]

lemma ds_two_mul_add_one (m : ℕ) :
    (Nat.digits 2 (2 * m + 1)).sum = (Nat.digits 2 m).sum + 1 := by
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * m + 1),
    show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega, List.sum_cons, add_comm]

lemma ds_pow_mul (i x : ℕ) : (Nat.digits 2 (2 ^ i * x)).sum = (Nat.digits 2 x).sum := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, ds_two_mul, ih]

lemma ds_one : (Nat.digits 2 1).sum = 1 := by norm_num

lemma ds_two_pows (i j : ℕ) (h : i ≤ j) : (Nat.digits 2 (2 ^ i + 2 ^ j)).sum ≤ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 2 ^ i + 2 ^ (i + k) = 2 ^ i * (2 ^ k + 1) by rw [pow_add]; ring, ds_pow_mul]
  cases k with
  | zero =>
    rw [show 2 ^ 0 + 1 = 2 * 1 by norm_num, ds_two_mul, ds_one]
    omega
  | succ k =>
    have h1 : (Nat.digits 2 (2 ^ k)).sum = 1 := by
      simpa [ds_one] using ds_pow_mul k 1
    rw [pow_succ', ds_two_mul_add_one, h1]

lemma ds_eq_zero (m : ℕ) (h : (Nat.digits 2 m).sum = 0) : m = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [ds_two_mul] at h
      rcases Nat.eq_zero_or_pos k with hk | hk
      · omega
      have := ih k (by omega) h
      omega
    · rw [ds_two_mul_add_one] at h
      omega

lemma ds_eq_one (m : ℕ) (hm : 0 < m) (h : (Nat.digits 2 m).sum ≤ 1) : ∃ i, m = 2 ^ i := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [ds_two_mul] at h
      obtain ⟨i, hi⟩ := ih k (by omega) (by omega) h
      exact ⟨i + 1, by rw [hi, pow_succ']⟩
    · rw [ds_two_mul_add_one] at h
      have hk := ds_eq_zero k (by omega)
      exact ⟨0, by rw [pow_zero]; omega⟩

lemma ds_le_two (m : ℕ) (hm : 0 < m) (h : (Nat.digits 2 m).sum ≤ 2) :
    m = 1 ∨ ∃ i j, m = 2 ^ i + 2 ^ j := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [ds_two_mul] at h
      right
      rcases ih k (by omega) (by omega) h with hk | ⟨i, j, hk⟩
      · exact ⟨0, 0, by rw [hk]; norm_num⟩
      · exact ⟨i + 1, j + 1, by rw [hk, pow_succ', pow_succ', mul_add]⟩
    · rw [ds_two_mul_add_one] at h
      rcases Nat.eq_zero_or_pos k with hk | hk
      · left
        omega
      obtain ⟨i, hi⟩ := ds_eq_one k hk (by omega)
      right
      exact ⟨i + 1, 0, by rw [hi, pow_succ', pow_zero]⟩

lemma ds_char (m : ℕ) (hm : 0 < m) :
    (m = 1 ∨ ∃ i j, m = 2 ^ i + 2 ^ j) ↔ (Nat.digits 2 m).sum ≤ 2 := by
  constructor
  · rintro (rfl | ⟨i, j, rfl⟩)
    · rw [ds_one]
      omega
    · rcases le_total i j with h | h
      · exact ds_two_pows i j h
      · rw [add_comm]
        exact ds_two_pows j i h
  · exact ds_le_two m hm

end OMA.P_oeis_a266214_R2

open OMA.P_oeis_a266214_R2 in
theorem OMA.solution : OMA.R_oeis_a266214_R2.H2 := by
  unfold OMA.R_oeis_a266214_R2.H2
  intro n hn he
  have hd : 2 ∣ n := even_iff_two_dvd.mp he
  have hg (m : ℕ) : 2 ∣ Nat.gcd n m ↔ 2 ∣ m := by
    exact ⟨fun h => h.trans (Nat.gcd_dvd_right n m), Nat.dvd_gcd hd⟩
  unfold g
  rw [hg]
  unfold r IsSumTwoPow2
  obtain ⟨hb, hv⟩ := bern_unit (2 * n) (by omega) (even_two_mul n)
  have hb' := right_ne_zero_of_mul hb
  rw [padicValRat.mul (by norm_num) hb', val_two] at hv
  have hf : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  have hp : (2 : ℚ) ^ (2 * n - 1) ≠ 0 := by positivity
  rw [numerator_even _ (div_ne_zero (mul_ne_zero hp hb') hf),
    padicValRat.div (mul_ne_zero hp hb') hf, padicValRat.mul hp hb',
    padicValRat.pow, val_two, padicValRat.of_nat]
  have h₂ := sub_one_mul_padicValNat_factorial (p := 2) (2 * n)
  rw [show 2 - 1 = 1 from rfl, one_mul] at h₂
  have hle := Nat.digit_sum_le 2 (2 * n)
  have hm : n = 2 * (n / 2) := by omega
  have e1 : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 (n / 2)).sum := by
    rw [ds_two_mul]
    conv_lhs => rw [hm]
    rw [ds_two_mul]
  rw [e1] at h₂ hle
  have key := ds_char (n / 2) (by omega)
  have hiff : (0 : ℤ) < ((2 * n - 1 : ℕ) : ℤ) * 1 + padicValRat 2 (bernoulli (2 * n))
      - (padicValNat 2 (2 * n).factorial : ℤ) ↔ ¬ (Nat.digits 2 (n / 2)).sum ≤ 2 := by
    omega
  rw [hiff, ← key, not_or]