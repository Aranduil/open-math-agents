import OMAStatements.S_oeis_a132827_c2
import Mathlib

namespace OMA.P_oeis_a132827_c2

open OMA.S_oeis_a132827_c2 Real goldenRatio

/-- The floor in the definition of `b`. -/
noncomputable def q (i : ℕ) : ℕ := ⌊(i : ℝ) / φ⌋₊

lemma q_le_self (i : ℕ) : q i ≤ i :=
  Nat.floor_le_of_le (div_le_self (by positivity) one_lt_goldenRatio.le)

lemma A_eq (i j : ℕ) :
    A i j = (i - q i + 1) * Nat.fib (2 * j) + q i * Nat.fib (2 * j + 1) := by
  unfold A
  rw [show b i = i - q i from rfl, Nat.sub_sub_self (q_le_self i)]

/-- The first column is `floor (i φ) + 1`. -/
lemma A_one (i : ℕ) : A i 1 = ⌊(i : ℝ) * φ⌋₊ + 1 := by
  have h : i ≤ ⌊(i : ℝ) * φ⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right (by positivity) one_lt_goldenRatio.le)
  have e : q i = ⌊(i : ℝ) * φ⌋₊ - i := by
    rw [q, ← Nat.floor_sub_natCast, div_eq_mul_inv, inv_goldenRatio]
    congr 1
    linear_combination -(i : ℝ) * goldenRatio_add_goldenConj
  have := q_le_self i
  simp [A_eq, Nat.fib_add_two]
  omega

lemma f_eq (n : ℕ) : f n = ⌊(n : ℝ) * (φ + 1)⌋₊ + 1 := by
  rw [← Nat.floor_add_one (by positivity), mul_add_one]
  rfl

lemma mono {r : ℝ} (h : 1 ≤ r) : StrictMono fun n : ℕ => ⌊(n : ℝ) * r⌋₊ + 1 :=
  strictMono_nat_of_lt_succ fun n => Nat.succ_lt_succ <| Nat.le_floor <| by
    push_cast
    linarith [Nat.floor_le (mul_nonneg n.cast_nonneg (zero_le_one.trans h))]

lemma f_gt (n : ℕ) : n < f n :=
  f_eq n ▸ Nat.lt_succ_of_le (Nat.le_floor
    (le_mul_of_one_le_right (by positivity) (by linarith [one_lt_goldenRatio])))

lemma f_A (i j : ℕ) : f (A i (j + 1)) = A i (j + 2) := by
  have key (n : ℕ) : (Nat.fib (n + 2) : ℝ) - (φ + 1) * Nat.fib n = ψ ^ n := by
    rw [← fib_succ_sub_goldenRatio_mul_fib, Nat.fib_add_two]
    push_cast
    ring
  have h0 : q i * φ ≤ i := (le_div_iff₀ goldenRatio_pos).1 (Nat.floor_le (by positivity))
  have h1 : i < (q i + 1) * φ := (div_lt_iff₀ goldenRatio_pos).1 (Nat.lt_floor_add_one _)
  have e : (A i (j + 2) : ℝ) - (φ + 1) * A i (j + 1) = ψ ^ (2 * j + 2) * (i + 1 - q i * φ) := by
    simp only [A_eq]
    push_cast [q_le_self]
    linear_combination (norm := ring_nf) ((i : ℝ) - q i + 1) * key (2 * j + 2) +
      q i * key (2 * j + 3) + q i * ψ ^ (2 * j + 2) * goldenRatio_add_goldenConj
  have h2 : ψ ^ 2 * (φ + 1) = 1 := by simp [← goldenRatio_sq, ← mul_pow, -goldenConj_sq]
  have h3 : 0 < ψ ^ 2 := sq_pos_of_ne_zero goldenConj_ne_zero
  have h4 : (ψ ^ 2) ^ (j + 1) ≤ ψ ^ 2 :=
    pow_le_of_le_one h3.le (by nlinarith [one_lt_goldenRatio]) j.succ_ne_zero
  have h5 : (0 : ℝ) < i + 1 - q i * φ := by linarith
  have h6 := (mul_lt_mul' h4 (show i + 1 - q i * φ < φ + 1 by linarith) h5.le h3).trans_eq h2
  have h7 := mul_pos (pow_pos h3 (j + 1)) h5
  rw [← mul_add_one, pow_mul] at e
  rw [← e] at h6 h7
  rw [f_eq, ← Nat.floor_add_one (by positivity), Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

lemma col_iff (m : ℕ) : (0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m) ↔ ∃ i, A i 1 = m := by
  rcases m with _ | _ | k
  · simp [A_one]
  · exact iff_of_true ⟨one_pos, fun ⟨n, _, _⟩ => by have := f_gt n; omega⟩ ⟨0, by simp [A_one]⟩
  have e (r : ℝ) (n : ℕ) : ⌊(n : ℝ) * r⌋₊ + 1 = k + 2 ↔ beattySeq r n = k + 1 := by
    simp [beattySeq, ← Int.floor_toNat]
    omega
  have hc : HolderConjugate φ (φ + 1) := holderConjugate_iff.2 ⟨one_lt_goldenRatio, by
    rw [← goldenRatio_sq, ← inv_pow, inv_goldenRatio]
    linear_combination goldenConj_sq⟩
  have h := (Set.ext_iff.1 (goldenRatio_irrational.beattySeq_symmDiff_beattySeq_pos hc) (k + 1)).2
    (by omega : (0 : ℤ) < k + 1)
  constructor
  · rintro ⟨-, hn⟩
    obtain ⟨⟨i, hi, hk⟩, -⟩ | ⟨⟨i, hi, hk⟩, -⟩ := h <;> lift i to ℕ using hi.le
    · exact ⟨i, (A_one i).trans ((e _ _).2 hk)⟩
    · exact (hn ⟨i, by omega, (f_eq i).trans ((e _ _).2 hk)⟩).elim
  · rintro ⟨i, hi⟩
    have h0 : i ≠ 0 := by rintro rfl; simp [A_one] at hi
    rw [A_one, e] at hi
    refine ⟨by omega, fun ⟨n, hn, hf⟩ => ?_⟩
    rw [f_eq, e] at hf
    obtain ⟨-, h2⟩ | ⟨-, h2⟩ := h
    · exact h2 ⟨n, by omega, hf⟩
    · exact h2 ⟨i, by omega, hi⟩

lemma col_mono : StrictMono fun i => A i 1 := funext A_one ▸ mono one_lt_goldenRatio.le

lemma start_eq (i : ℕ) : start i = A i 1 := by
  have h := Set.infinite_range_of_injective col_mono.injective
  unfold start
  simp only [col_iff]
  exact congrFun (((Nat.nth_strictMono h).range_inj col_mono).1 (Nat.range_nth_of_infinite h)) i

lemma T_eq (i j : ℕ) : A i (j + 1) = T i j := by
  unfold T
  induction j with
  | zero => exact (start_eq i).symm
  | succ j ih => rw [Function.iterate_succ_apply', ← ih, f_A]

lemma a_eq (i j : ℕ) : a ((i + j) * (i + j + 1) / 2 + i) = A i (j + 1) := by
  obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self (i + j)).two_dvd
  have h1 : 2 * (i + j) + 1 ≤ Nat.sqrt (8 * (t + i) + 1) := Nat.le_sqrt.2 (by nlinarith)
  have h2 : Nat.sqrt (8 * (t + i) + 1) < 2 * (i + j) + 3 := Nat.sqrt_lt.2 (by nlinarith)
  have hd : (Nat.sqrt (8 * (t + i) + 1) - 1) / 2 = i + j := by omega
  simp [a, ht, hd]

lemma q_val (i : ℕ) : q i = (Nat.sqrt (5 * i ^ 2) - i) / 2 := by
  have e : (i : ℝ) / φ = (√(5 * i ^ 2 : ℕ) - i) / (2 : ℕ) := by
    rw [div_eq_mul_inv, inv_goldenRatio, goldenConj]
    simp [sqrt_mul]
    ring
  rw [q, e, Nat.floor_div_natCast, Nat.floor_sub_natCast, nat_floor_real_sqrt_eq_nat_sqrt]

lemma unique_pos (m : ℕ) (hm : 0 < m) : ∃! p : ℕ × ℕ, A p.1 (p.2 + 1) = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : ∃ n, 0 < n ∧ f n = m
    · obtain ⟨n, hn, rfl⟩ := h
      obtain ⟨⟨i, j⟩, h, u⟩ := ih n (f_gt n) hn
      refine ⟨(i, j + 1), (f_A i j).symm.trans (congrArg f h), ?_⟩
      rintro ⟨i', _ | j'⟩ h'
      · exact (((col_iff _).2 ⟨i', h'⟩).2 ⟨n, hn, rfl⟩).elim
      · cases u (i', j') ((show StrictMono f from funext f_eq ▸
          mono (by linarith [one_lt_goldenRatio])).injective ((f_A i' j').trans h'))
        rfl
    · obtain ⟨i, hi⟩ := (col_iff m).1 ⟨hm, h⟩
      refine ⟨(i, 0), hi, ?_⟩
      rintro ⟨i', _ | j'⟩ h'
      · exact congrArg (·, 0) (col_mono.injective (h'.trans hi.symm))
      · exact (h ⟨A i' (j' + 1), Nat.add_pos_left
          (Nat.mul_pos (Nat.succ_pos _) (Nat.fib_pos.2 (by omega))) _, (f_A i' j').trans h'⟩).elim

end OMA.P_oeis_a132827_c2

open OMA.P_oeis_a132827_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a132827_c2.main := by
  refine ⟨?_, T_eq, fun i j => (a_eq i j).trans (T_eq i j), unique_pos⟩
  delta OMA.S_oeis_a132827_c2.a
  simp only [A_eq, q_val]
  decide +kernel
