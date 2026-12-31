import OMAStatements.S_mo_212611_c2

/-!
Proof of mo-212611-c2.

`blk` and the block step inside `key` are copied from @AmitPinchasi's open pull request 103989,
a version of the merged proof of the parent (upstream proofs/mo-212611.lean: @ivillar, pull
request 57726, shortened by @hubertgabrys in pull request 81203), which proves the parent
statement of @caa1982 (pull request 56890). New here: the potential `pot`, which bounds the
number of calls by 2 * Nat.sqrt N + 1 (`pot_le`, `pot_step`), and the identities of parts 2 and 3.
-/

open OMA.S_mo_212611_c2 Finset

namespace OMA.P_mo_212611_c2

theorem blk (N a q c : ℕ) (hc : a ≤ c) :
    2 * ∑ k ∈ Ico a c, ((N : ℤ) - q * (k + 1)) = 2 * N * (c - a) - q * (c * (c + 1) - a * (a + 1)) := by
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hc ih => rw [sum_Ico_succ_top hc, mul_add, ih]; push_cast; ring

/-- Potential: the number of calls still needed from cutoff `b`. -/
def pot (N b : ℕ) : ℕ := if b ≤ Nat.sqrt N then b else 2 * Nat.sqrt N + 1 - N / b

theorem pot_le (N b : ℕ) : pot N b ≤ 2 * Nat.sqrt N + 1 := by
  unfold pot; split_ifs
  · omega
  · exact Nat.sub_le _ _

theorem pot_step (N b : ℕ) (hb : 0 < b) :
    pot N (N / (N / b + 1)) + 1 ≤ pot N b := by
  set s := Nat.sqrt N
  set q := N / b
  set a := N / (q + 1)
  have hab : a < b := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos q)]
    exact Nat.lt_mul_div_succ N hb
  have hN : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  unfold pot
  by_cases hbs : b ≤ s
  · rw [if_pos (by omega), if_pos hbs]; omega
  · rw [if_neg hbs]
    have hq : q ≤ s := by
      have : q < s + 1 := by
        rw [Nat.div_lt_iff_lt_mul hb]
        calc N < (s + 1) * (s + 1) := hN
          _ ≤ (s + 1) * b := Nat.mul_le_mul_left _ (by omega)
      omega
    by_cases has : a ≤ s
    · rw [if_pos has]; omega
    · rw [if_neg has]
      have h1 : q + 1 ≤ N / a := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        exact Nat.div_mul_le_self N (q + 1) |>.trans' (by rw [mul_comm])
      have h2 : N / a ≤ s := by
        have : N / a < s + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          calc N < (s + 1) * (s + 1) := hN
            _ ≤ (s + 1) * a := Nat.mul_le_mul_left _ (by omega)
        omega
      omega

theorem key (N f : ℕ) : ∀ b, pot N b ≤ f →
    twiceRemainders N f b = 2 * ∑ k ∈ range b, ((N % (k + 1) : ℕ) : ℤ) := by
  induction f with
  | zero =>
    intro b hb
    have : b = 0 := by
      unfold pot at hb; split_ifs at hb with h
      · omega
      · have : N / b ≤ Nat.sqrt N := by
          have : N / b < Nat.sqrt N + 1 := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]
            calc N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
              _ ≤ (Nat.sqrt N + 1) * b := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
    subst this; rfl
  | succ f ih =>
    intro b hb; rcases Nat.eq_zero_or_pos b with rfl | hbp
    · simp [twiceRemainders]
    · have hstep := pot_step N b hbp
      obtain ⟨q, hq⟩ : ∃ q, q = N / b := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, a = N / (q + 1) := ⟨_, rfl⟩
      rw [← hq, ← ha] at hstep
      have hab : a < b := by
        rw [ha, Nat.div_lt_iff_lt_mul (Nat.succ_pos q)]
        have h1 := Nat.lt_mul_div_succ N hbp; rw [← hq] at h1; linarith
      have hc : ∑ k ∈ Ico a b, ((N % (k + 1) : ℕ) : ℤ) = ∑ k ∈ Ico a b, ((N : ℤ) - q * (k + 1)) :=
        sum_congr rfl fun k hk => by
          rw [mem_Ico] at hk
          have hd : N / (k + 1) = q := Nat.div_eq_of_lt_le
            ((Nat.mul_le_mul_left q (by omega)).trans (hq ▸ Nat.div_mul_le_self N b))
            ((ha ▸ Nat.lt_mul_div_succ N (Nat.succ_pos q)).trans_le (Nat.mul_le_mul_left (q + 1) (by omega)))
          have hm := Nat.mod_add_div N (k + 1); rw [hd] at hm
          linarith [show ((N % (k + 1) : ℕ) : ℤ) + (k + 1) * q = N by exact_mod_cast hm]
      have hT : twiceRemainders N (f + 1) b =
          twiceRemainders N f a + 2 * N * ((b : ℤ) - a) - q * ((b : ℤ) * (b + 1) - (a : ℤ) * (a + 1)) := by
        simp only [twiceRemainders, hbp.ne', ↓reduceIte]; rw [← hq, ← ha]
      rw [hT, ih a (by omega), ← sum_range_add_sum_Ico _ hab.le, hc]
      linear_combination -blk N a q b hab.le

theorem F_range (N i : ℕ) : (F N i : ℤ) = ∑ k ∈ range i, ((N % (k + 1) : ℕ) : ℤ) := by
  unfold F
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_Icc_succ_top (by omega), sum_range_succ]; push_cast at ih ⊢; rw [ih]

theorem part2 (N i : ℕ) : (F N i : ℤ) = N * i - ∑ k ∈ Icc 1 i, (k * (N / k) : ℤ) := by
  unfold F
  have : ∀ k ∈ Icc 1 i, ((N % k : ℕ) : ℤ) = N - k * (N / k : ℕ) := by
    intro k _
    have := Nat.mod_add_div N k
    push_cast; linarith [show ((N % k : ℕ) : ℤ) + k * (N / k : ℕ) = N by exact_mod_cast this]
  push_cast
  rw [sum_congr rfl (by simpa using this), sum_sub_distrib]
  simp [mul_comm]

theorem sigma_sum (N : ℕ) :
    ∑ k ∈ Icc 1 N, (ArithmeticFunction.sigma 1 k : ℤ) = ∑ d ∈ Icc 1 N, (d * (N / d) : ℤ) := by
  have h1 : ∀ k ∈ Icc 1 N, (ArithmeticFunction.sigma 1 k : ℤ) =
      ∑ d ∈ Icc 1 N, if d ∣ k then (d : ℤ) else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    rw [ArithmeticFunction.sigma_one_apply, ← sum_filter]
    push_cast
    congr 1; ext d; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, -⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hk.2⟩, hd⟩
    · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (Icc 1 N).filter (fun k => d ∣ k) = (Ioc 0 N).filter (fun k => d ∣ k) := by
    congr 1
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]; push_cast; ring

end OMA.P_mo_212611_c2

open OMA.P_mo_212611_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_212611_c2.main := by
  refine ⟨fun N i => ?_, part2, fun N => ?_⟩
  · rw [F_range]; exact key N _ i (pot_le N i)
  · rw [part2, sigma_sum]; ring
