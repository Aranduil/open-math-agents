import OMAStatements.S_oeis_a201815
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/62d7e2ef2e840ce5eea183ac155ffbe095a4499a/proofs/oeis-a201815.lean

open OMA.S_oeis_a201815 PowerSeries Finset

def T : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a = 0 ∧ b = 0 then 1 else 0
  | k + 1, a, b => T k a b + (if b = 0 then 0 else T k a (b - 1)) + if a = 0 then 0 else T k (a - 1) b

def N (n : ℕ) : ℕ → ℤ → ℕ
  | 0, s => if s = 0 then 1 else 0
  | r + 1, s => ∑ i ∈ range n, N n r (s - (i + 1))

theorem L (g : ℤ → ℕ) (a : ℕ) : ∀ b : ℕ, ∑ s ∈ Icc (-a : ℤ) b, g s = g 0 + ∑ i ∈ range a, g (-(i + 1)) + ∑ i ∈ range b, g (i + 1)
  | 0 => by
    induction a with
    | zero => simp
    | succ a h =>
      rw [show Icc (-(a + 1 : ℕ) : ℤ) (0 : ℕ) = insert (-(a + 1 : ℕ) : ℤ) (Icc (-a : ℤ) (0 : ℕ)) by grind, sum_insert (by simp), h, sum_range_succ]
      grind
  | b + 1 => by
    rw [show Icc (-a : ℤ) (b + 1 : ℕ) = insert ((b + 1 : ℕ) : ℤ) (Icc (-a : ℤ) b) by grind, sum_insert (by simp), L, sum_range_succ]
    grind

theorem K {n : ℕ} : ∀ k a b (s : ℤ), (∑ x ∈ Fintype.piFinset fun _ : Fin k => Icc (-n : ℤ) n, if (∑ i, if 0 < x i then 1 else 0) = a ∧ (∑ i, if x i < 0 then 1 else 0) = b ∧ ∑ i, x i = s then 1 else 0) = T k a b * N n (a + b) (s + b * (n + 1))
  | 0, a, b, s => by
    simp only [T, sum_of_isEmpty, Fintype.piFinset_of_isEmpty, univ_unique, sum_singleton]
    split_ifs <;> simp_all [N] <;> grind
  | k + 1, a, b, s => by
    have e := filter_piFinset_eq_map_consEquiv (fun _ : Fin (k + 1) => Icc (-n : ℤ) n) fun _ => True
    simp only [filter_true] at e
    rw [e, sum_map, sum_product, L, T, add_mul, add_mul]
    simp only [Equiv.coe_toEmbedding, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    congr 1
    congr 1
    · rw [← K]
      simp
      rfl
    · obtain _ | b := b
      · rw [if_pos rfl, zero_mul]
        exact sum_eq_zero fun i _ => sum_eq_zero fun y _ => by grind
      · simp only [b.succ_ne_zero, if_false, ← add_assoc, N]
        rw [← sum_range_reflect, mul_sum]
        refine sum_congr rfl fun i h => ?_
        convert K k a b (s - i + n) using 1
        · congr! 2
          grind
        · congr 2
          push_cast
          ring
    · obtain _ | a := a
      · rw [if_pos rfl, zero_mul]
        exact sum_eq_zero fun i _ => sum_eq_zero fun y _ => by grind
      · simp only [a.succ_ne_zero, if_false, add_right_comm a, N]
        rw [mul_sum]
        refine sum_congr rfl fun i h => ?_
        convert K k a b (s - (i + 1)) using 1
        · congr! 2
          grind
        · congr 2
          ring

def E : ℕ → ℤ → ℚ
  | 0, s => if s = 0 then 1 else 0
  | r + 1, s => if 0 < s then (s.toNat - 1).choose r else 0

theorem t (r s) (n : ℕ) : ∑ i ∈ range n, E r (s - (i + 1)) = E (r + 1) s - E (r + 1) (s - n) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ, h]
    obtain _ | r := r
    · simp only [E, Nat.choose_zero_right]
      grind
    · rcases h : (s - n).toNat with _ | _ | k <;> simp [E, show (s - (n + 1)).toNat = (s - n).toNat - 1 by grind, h, Nat.choose_succ_succ'] <;> grind

theorem M {n : ℕ} : ∀ r s, (N n r s : ℚ) = ∑ i ∈ range (r + 1), (r.choose i : ℚ) * ((-1) ^ i * E r (s - i * n))
  | 0, s => by simp [N, E]
  | r + 1, s => by
    rw [sum_choose_succ_mul fun i _ => ((-1) ^ i * E (r + 1) (s - i * n) : ℚ), N]
    push_cast
    simp only [M r]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := t r (s - i * n) n
    rw [← mul_sum, ← mul_sum, show s - (i + 1) * n = s - i * n - n by ring]
    simp only [sub_right_comm, this]
    ring

theorem y {r : ℕ} {u : ℤ} (h : 0 < u) : E (r + 1) u = (∏ i ∈ range r, (u - 1 - i : ℚ)) / r.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, u = m + 1 := ⟨(u - 1).toNat, by grind⟩
  simp [E, Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]

theorem z {r : ℕ} {u : ℤ} (h : u ≤ r) : E (r + 1) u = 0 := by
  simp [E]
  exact fun _ => Nat.choose_eq_zero_of_lt (by grind)

theorem W {n : ℕ} : (N n 0 0 : ℚ) = 1 ∧ (N n 2 (n + 1) : ℚ) = n ∧ (N n 4 (2 * (n + 1)) : ℚ) = (2 * n ^ 3 + n) / 3 ∧ (N n 6 (3 * (n + 1)) : ℚ) = (11 * n ^ 5 + 5 * n ^ 3 + 4 * n) / 20 := by
  refine ⟨by simp [N], ?_⟩
  simp only [M, sum_range_succ]
  simp (disch := grind) [z, y, prod_range_succ, Nat.factorial, Nat.choose]
  constructor <;> ring

theorem A n : (a n : ℚ) = 1 + 42 * n + 210 * ((2 * n ^ 3 + n) / 3) + 140 * ((11 * n ^ 5 + 5 * n ^ 3 + 4 * n) / 20) := by
  trans ((∑ j ∈ range 8, T 7 j j * N n (j + j) (0 + j * (n + 1)) : ℕ) : ℚ)
  · rw [a, arrays, card_eq_sum_card_fiberwise (f := fun x => #{i | x i < 0}) (t := range 8) fun x _ => by simpa using Nat.lt_succ_of_le (card_le_univ {i | x i < 0})]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [← K, filter_filter, card_filter]
    congr! 2
    grind
  · have := (by decide +kernel : T 7 0 0 = 1 ∧ T 7 1 1 = 42 ∧ T 7 2 2 = 210 ∧ T 7 3 3 = 140 ∧ T 7 4 4 = 0 ∧ T 7 5 5 = 0 ∧ T 7 6 6 = 0 ∧ T 7 7 7 = 0)
    simp [sum_range_succ, W, this]

theorem OMA.solution : type_of% @OMA.S_oeis_a201815.main := by
  have b n : a (n + 7) + 15 * a (n + 5) + 15 * a (n + 3) + a (n + 1) = 6 * a (n + 6) + 20 * a (n + 4) + 6 * a (n + 2) := by
    qify
    simp only [A]
    push_cast
    ring
  have v : a 1 = 393 ∧ a 2 = 4145 ∧ a 3 = 23857 ∧ a 4 = 90609 ∧ a 5 = 263201 ∧ a 6 = 637393 := by
    qify
    simp only [A]
    norm_num
  generalize @a = a at *
  constructor
  · ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [v, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C] <;> grind
  · intro n h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    grind
