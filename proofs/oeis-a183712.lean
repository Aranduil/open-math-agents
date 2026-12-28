import OMAStatements.S_oeis_a183712
import Mathlib

open OMA.S_oeis_a183712 Finset Filter Matrix

abbrev R := Fin 3 → Fin 5

abbrev P (p q r s : Fin 5) := 0 < q - p ∧ q - p < s - p ∧ s - p < r - p ∨ 0 < r - p ∧ r - p < s - p ∧ s - p < q - p

theorem m : ∀ p q r s, Admissible p q r s ↔ P p q r s := by decide +kernel

abbrev T (r s : R) := P (r 0) (r 1) (s 0) (s 1) ∧ P (r 1) (r 2) (s 1) (s 2)

abbrev Q {n} (r : R) (x : Fin n → R) := ∀ i, BlockOK ((vecCons r x : Fin (n + 1) → R) i.castSucc) (x i)

theorem q {n} (r s) (y : Fin n → R) : Q r (vecCons s y : Fin (n + 1) → R) ↔ T r s ∧ Q s y := by
  simp only [Q, BlockOK, Fin.forall_fin_two, m]
  exact Fin.forall_fin_succ

def u : ℕ → R → ℕ
  | 0, _ => 1
  | n + 1, r => ∑ s with T r s, u n s

theorem K : ∀ n r, #{x : Fin n → R | Q r x} = u n r
  | 0, r => by simp [u]
  | n + 1, r => by
    rw [card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type, u, sum_filter]
    congr with s
    rw [← K, card_filter]
    change (∑ y, if Q r (vecCons s y : Fin (n + 1) → R) then 1 else 0) = _
    simp only [q, ite_and]
    split_ifs <;> simp

theorem Y : (∀ r, u 4 r + u 1 r = 3 * u 3 r + u 2 r) ∧ ∑ r, u 0 r = 125 ∧ ∑ r, u 1 r = 100 ∧ ∑ r, u 2 r = 340 ∧ ∑ r, u 3 r = 1080 := by decide +kernel

theorem H : ∀ n r, u (n + 4) r + u (n + 1) r = 3 * u (n + 3) r + u (n + 2) r
  | 0 => Y.1
  | n + 1 => fun r => by
    have := sum_congr (s₁ := {s | T r s}) rfl fun s _ => H n s
    simp only [sum_add_distrib, ← mul_sum] at this
    exact this

theorem A n : N n = ∑ r, u n r := by
  rw [N, card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
  congr with r
  rw [← K, card_filter]
  rfl

theorem W {k : ℝ} (h : k ^ 3 - 3 * k ^ 2 - k + 1 = 0) : ∀ n, (N (n + 3) : ℝ) + (k - 3) * N (n + 2) + (k ^ 2 - 3 * k - 1) * N (n + 1) = 20 * (5 * k ^ 2 + 2 * k - 2) * k ^ n
  | 0 => by
    norm_num [A, Y]
    ring
  | n + 1 => by
    have : N (n + 4) + N (n + 1) = 3 * N (n + 3) + N (n + 2) := by simp only [A, mul_sum, ← sum_add_distrib, H]
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this
    linear_combination this + k * W h n - N (n + 1) * h

theorem E {k c : ℝ} (h : k ^ 3 - 3 * k ^ 2 - k + 1 = 0) (l : 3.2 < k) (g : k < 3.22) (e : c = (17 * k ^ 2 - 19 * k + 6) / 74) : ∀ n, |(N n : ℝ) / 20 - c * k ^ n| ≤ 5
  | 0 | 1 | 2 => by
    norm_num [A, Y, abs_le, e]
    constructor <;> nlinarith
  | n + 3 => by
    have p := E h l g e (n + 2)
    have q := E h l g e (n + 1)
    have : (N (n + 3) : ℝ) / 20 - c * k ^ (n + 3) = (3 - k) * (N (n + 2) / 20 - c * k ^ (n + 2)) - (k ^ 2 - 3 * k - 1) * (N (n + 1) / 20 - c * k ^ (n + 1)) := by
      rw [e]
      linear_combination W h n / 20 - k ^ n * (51 * k ^ 2 - 6 * k + 148) / 74 * h
    rw [this]
    generalize N (n + 2) / 20 - c * k ^ (n + 2) = P, N (n + 1) / 20 - c * k ^ (n + 1) = Q at *
    have a : 0 < 1 + 3 * k - k ^ 2 := by nlinarith
    have b : 1 + 3 * k - k ^ 2 < 0.4 := by nlinarith
    rw [abs_le] at *
    constructor <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a183712.main := by
  obtain ⟨k, ⟨l, g⟩, h⟩ := intermediate_value_Ioo (f := fun k => (k ^ 3 - 3 * k ^ 2 - k + 1 : ℝ)) (a := 3.2) (b := 3.22) (by norm_num) (by fun_prop) (show 0 ∈ _ by norm_num)
  obtain ⟨c, e⟩ : ∃ c, c = (17 * k ^ 2 - 19 * k + 6) / 74 := ⟨_, rfl⟩
  have w : 1.6 < c := by nlinarith
  have q : 148 * c ^ 3 - 296 * c ^ 2 + 90 * c - 1 = 0 := by
    rw [e]
    linear_combination (4913 * k ^ 3 - 1734 * k ^ 2 - 19448 * k + 12130) / 2738 * h
  refine ⟨k, c, ⟨h, fun x y => ?_⟩, ⟨q, fun x y => ?_⟩, ?_⟩
  · by_contra! z
    have := mul_pos (sub_pos.2 z) (by nlinarith : 0 < x ^ 2 + x * k + k ^ 2 - 3 * x - 3 * k - 1)
    simp at *
    linarith
  · by_contra! z
    have := mul_pos (sub_pos.2 z) (by nlinarith : 0 < 148 * (x ^ 2 + x * c + c ^ 2) - 296 * (x + c) + 90)
    simp at *
    linarith
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < k)).const_div_atTop 5))
    have p : 0 < k ^ n := by positivity
    have := E h l g e n
    rw [Real.norm_eq_abs, a, le_div_iff₀ p, ← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, div_mul_cancel₀ _ p.ne']
    simpa
