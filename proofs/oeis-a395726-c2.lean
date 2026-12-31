import OMAStatements.S_oeis_a395726_c2
import Mathlib

/-!
Proof of oeis-a395726-c2. Outline.

Columns are `tri (G+1) + s` with `s ≤ G+1`, where `tri F = F (F-1) / 2`; for `s ≤ G` the next
column has `f = G+1` and `t = s+1` (`block`). `master`:
`A n (tri (G+1) + s) = s S2(n+G, G+1) + S2(n+G, G)`, by induction on `n` and then `G`.
Conjecture 3 follows since consecutive columns differ by `S2(n+G, G+1)`.

Conjecture 2: by `master` the column series is the series of `S2(n+G+1, G+1)` times
`1 - (G+1-s) X` (`col`), and the former is the reciprocal of the product of `1 - c X` over
`c ≤ G+1` (`gf`).

Conjecture 1: the `G`-th forward difference of `x ^ p` at `1` is `G! S2(p+1, G+1)` (`fwd`), and
the printed sum is a combination of two such differences.
-/

namespace OMA.P_oeis_a395726_c2
open OMA.S_oeis_a395726_c2 Finset Nat PowerSeries

/-- `tri F = F (F-1) / 2`, the number of columns before the block with `f = F`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | F + 1 => tri F + F

theorem two_tri (G : ℕ) : 2 * tri (G + 1) = (G + 1) * G := by
  induction G with
  | zero => rfl
  | succ G ih => rw [tri, mul_add, ih]; ring

theorem block (G s : ℕ) (h : s ≤ G) :
    f (tri (G + 1) + s + 1) = G + 1 ∧ t (tri (G + 1) + s + 1) = s + 1 := by
  have hT := two_tri G
  have hf : f (tri (G + 1) + s + 1) = G + 1 := by
    have lo : 2 * G + 1 ≤ Nat.sqrt (8 * (tri (G + 1) + s + 1) - 7) :=
      Nat.le_sqrt'.mpr (by ring_nf at hT ⊢; omega)
    have hi : Nat.sqrt (8 * (tri (G + 1) + s + 1) - 7) < 2 * G + 3 :=
      Nat.sqrt_lt'.mpr (by ring_nf at hT ⊢; omega)
    unfold f
    omega
  refine ⟨hf, ?_⟩
  simp only [t, hf, Nat.add_sub_cancel, ← hT]
  omega

theorem exists_block (k : ℕ) : ∃ G s, s ≤ G ∧ k = tri (G + 1) + s := by
  induction k with
  | zero => exact ⟨0, 0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨G, s, h, rfl⟩ := ih
    rcases h.lt_or_eq with h' | h'
    · exact ⟨G, s + 1, h', rfl⟩
    · exact ⟨G + 1, 0, Nat.zero_le _, by subst h'; rfl⟩

/-- The columns in terms of Stirling numbers of the second kind. -/
theorem master (n G s : ℕ) (h : s ≤ G + 1) :
    A n (tri (G + 1) + s) = s * stirlingSecond (n + G) (G + 1) + stirlingSecond (n + G) G := by
  induction n generalizing G s with
  | zero => simp [A, stirlingSecond_self, stirlingSecond_eq_zero_of_lt]
  | succ n ih =>
    induction G generalizing s with
    | zero =>
      have := ih 0 s h
      interval_cases s <;> cases n <;> simp_all [tri, A, f, stirlingSecond_one_right]
    | succ G ihG =>
      cases s with
      | zero => rw [Nat.zero_mul, Nat.zero_add]; exact ihG _ le_rfl
      | succ s =>
        have hs : s ≤ G + 1 := by omega
        rw [← add_assoc, A, (block _ _ hs).1,
          show tri (G + 1 + 1) + s + 1 - (G + 1 + 1) = tri (G + 1) + s by rw [tri]; omega,
          add_assoc (tri (G + 1 + 1)), ih _ _ h, ihG s hs]
        simp only [Nat.add_right_comm n 1, ← Nat.add_assoc, stirlingSecond_succ_succ]
        ring

theorem conj3 (n k : ℕ) (hn : 0 < n) :
    A n k = ∑ j ∈ Icc 1 k, stirlingSecond (n + f j - 1) (f j) := by
  induction k with
  | zero => cases n <;> simp_all [A]
  | succ k ih =>
    obtain ⟨G, s, h, rfl⟩ := exists_block k
    rw [sum_Icc_succ_top (by omega), ← ih, (block G s h).1, add_assoc,
      master n G (s + 1) (by omega), master n G s (by omega),
      show n + (G + 1) - 1 = n + G by omega]
    ring

/-- The series of a column. -/
theorem col (G s : ℕ) (h : s ≤ G + 1) :
    mk (fun n => (A n (tri (G + 1) + s) : ℚ)) =
      mk (fun n => (stirlingSecond (n + (G + 1)) (G + 1) : ℚ)) *
        (1 - C ((G + 1 - s : ℕ) : ℚ) * X) := by
  ext (_ | n)
  · simp [A, stirlingSecond_self]
  · rw [mul_sub, mul_one, map_sub, mul_left_comm, coeff_C_mul, coeff_succ_mul_X, coeff_mk,
      coeff_mk, coeff_mk, master _ _ _ h]
    simp only [Nat.succ_add, Nat.add_succ, Nat.add_zero, stirlingSecond_succ_succ]
    push_cast [h]
    ring

theorem gf (G : ℕ) : mk (fun n => (stirlingSecond (n + G) G : ℚ)) *
    ∏ c ∈ range (G + 1), (1 - C (c : ℚ) * X) = 1 := by
  induction G with
  | zero => ext (_ | n) <;> simp
  | succ G ih =>
    have h := col G 0 (Nat.zero_le _)
    simp only [master _ _ _ (Nat.zero_le _), zero_mul, zero_add, Nat.sub_zero] at h
    rw [prod_range_succ_comm, ← mul_assoc, ← h, ih]

theorem prodIf {M : Type*} [CommMonoid M] (F : ℕ → M) (m N : ℕ) (h : m ≤ N) :
    F m * ∏ j ∈ range N, F (j + if m ≤ j then 1 else 0) = ∏ c ∈ range (N + 1), F c := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [prod_range_succ_comm]
    exact congrArg _ (prod_congr rfl fun j hj => by
      rw [if_neg (not_le.mpr (mem_range.mp hj)), add_zero])
  | succ N hN ih => rw [prod_range_succ, ← mul_assoc, ih, if_pos hN, ← prod_range_succ]

theorem conj2 (k : ℕ) :
    mk (fun n => (A n k : ℚ)) * ∏ j ∈ range (f (k + 1)),
      (1 - C ((j : ℚ) + if t (k + 1) > f (k + 1) - j then 1 else 0) * X) = 1 := by
  obtain ⟨G, s, h, rfl⟩ := exists_block k
  rw [(block G s h).1, (block G s h).2, col G s (by omega), mul_assoc]
  refine Eq.trans ?_ (gf (G + 1))
  rw [← prodIf (fun c => 1 - C (c : ℚ) * X) (G + 1 - s) (G + 1) (by omega)]
  congr 2
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  push_cast [show s + 1 > G + 1 - j ↔ G + 1 - s ≤ j by omega]
  rfl

theorem fd_succ (m G : ℕ) : (fwdDiff 1)^[G + 1] (fun x : ℚ => x ^ (m + 1)) 0
    = (G + 1) * (fwdDiff 1)^[G] (fun x : ℚ => x ^ m) 1 := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, sum_range_succ', mul_sum,
    add_eq_left.mpr (by simp)]
  refine sum_congr rfl fun i _ => ?_
  have hc : ((G : ℚ) + 1) * G.choose i = (G + 1).choose (i + 1) * ((i : ℚ) + 1) :=
    mod_cast Nat.add_one_mul_choose_eq G i
  simp [pow_succ]
  linear_combination (-(-1 : ℚ) ^ (G - i) * ((i : ℚ) + 1) ^ m) * hc

theorem fwd (p G : ℕ) :
    (fwdDiff 1)^[G] (fun x : ℚ => x ^ p) 1 = G ! * stirlingSecond (p + 1) (G + 1) := by
  induction p generalizing G with
  | zero =>
    cases G with
    | zero => simp [stirlingSecond_self]
    | succ G =>
      rw [fwdDiff_iter_pow_eq_zero_of_lt (Nat.succ_pos G)]
      simp [stirlingSecond_eq_zero_of_lt]
  | succ m ih =>
    cases G with
    | zero => simp [stirlingSecond_one_right]
    | succ G =>
      have h := fd_succ m (G + 1)
      rw [Function.iterate_succ_apply', fwdDiff, zero_add, fd_succ, ih, ih] at h
      rw [stirlingSecond_succ_succ (m + 1)]
      rw [Nat.factorial_succ G] at h ⊢
      push_cast at h ⊢
      linear_combination h

theorem conj1 (n k : ℕ) (hk : 0 < k) :
    (A n k : ℚ) = (∑ j ∈ Icc 1 (f k),
      ((f k - 1).choose (j - 1) : ℚ) * ((f k : ℚ) - (t k : ℚ) - (j : ℚ)) *
        (j : ℚ) ^ (n + f k - 2) * (-1) ^ (f k + j + 1)) / ((f k - 1)! : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨G, s, h, rfl⟩ := exists_block k
  rw [(block G s h).1, (block G s h).2, add_assoc, master n G (s + 1) (by omega),
    Nat.add_sub_cancel, eq_div_iff (by positivity), ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rcases hp : n + G with _ | p
  · obtain ⟨rfl, rfl, rfl⟩ : n = 0 ∧ G = 0 ∧ s = 0 := by omega
    norm_num
  · have E (q : ℕ) : ∑ i ∈ range (G + 1), (-1 : ℚ) ^ (G - i) * G.choose i * (1 + i) ^ q
        = G ! * stirlingSecond (q + 1) (G + 1) := by
      rw [← fwd, fwdDiff_iter_eq_sum_shift]
      simp
    rw [sum_congr rfl (g := fun i : ℕ => (-1 : ℚ) ^ (G - i) * G.choose i * (1 + i) ^ (p + 1)
        - ((G : ℚ) - s) * ((-1) ^ (G - i) * G.choose i * (1 + i) ^ p)),
      sum_sub_distrib, ← mul_sum, E, E, stirlingSecond_succ_succ (p + 1)]
    · push_cast
      ring
    · intro i hi
      have := mem_range.mp hi
      rw [neg_one_pow_congr (m := G + 1 + (1 + i) + 1) (n := G - i + 1)
          (by rw [Nat.even_iff, Nat.even_iff]; omega),
        show n + (G + 1) - 2 = p by omega, Nat.add_sub_cancel_left]
      push_cast
      ring

theorem result : type_of% @main := ⟨conj1, conj2, conj3⟩

end OMA.P_oeis_a395726_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a395726_c2.main := OMA.P_oeis_a395726_c2.result
