import OMAStatements.S_mo_71234_c2
import Mathlib

namespace OMA.MO71234C2

open OMA.S_mo_71234_c2

open OMA.S_mo_71234_c2

theorem ff_succ (r : ℝ) (m : ℕ) :
    fallingFact r (m + 1) = fallingFact r m * (r - (m : ℝ)) := by
  unfold fallingFact
  rw [Finset.prod_range_succ]

theorem ff_zero (r : ℝ) : fallingFact r 0 = 1 := by
  unfold fallingFact
  simp

theorem part1_aux (n : ℕ) (α x : ℝ) (m : ℕ) :
    ∀ z : ℝ, -1 < z →
      iteratedDeriv m (fun z : ℝ => (1 + x * (1 + z) ^ α) ^ n) z =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * x ^ k *
            (fallingFact (α * (k : ℝ)) m * (1 + z) ^ (α * (k : ℝ) - (m : ℝ))) := by
  induction m with
  | zero =>
    intro z hz
    have hpos : (0 : ℝ) ≤ 1 + z := by linarith
    simp only [iteratedDeriv_zero]
    rw [add_comm (1 : ℝ) (x * (1 + z) ^ α), add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ff_zero, Nat.cast_zero, sub_zero, one_pow, mul_one, one_mul, mul_pow,
      Real.rpow_mul_natCast hpos]
    ring
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun z : ℝ => (1 + x * (1 + z) ^ α) ^ n) =ᶠ[nhds z]
        fun z => ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * x ^ k *
            (fallingFact (α * (k : ℝ)) m * (1 + z) ^ (α * (k : ℝ) - (m : ℝ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy using ih y hy
    rw [hev.deriv_eq]
    have hne : (1 : ℝ) + z ≠ 0 := by linarith
    have hd : ∀ k ∈ Finset.range (n + 1), HasDerivAt
        (fun z : ℝ => (Nat.choose n k : ℝ) * x ^ k *
          (fallingFact (α * (k : ℝ)) m * (1 + z) ^ (α * (k : ℝ) - (m : ℝ))))
        ((Nat.choose n k : ℝ) * x ^ k * (fallingFact (α * (k : ℝ)) m *
          (1 * (α * (k : ℝ) - (m : ℝ)) * (1 + z) ^ (α * (k : ℝ) - (m : ℝ) - 1)))) z := by
      intro k _
      exact ((((hasDerivAt_id' z).const_add 1).rpow_const (Or.inl hne)).const_mul _).const_mul _
    refine (HasDerivAt.fun_sum hd).deriv.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : α * (k : ℝ) - ((m + 1 : ℕ) : ℝ) = α * (k : ℝ) - (m : ℝ) - 1 := by
      push_cast
      ring
    rw [ff_succ, e]
    ring

theorem part1 (n m : ℕ) (α x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * fallingFact (α * (k : ℝ)) m * x ^ k =
      iteratedDeriv m (fun z : ℝ => (1 + x * (1 + z) ^ α) ^ n) 0 := by
  rw [part1_aux n α x m 0 (by norm_num)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_zero, Real.one_rpow]
  ring

theorem stirling_sum (n : ℕ) (T : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((Nat.stirlingSecond n k : ℝ) * (k : ℝ) * T k +
        (Nat.stirlingSecond n k : ℝ) * T (k + 1)) =
      ∑ k ∈ Finset.range (n + 1 + 1), (Nat.stirlingSecond (n + 1) k : ℝ) * T k := by
  have hR : ∑ k ∈ Finset.range (n + 1 + 1), (Nat.stirlingSecond (n + 1) k : ℝ) * T k =
      ∑ k ∈ Finset.range (n + 1),
        (((k : ℝ) + 1) * (Nat.stirlingSecond n (k + 1) : ℝ) * T (k + 1) +
          (Nat.stirlingSecond n k : ℝ) * T (k + 1)) := by
    rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    ring
  have hA : ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * (k : ℝ) * T k =
      ∑ k ∈ Finset.range n,
        ((k : ℝ) + 1) * (Nat.stirlingSecond n (k + 1) : ℝ) * T (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hB : ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) + 1) * (Nat.stirlingSecond n (k + 1) : ℝ) * T (k + 1) =
      ∑ k ∈ Finset.range n,
        ((k : ℝ) + 1) * (Nat.stirlingSecond n (k + 1) : ℝ) * T (k + 1) := by
    rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [hR, Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB]

theorem part2_aux (β x : ℝ) (n : ℕ) :
    ∀ t : ℝ, 0 < 1 + x * (Real.exp t - 1) →
      iteratedDeriv n (fun t : ℝ => (1 + x * (Real.exp t - 1)) ^ β) t =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * (fallingFact β k * x ^ k *
            (Real.exp ((k : ℝ) * t) * (1 + x * (Real.exp t - 1)) ^ (β - (k : ℝ)))) := by
  induction n with
  | zero =>
    intro t ht
    simp [iteratedDeriv_zero, ff_zero, Nat.stirlingSecond_zero]
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {s : ℝ | 0 < 1 + x * (Real.exp s - 1)} :=
      isOpen_lt continuous_const (by fun_prop)
    have hev : iteratedDeriv n (fun t : ℝ => (1 + x * (Real.exp t - 1)) ^ β) =ᶠ[nhds t]
        fun t => ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * (fallingFact β k * x ^ k *
            (Real.exp ((k : ℝ) * t) * (1 + x * (Real.exp t - 1)) ^ (β - (k : ℝ)))) := by
      filter_upwards [hopen.mem_nhds ht] with y hy using ih y hy
    rw [hev.deriv_eq]
    have hb : HasDerivAt (fun s : ℝ => 1 + x * (Real.exp s - 1)) (x * Real.exp t) t :=
      (((Real.hasDerivAt_exp t).sub_const 1).const_mul x).const_add 1
    have hd : ∀ k ∈ Finset.range (n + 1), HasDerivAt
        (fun t : ℝ => (Nat.stirlingSecond n k : ℝ) * (fallingFact β k * x ^ k *
          (Real.exp ((k : ℝ) * t) * (1 + x * (Real.exp t - 1)) ^ (β - (k : ℝ)))))
        ((Nat.stirlingSecond n k : ℝ) * (fallingFact β k * x ^ k *
          (Real.exp ((k : ℝ) * t) * (k : ℝ) * (1 + x * (Real.exp t - 1)) ^ (β - (k : ℝ)) +
            Real.exp ((k : ℝ) * t) * (x * Real.exp t * (β - (k : ℝ)) *
              (1 + x * (Real.exp t - 1)) ^ (β - (k : ℝ) - 1))))) t := by
      intro k _
      have h1 : HasDerivAt (fun s : ℝ => Real.exp ((k : ℝ) * s))
          (Real.exp ((k : ℝ) * t) * (k : ℝ)) t := by
        have h0 := ((hasDerivAt_id' t).const_mul (k : ℝ)).exp
        rwa [mul_one] at h0
      have h2 := hb.rpow_const (p := β - (k : ℝ)) (Or.inl ht.ne')
      exact ((h1.mul h2).const_mul _).const_mul _
    refine (HasDerivAt.fun_sum hd).deriv.trans ?_
    refine Eq.trans ?_ (stirling_sum n (fun k => fallingFact β k * x ^ k *
      (Real.exp ((k : ℝ) * t) * (1 + x * (Real.exp t - 1)) ^ (β - (k : ℝ)))))
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t := by
      push_cast
      ring
    have e2 : β - ((k + 1 : ℕ) : ℝ) = β - (k : ℝ) - 1 := by
      push_cast
      ring
    rw [ff_succ, pow_succ, e1, e2, Real.exp_add]
    ring

theorem part2 (n : ℕ) (l : ℤ) (α x : ℝ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        fallingFact (α * (l : ℝ)) k * (Nat.stirlingSecond n k : ℝ) * x ^ k =
      iteratedDeriv n (fun t : ℝ => (1 + x * (Real.exp t - 1)) ^ (α * (l : ℝ))) 0 := by
  rw [part2_aux (α * (l : ℝ)) x n 0 (by simp)]
  have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_zero, Real.exp_zero, sub_self, add_zero, Real.one_rpow, mul_one]
    ring
  · intro k hk hk'
    have hk0 : k = 0 := by
      simp only [Finset.mem_Icc] at hk'
      simp only [Finset.mem_range] at hk
      omega
    subst hk0
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.stirlingSecond_succ_zero]
    simp

theorem main' : 
    (∀ (n m : ℕ) (α x : ℝ), 0 < α → α < 1 →
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * fallingFact (α * (k : ℝ)) m * x ^ k =
        iteratedDeriv m (fun z : ℝ => (1 + x * (1 + z) ^ α) ^ n) 0) ∧
    (∀ (n : ℕ) (l : ℤ) (α x : ℝ), 1 ≤ n → 0 < α → α < 1 →
      ∑ k ∈ Finset.Icc 1 n, fallingFact (α * (l : ℝ)) k * (Nat.stirlingSecond n k : ℝ) * x ^ k =
        iteratedDeriv n (fun t : ℝ => (1 + x * (Real.exp t - 1)) ^ (α * (l : ℝ))) 0)
    := by
  exact ⟨fun n m α x _ _ => part1 n m α x, fun n l α x hn _ _ => part2 n l α x hn⟩

end OMA.MO71234C2

theorem OMA.solution : type_of% @OMA.S_mo_71234_c2.main := by
  exact OMA.MO71234C2.main'
