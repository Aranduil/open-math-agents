import OMAReductions.R_mo_13128_R1_H2_R1

/-!
For levels 0, d, ..., nd the reciprocal products of distances are
the binomial coefficients divided by d^n n!. Thus their generating
polynomial is (1 + z^d)^n divided by the same constant.

Equal masses modulo M force this polynomial to vanish at every
nontrivial Mth root of unity. If M exceeds two, both a primitive root
and its square would have dth power equal to -1, which is impossible.
For odd d and positive n, evaluation at -1 proves the two masses equal.
-/

open Finset OMA.S_mo_13128

private lemma index_distances {n : ℕ} (i : Fin n) :
    (∏ j ∈ univ.erase i, |(i.val : ℚ) - j.val|) =
      (i.val.factorial : ℚ) * ((n - 1 - i.val).factorial : ℚ) := by
  rw [← prod_filter_mul_prod_filter_not (univ.erase i) (fun j => j.val < i.val),
      Nat.factorial_eq_prod_range_add_one, Nat.factorial_eq_prod_range_add_one,
      Nat.cast_prod, Nat.cast_prod]
  congr 1
  · apply prod_bij (fun j _ => i.val - j.val - 1)
    · intro j hj
      have := (mem_filter.mp hj).2
      exact mem_range.mpr (by omega)
    · intro a ha b hb h
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      apply Fin.ext
      omega
    · intro k hk
      have := mem_range.mp hk
      refine ⟨⟨i.val - k - 1, by omega⟩, ?_, by dsimp; omega⟩
      exact mem_filter.mpr ⟨mem_erase.mpr
        ⟨by intro he; have := congrArg Fin.val he; dsimp at this; omega, mem_univ _⟩, by dsimp; omega⟩
    · intro j hj
      have h := (mem_filter.mp hj).2
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)),
          ← Nat.cast_sub h.le, Nat.sub_add_cancel (by omega)]
  · apply prod_bij (fun j _ => j.val - i.val - 1)
    · intro j hj
      obtain ⟨h, h'⟩ := mem_filter.mp hj
      have := (mem_erase.mp h).1
      exact mem_range.mpr (by omega)
    · intro a ha b hb h
      obtain ⟨ha, la⟩ := mem_filter.mp ha
      obtain ⟨hb, lb⟩ := mem_filter.mp hb
      have := (mem_erase.mp ha).1
      have := (mem_erase.mp hb).1
      apply Fin.ext
      omega
    · intro k hk
      have := mem_range.mp hk
      refine ⟨⟨i.val + k + 1, by omega⟩, ?_, by dsimp; omega⟩
      exact mem_filter.mpr ⟨mem_erase.mpr
        ⟨by intro he; have := congrArg Fin.val he; dsimp at this; omega, mem_univ _⟩, by dsimp; omega⟩
    · intro j hj
      obtain ⟨h, h'⟩ := mem_filter.mp hj
      have := (mem_erase.mp h).1
      have hl : i.val < j.val := by omega
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl.le)),
          ← Nat.cast_sub hl.le, Nat.sub_add_cancel (by omega)]

private lemma progression_weight (v : List ℕ) (d : ℕ) (hd : 0 < d)
    (hv : ∀ i : Fin v.length, v.get i = d * i.val) (i : Fin v.length) :
    weight v i = ((v.length - 1).choose i.val : ℚ) /
      ((d : ℚ) ^ (v.length - 1) * ((v.length - 1).factorial : ℚ)) := by
  have hh : i.val ≤ v.length - 1 := by omega
  simp only [weight, hv, Nat.cast_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg d : (0 : ℚ) ≤ d), prod_mul_distrib, prod_const,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, index_distances]
  rw [Nat.cast_choose ℚ hh]
  have hf : ((v.length - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  field_simp

private lemma fourier_mass (v : List ℕ) (M : ℕ) (hM : 0 < M) (z : ℂ) (hz : z ^ M = 1) :
    (∑ i : Fin v.length, (weight v i : ℂ) * z ^ (v.get i)) =
    ∑ r : Fin M, (mass v M r.val : ℂ) * z ^ r.val := by
  symm
  simp only [mass, Rat.cast_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let a : Fin M := ⟨v.get i % M, Nat.mod_lt _ hM⟩
  rw [sum_eq_single a]
  · have e : z ^ (v.get i) = z ^ a.val := by
      calc
        _ = z ^ (v.get i % M + M * (v.get i / M)) := by rw [Nat.mod_add_div]
        _ = z ^ a.val := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
    rw [if_pos (show v.get i % M = a.val from rfl), e]
  · intro b _ hb
    have ne : v.get i % M ≠ b.val := fun eq => hb (Fin.ext eq.symm)
    rw [if_neg ne, Rat.cast_zero, zero_mul]
  · simp

private lemma upper_two (v : List ℕ) (d : ℕ)
    (F : ∀ z : ℂ, (∑ i : Fin v.length, (weight v i : ℂ) * z ^ (v.get i)) = 0 → z ^ d = -1)
    (M : ℕ) (h : Balanced v M) : M ≤ 2 := by
  by_contra! hm
  have vanish (z : ℂ) (hz : z ^ M = 1) (hne : z ≠ 1) : z ^ d = -1 := by
    apply F
    rw [fourier_mass v M h.1 z hz]
    have e (r : Fin M) : mass v M r.val = mass v M 0 := h.2 r ⟨0, h.1⟩
    simp only [e, ← mul_sum]
    have hs : ∑ r : Fin M, z ^ r.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => z ^ n)]
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
      rw [geom_sum_mul, hz, sub_self]
    rw [hs, mul_zero]
  let z := Complex.exp (2 * Real.pi * Complex.I / M)
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M h.1.ne'
  have h1 := vanish z hz.pow_eq_one (hz.ne_one (by omega))
  have h2 := vanish (z ^ 2) (by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow])
    (hz.pow_ne_one_of_pos_of_lt (by decide) hm)
  rw [← pow_mul, Nat.mul_comm, pow_mul, h1] at h2
  norm_num at h2

theorem OMA.solution : OMA.R_mo_13128_R1_H2_R1.H3 := by
  intro v d hd hn hv
  have gen (z : ℂ) :
      (∑ i : Fin v.length, (weight v i : ℂ) * z ^ (v.get i)) =
      (z ^ d + 1) ^ (v.length - 1) /
        ((d : ℂ) ^ (v.length - 1) * ((v.length - 1).factorial : ℂ)) := by
    rw [add_pow, show v.length - 1 + 1 = v.length by omega,
      ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [progression_weight v d hd hv i, hv i, pow_mul, one_pow]
    push_cast
    ring
  constructor
  · apply upper_two v d
    intro z hz
    rw [gen, div_eq_zero_iff] at hz
    have hden : (d : ℂ) ^ (v.length - 1) * ((v.length - 1).factorial : ℂ) ≠ 0 := by
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne'))
        (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
    exact add_eq_zero_iff_eq_neg.mp (pow_eq_zero_iff'.mp (hz.resolve_right hden)).1
  · intro hl ho
    have hz := gen (-1)
    rw [fourier_mass v 2 (by decide) (-1) (by norm_num), Fin.sum_univ_two,
      ho.neg_one_pow, neg_add_cancel, zero_pow (by omega : v.length - 1 ≠ 0), zero_div] at hz
    have hm : mass v 2 0 = mass v 2 1 := by
      have hc : (mass v 2 0 : ℂ) - (mass v 2 1 : ℂ) = 0 := by
        simpa [sub_eq_add_neg] using hz
      exact_mod_cast (sub_eq_zero.mp hc)
    refine ⟨by decide, ?_⟩
    intro r s
    fin_cases r <;> fin_cases s <;> simp [hm]
