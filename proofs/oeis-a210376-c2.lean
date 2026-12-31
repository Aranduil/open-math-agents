import OMAStatements.S_oeis_a210376_c2

open OMA.S_oeis_a210376_c2

namespace OMA.P_oeis_a210376_c2

open PowerSeries

abbrev Cell := Fin 2 × Fin 2
abbrev Tuple (t : ℕ) := {f : Cell → ℕ // ∑ i, f i = t}
abbrev Good (n : ℕ) := {f : Tuple (n + 4) // ∀ i, f.val i ≤ n}
abbrev Bad (n : ℕ) := {f : Tuple (n + 4) // ¬ ∀ i, f.val i ≤ n}

noncomputable instance (t : ℕ) : Finite (Tuple t) :=
  Finite.of_equiv _ (Sym.equivNatSumOfFintype (α := Cell) (n := t))

lemma tupleCard (t : ℕ) : Nat.card (Tuple t) = (t + 3).choose 3 := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (α := Cell) (n := t)),
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [show 2 * 2 + t - 1 = t + 3 by omega, Nat.choose_symm_add]

def goodEquiv (n : ℕ) :
    ↑(Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (Fin (n + 1)) =>
      ∑ i, ∑ j, (M i j : ℕ) = n + 4) ≃ Good n where
  toFun M := ⟨⟨fun i => (M.val i.1 i.2 : ℕ), by
    exact (Fintype.sum_prod_type' fun i j => (M.val i j : ℕ)).trans
      (Finset.mem_filter.mp M.prop).2⟩,
    fun i => Nat.le_of_lt_succ (M.val i.1 i.2).isLt⟩
  invFun f := ⟨fun i j => ⟨f.val.val (i,j), Nat.lt_succ_of_le (f.prop (i,j))⟩, by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      exact (Fintype.sum_prod_type f.val.val).symm.trans f.val.prop⟩⟩
  left_inv M := Subtype.ext (funext fun _ => funext fun _ => Fin.ext rfl)
  right_inv f := Subtype.ext (Subtype.ext (funext fun ⟨_,_⟩ => rfl))

def bump (i : Cell) (k : ℕ) (f : Cell → ℕ) : Cell → ℕ :=
  fun j => f j + if j = i then k else 0

lemma sumBump (i : Cell) (k : ℕ) (f : Cell → ℕ) :
    ∑ j, bump i k f j = (∑ j, f j) + k := by
  simp [bump, Finset.sum_add_distrib]

lemma entry (f : Tuple t) (i : Cell) : f.val i ≤ t := by
  exact (Finset.single_le_sum (f := f.val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq f.prop

def badMap (n : ℕ) (q : Cell × Tuple 3) : Bad n :=
  ⟨⟨bump q.1 (n + 1) q.2.val, by rw [sumBump, q.2.prop]; omega⟩,
    fun h => by have := h q.1; simp [bump] at this; omega⟩

noncomputable def badEquiv (n : ℕ) (hn : 3 ≤ n) : Cell × Tuple 3 ≃ Bad n := by
  refine Equiv.ofBijective (badMap n) ⟨?_, ?_⟩
  · rintro ⟨i,f⟩ ⟨j,g⟩ h
    have he (p : Cell) : bump i (n+1) f.val p = bump j (n+1) g.val p :=
      congrArg (fun x : Bad n => x.val.val p) h
    have hij : i = j := by
      by_contra hne
      have hi := he i
      simp [bump, hne] at hi
      have hg := entry g i
      omega
    subst j
    congr 1
    exact Subtype.ext (funext fun p => Nat.add_right_cancel (he p))
  · intro f
    obtain ⟨i, hi⟩ : ∃ i, n < f.val.val i := by
      simpa only [not_forall, not_le] using f.prop
    let g : Cell → ℕ := fun j => f.val.val j - if j = i then n + 1 else 0
    have he : bump i (n+1) g = f.val.val := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [bump, g, Nat.sub_add_cancel hi]
      · simp [bump, g, hj]
    have hs := sumBump i (n+1) g
    rw [he, f.val.prop] at hs
    exact ⟨(i, ⟨g, by omega⟩), Subtype.ext (Subtype.ext he)⟩

lemma count (n : ℕ) (hn : 3 ≤ n) : a n + 80 = (n + 7).choose 3 := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun f : Tuple (n + 4) => ∀ i, f.val i ≤ n))
  change Nat.card (Good n ⊕ Bad n) = Nat.card (Tuple (n + 4)) at h
  rw [Nat.card_sum, ← Nat.card_congr (goodEquiv n), Nat.card_eq_finsetCard,
    ← Nat.card_congr (badEquiv n hn), Nat.card_prod, tupleCard, tupleCard] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at h
  exact h

lemma closed (n : ℕ) (hn : 2 < n) :
    6 * (a n : ℤ) = -270 + 107 * n + 18 * n ^ 2 + n ^ 3 := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (count n hn)
  have h' := congrArg (fun x : ℕ => (x : ℤ)) (Nat.descFactorial_eq_factorial_mul_choose (n+7) 3)
  norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_sub (show 3 ≤ n+7 by omega)] at h h'
  linear_combination h' * (-1) + h * 6

lemma recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  have h₀ := closed n (by omega)
  have h₁ := closed (n-1) (by omega)
  have h₂ := closed (n-2) (by omega)
  have h₃ := closed (n-3) (by omega)
  have h₄ := closed (n-4) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega)] at h₁ h₂ h₃ h₄
  have e : 6 * ((a n : ℤ) - (4 * a (n-1) - 6 * a (n-2) + 4 * a (n-3) - a (n-4))) = 0 := by
    linear_combination h₀ - 4*h₁ + 6*h₂ - 4*h₃ + h₄
  omega

lemma a0 : a 0 = 0 := by decide +kernel
lemma a1 : a 1 = 0 := by decide +kernel
lemma a2 : a 2 = 10 := by decide +kernel
lemma a3 : a 3 = 40 := by have h := closed 3 (by decide); norm_num at h; omega
lemma a4 : a 4 = 85 := by have h := closed 4 (by decide); norm_num at h; omega
lemma a5 : a 5 = 140 := by have h := closed 5 (by decide); norm_num at h; omega
lemma a6 : a 6 = 206 := by have h := closed 6 (by decide); norm_num at h; omega

lemma series :
    mk (fun n => (a n : ℤ)) * (1 - X) ^ 4 =
      (X ^ 2 * (10 - 15 * X ^ 2 + 6 * X ^ 4) : PowerSeries ℤ) := by
  let A := mk (fun n => (a n : ℤ))
  change A * (1-X)^4 = _
  rw [show A * (1-X)^4 =
    A - (C 4 * A) * X^1 + (C 6 * A) * X^2 - (C 4 * A) * X^3 + A * X^4 by
      norm_num [map_ofNat]; ring,
    show (X ^ 2 * (10 - 15 * X ^ 2 + 6 * X ^ 4) : PowerSeries ℤ) =
      C 10 * X^2 - C 15 * X^4 + C 6 * X^6 by norm_num [map_ofNat]; ring]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mul_X_pow', coeff_C_mul, A, coeff_mk]
  by_cases hn : 6 < n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 6 by omega)]
    linarith only [recurrence n hn]
  · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6]

end OMA.P_oeis_a210376_c2

open OMA.P_oeis_a210376_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a210376_c2.main :=
  ⟨series, closed, recurrence⟩
