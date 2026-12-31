import OMAStatements.S_mo_423623

open OMA.S_mo_423623
open scoped BigOperators

private lemma mem_hull_of_weights {n : ℕ} (b s : ℝ) (a : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j ≤ 1) :
    (fun j => b + s * a j) ∈ convexHull ℝ (Set.range (vertices n b s)) := by
  -- The base vertex receives the weight left over from the axis vertices.
  let w : Option (Fin n) → ℝ
    | none => 1 - ∑ j, a j
    | some j => a j
  have hw : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    change 1 - (∑ j, a j) + (∑ j, a j) = 1
    ring
  have hvertex (i : Option (Fin n)) (j : Fin n) :
      vertices n b s i j = b + (if i = some j then s else 0) := by
    cases i <;> simp [vertices]
  have hcomb :
      (∑ i, w i • vertices n b s i) = fun j => b + s * a j := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvertex,
      mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, hw, one_mul]
    change b + a j * s = b + s * a j
    rw [mul_comm (a j)]
  rw [← hcomb]
  refine (convex_convexHull ℝ _).sum_mem (w := w) ?_ hw ?_
  · intro i _
    cases i with
    | none => exact sub_nonneg.mpr hsum
    | some j => exact ha j
  · intro i _
    exact subset_convexHull ℝ _ ⟨i, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_423623.main := by
  intro n hn r
  have hr : 1 ≤ r := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [r]
    linarith
  have hr0 : 0 < r := by linarith
  constructor
  · intro v j
    cases v with
    | none => simpa [vertices] using And.intro hr0.le hr
    | some i =>
      by_cases hij : i = j
      · simp only [vertices, if_pos hij, zero_add, abs_of_nonneg hr0.le, le_refl,
          true_and]
        rw [abs_le]
        constructor <;> linarith
      · simpa [vertices, hij] using And.intro hr0.le hr
  · intro x hx
    -- The coordinate sums from the two opposite corners add up to twice the radius.
    by_cases h : ∑ j, x j ≤ r
    · left
      have hsum : ∑ j, x j / r ≤ 1 := by
        rw [← Finset.sum_div, div_le_iff₀ hr0, one_mul]
        exact h
      have hx' := mem_hull_of_weights 0 r (fun j => x j / r)
        (fun j => div_nonneg (hx j).1 hr0.le) hsum
      have hrepr : (fun j => 0 + r * (x j / r)) = x := by
        funext j
        rw [zero_add, mul_comm r, div_mul_cancel₀ _ hr0.ne']
      rwa [hrepr] at hx'
    · right
      have hsum : ∑ j, (1 - x j) / r ≤ 1 := by
        rw [← Finset.sum_div, div_le_iff₀ hr0, one_mul, Finset.sum_sub_distrib]
        have hconst : ∑ _j : Fin n, (1 : ℝ) = n := by
          simp
        rw [hconst]
        have hrn : (n : ℝ) = 2 * r := by dsimp [r]; ring
        linarith [lt_of_not_ge h]
      have hx' := mem_hull_of_weights 1 (-r) (fun j => (1 - x j) / r)
        (fun j => div_nonneg (sub_nonneg.mpr (hx j).2) hr0.le) hsum
      have hrepr : (fun j => 1 + (-r) * ((1 - x j) / r)) = x := by
        funext j
        rw [neg_mul, mul_comm r, div_mul_cancel₀ _ hr0.ne']
        ring
      rwa [hrepr] at hx'
