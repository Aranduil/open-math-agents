import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1

/-! A criterion for large first gaps via prime index residues. -/

-- Credit: @kumagi
namespace OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R2

open Filter Finset

/- P j consists of pairs of prime indices i and i+k+1 at displacement d,
encoded by (i,k), in the j-th logarithmic shell. Thus k is the number
of intervening primes. We only consider the tail in d. -/

/-- Bounded mean number of interior primes on a majority of shells. -/
def H1 : Prop := ∀ L : ℝ, 0 < L → ∃ B : ℕ, ∀ᶠ d : ℕ in atTop, d % 2 = 0 →
  let P := fun j : ℕ =>
      ((range ⌈Real.exp (((d : ℝ) + j + 1) / L)⌉₊ ×ˢ range d).filter fun x =>
        Real.exp (((d : ℝ) + j) / L) ≤ (x.1 : ℝ) ∧
        Nat.nth Nat.Prime (x.1 + x.2 + 1) - Nat.nth Nat.Prime x.1 = d)
  d < 2 * ((range d).filter fun j =>
    (∑ x ∈ P j, x.2) ≤ B * (P j).card).card

/-- A band of fixed moduli with sufficiently many rank differences
congruent to one, summed over moduli, on a majority of shells. -/
def H2 : Prop := ∀ L : ℝ, 0 < L → ∀ M : ℕ, ∃ Q : ℕ, 0 < Q ∧
  ∀ᶠ d : ℕ in atTop, d % 2 = 0 →
  let P := fun j : ℕ =>
      ((range ⌈Real.exp (((d : ℝ) + j + 1) / L)⌉₊ ×ˢ range d).filter fun x =>
        Real.exp (((d : ℝ) + j) / L) ≤ (x.1 : ℝ) ∧
        Nat.nth Nat.Prime (x.1 + x.2 + 1) - Nat.nth Nat.Prime x.1 = d)
  d < 2 * ((range d).filter fun j =>
    M * (P j).card < Q * ∑ x ∈ P j, ((Ico Q (2*Q)).filter fun q => q ∣ x.2).card).card

/-- A positive rank excess k cannot register more than k/Q times.
Each hit has a different positive complementary divisor. -/
theorem band_bound {Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k) :
    Q * ((Ico Q (2*Q)).filter fun q => q ∣ k).card ≤ k := by
  let S := (Ico Q (2*Q)).filter fun q => q ∣ k
  have h : S.card ≤ (Icc 1 (k / Q)).card := by
    apply card_le_card_of_injOn (fun q => k / q)
    · intro q hq
      obtain ⟨h,hd⟩ := mem_filter.mp hq
      have h1 := (mem_Ico.mp h).1
      have h2 := Nat.le_of_dvd hk hd
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le (by omega : 0 < q)).2 (by simpa),
        Nat.div_le_div_left h1 hQ⟩
    · intro a ha b hb he
      change k / a = k / b at he
      have ea := Nat.div_mul_cancel (mem_filter.mp ha).2
      have eb := Nat.div_mul_cancel (mem_filter.mp hb).2
      rw [← he] at eb
      have hp : 0 < k / a := Nat.pos_of_ne_zero fun hz => by
        rw [hz, zero_mul] at ea
        omega
      exact Nat.eq_of_mul_eq_mul_left hp (ea.trans eb.symm)
  change Q * S.card ≤ k
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hQ).mp (by simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h)

/-- Quantitative lower bound, retaining repeated observations of zero. -/
theorem excess (P : Finset (ℕ × ℕ)) {Q : ℕ} (hQ : 0 < Q) :
    Q * (∑ x ∈ P, ((Ico Q (2*Q)).filter fun q => q ∣ x.2).card) ≤
      (∑ x ∈ P, x.2) + (P.filter fun x => x.2 = 0).card * (Q * Q) := by
  rw [mul_sum, ← sum_const_nat (s := P.filter fun x => x.2 = 0)
    (m := Q * Q) (f := fun _ => Q * Q) (by simp), sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : x.2 = 0
  · simp [hx, Nat.card_Ico, two_mul]
  · simpa [hx] using band_bound hQ (Nat.pos_of_ne_zero hx)

theorem overlap (d : ℕ) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B]
    (ha : d < 2 * ((range d).filter A).card)
    (hb : d < 2 * ((range d).filter B).card) : ∃ j < d, A j ∧ B j := by
  by_contra! h
  have hd : Disjoint ((range d).filter A) ((range d).filter B) := by
    rw [disjoint_left]
    intro j hj hj'
    exact h j (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2 (mem_filter.mp hj').2
  have hc := card_le_card (union_subset (filter_subset A (range d)) (filter_subset B (range d)))
  rw [card_union_of_disjoint hd, card_range] at hc
  omega

/-- A fixed finite collection of values eventually contributes no new hits. -/
theorem new_large (D : ℕ) : ∀ᶠ n : ℕ in atTop,
    (∀ i ≤ n, primeGap i ≠ primeGap (n+1)) → D ≤ primeGap (n+1) := by
  induction D with
  | zero => exact Eventually.of_forall fun _ _ => Nat.zero_le _
  | succ D ih =>
    by_cases hx : ∃ i, primeGap i = D
    · obtain ⟨i, hi⟩ := hx
      filter_upwards [ih, eventually_ge_atTop i] with n hn hni hnew
      have e := hnew i hni
      have := hn hnew
      omega
    · filter_upwards [ih] with n hn hnew
      have e : primeGap (n+1) ≠ D := fun h => hx ⟨_, h⟩
      exact Nat.lt_of_le_of_ne (hn hnew) (Ne.symm e)

/-- No completion condition is needed for this implication. -/
theorem first_hit (h1 : H1) (h2 : H2) (L : ℝ) (hL : 0 < L) :
    ∀ᶠ d : ℕ in atTop, d % 2 = 0 →
      ∃ i : ℕ, (i : ℝ) < Real.exp (2 * d / L) ∧ primeGap i = d := by
  obtain ⟨B,hB⟩ := h1 L hL
  obtain ⟨Q,hQ,hband⟩ := h2 L hL B
  filter_upwards [hB,hband] with d hm hr he
  let P := fun j : ℕ =>
      ((range ⌈Real.exp (((d : ℝ) + j + 1) / L)⌉₊ ×ˢ range d).filter fun x =>
        Real.exp (((d : ℝ) + j) / L) ≤ (x.1 : ℝ) ∧
        Nat.nth Nat.Prime (x.1 + x.2 + 1) - Nat.nth Nat.Prime x.1 = d)
  obtain ⟨j,hj,hmj,hrj⟩ := overlap d _ _ (hm he) (hr he)
  have hex := excess (P j) hQ
  have hlt : (∑ x ∈ P j, x.2) < Q * ∑ x ∈ P j,
      ((Ico Q (2*Q)).filter fun q => q ∣ x.2).card := lt_of_le_of_lt hmj hrj
  have hp : 0 < ((P j).filter fun x => x.2 = 0).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul, add_zero] at hex
    exact hlt.not_ge hex
  obtain ⟨⟨i,k⟩, hx⟩ := card_pos.mp hp
  obtain ⟨hi,hk⟩ := mem_filter.mp hx
  change k = 0 at hk
  subst k
  obtain ⟨hij,_,hgap⟩ := mem_filter.mp hi
  refine ⟨i, ?_, by simpa [primeGap] using hgap⟩
  have hi' := Nat.lt_ceil.mp (mem_range.mp (mem_product.mp hij).1)
  refine lt_of_lt_of_le hi' (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hL.le))
  have : (j : ℝ) + 1 ≤ d := by exact_mod_cast hj
  linarith

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_ii_R1.H2 := by
  intro h1 h2 C
  let L := 2 * max C 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨D,hD⟩ := eventually_atTop.mp (first_hit h1 h2 L hL)
  filter_upwards [new_large D, eventually_ge_atTop 1] with n hn hn1
  dsimp only
  intro _ he hnew _
  obtain ⟨i,hi,hgap⟩ := hD _ (hn hnew) he
  have hni : n < i := lt_of_not_ge fun h => hnew i h hgap
  have hl : Real.log n < 2 * primeGap (n+1) / L := by
    apply (Real.log_lt_iff_lt_exp (by exact_mod_cast (show 0 < n by omega))).mpr
    exact lt_trans (by exact_mod_cast hni) hi
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have h := (lt_div_iff₀ hL).mp hl
  unfold L at h
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 1) hlog]

end OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R2
