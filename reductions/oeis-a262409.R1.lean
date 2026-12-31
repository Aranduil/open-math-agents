import OMAStatements.S_oeis_a262409

-- Reduction oeis-a262409.R1 of A262409: Positive integers m such that pi(m^3) = pi(j^3) + pi(k^3) for some 0 < j <= k < m.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a262409_R1

/- For each n count the absolute errors on n < z ≤ 4^n.
The first estimate compares the triangular averages at two widths.
The second uses only positive errors and counts coincidences between
two triples. The width w ranges from n through 2n - 1 in both estimates.

Writing A for the centered sum and B for its translate to w gives
A(2w) = 2 A(w) + B(w). If the center is empty, weighted Cauchy-Schwarz
bounds A(w)^2 by w(w-1) P(w) / 2. The two estimates then contradict
each other after summation, even if neither holds at each width. -/

/-- On arbitrarily large blocks, bound growth on doubling the width
of a triangular smoothing of the absolute errors. -/
def H1 : Prop :=
  let f : ℕ → ℕ := fun j => Nat.primeCounting (j^3)
  let c : ℕ → ℕ → ℕ := fun n r =>
    let s := Finset.range (4^n + 1)
    ((s ×ˢ s ×ˢ s).filter fun t =>
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ n < t.2.2 ∧
      Nat.dist (f t.1 + f t.2.1) (f t.2.2) = r).card
  let A : ℕ → ℕ → ℕ := fun n w =>
    ∑ r ∈ Finset.range (w+1), (w-r) * c n r
  ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧
    (∑ w ∈ Finset.Ico n (2*n), (w-1) * (A n (2*w) - 2*A n w)^2) <
      ∑ w ∈ Finset.Ico n (2*n), 4*w * (A n w)^2

/-- An averaged collision bound for positive errors alone. B gives
a triangular comparison centered at w. P counts pairs at a common
positive error, weighted toward the lower end. -/
def H2 : Prop :=
  let f : ℕ → ℕ := fun j => Nat.primeCounting (j^3)
  let c : ℕ → ℕ → ℕ := fun n r =>
    let s := Finset.range (4^n + 1)
    ((s ×ˢ s ×ˢ s).filter fun t =>
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ n < t.2.2 ∧
      Nat.dist (f t.1 + f t.2.1) (f t.2.2) = r).card
  let B : ℕ → ℕ → ℕ := fun n w =>
    ∑ i ∈ Finset.range (2*w), min (i+1) (2*w-(i+1)) * c n (i+1)
  let P : ℕ → ℕ → ℕ := fun n w =>
    ∑ i ∈ Finset.range w, (w-(i+1)) * (c n (i+1))^2
  ∃ L : ℕ, ∀ n : ℕ, L ≤ n →
    (∑ w ∈ Finset.Ico n (2*n), 2*w^2*(w-1) * P n w) ≤
      ∑ w ∈ Finset.Ico n (2*n), (w-1) * (B n w)^2

-- Splitting the doubled triangle leaves a translate supported on positive errors.
lemma double_triangle (c : ℕ → ℕ) (w : ℕ) :
    (∑ r ∈ Finset.range (2*w+1), (2*w-r)*c r) =
    2*(∑ r ∈ Finset.range (w+1), (w-r)*c r) +
      ∑ i ∈ Finset.range (2*w), min (i+1) (2*w-(i+1))*c (i+1) := by
  have hpad : (∑ i ∈ Finset.range w, (w-(i+1))*c (i+1)) =
      ∑ i ∈ Finset.range (2*w), (w-(i+1))*c (i+1) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ h
    simp only [Finset.mem_range] at h
    rw [Nat.sub_eq_zero_of_le (by omega), zero_mul]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (n := w),
    Nat.sub_zero, Nat.sub_zero, hpad, mul_add, add_right_comm _ (2 * (w*c 0)),
    ← mul_assoc 2 w, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc, ← add_mul]
  congr 1
  omega

lemma triangle_weight (w : ℕ) :
    (∑ i ∈ Finset.range w, (w-(i+1))) * 2 = w * (w-1) := by
  simp only [← Nat.sub_sub, Nat.sub_right_comm w _ 1]
  rw [Finset.sum_range_reflect (fun i => i), Finset.sum_range_id_mul_two]

-- If error zero is absent, the weights on the remaining bins total w*(w-1)/2.
lemma collision_lower (c : ℕ → ℕ) (h : c 0 = 0) (w : ℕ) :
    4*w*(∑ r ∈ Finset.range (w+1), (w-r)*c r)^2 ≤
      2*w^2*(w-1)*(∑ i ∈ Finset.range w, (w-(i+1))*c (i+1)^2) := by
  let W := ∑ i ∈ Finset.range w, (w-(i+1))
  let P := ∑ i ∈ Finset.range w, (w-(i+1))*c (i+1)^2
  have hcs : (∑ r ∈ Finset.range (w+1), (w-r)*c r)^2 ≤ W * P := by
    rw [Finset.sum_range_succ', h, mul_zero, add_zero]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range w)
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (by intros; exact le_of_eq (by ring))
  have hw : W * 2 = w * (w-1) := triangle_weight w
  change _ ≤ 2*w^2*(w-1)*P
  calc
    _ ≤ 4*w*(W*P) := Nat.mul_le_mul_left _ hcs
    _ = 2*w*(W*2)*P := by ring
    _ = _ := by rw [hw]; ring

lemma force_zero (c : ℕ → ℕ) (n : ℕ)
    (hg : (∑ w ∈ Finset.Ico n (2*n), (w-1) *
      ((∑ r ∈ Finset.range (2*w+1), (2*w-r)*c r) -
        2*(∑ r ∈ Finset.range (w+1), (w-r)*c r))^2) <
      ∑ w ∈ Finset.Ico n (2*n), 4*w*(∑ r ∈ Finset.range (w+1), (w-r)*c r)^2)
    (hp : (∑ w ∈ Finset.Ico n (2*n), 2*w^2*(w-1) *
      (∑ i ∈ Finset.range w, (w-(i+1))*c (i+1)^2)) ≤
      ∑ w ∈ Finset.Ico n (2*n), (w-1) *
        (∑ i ∈ Finset.range (2*w), min (i+1) (2*w-(i+1))*c (i+1))^2) :
    0 < c 0 := by
  by_contra! h
  simp_rw [double_triangle c, Nat.add_sub_cancel_left] at hg
  exact hg.not_ge ((Finset.sum_le_sum fun w _ =>
    collision_lower c (Nat.eq_zero_of_le_zero h) w).trans hp)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262409.main := by
  intro hg hp
  obtain ⟨L, hP⟩ := hp
  let f : ℕ → ℕ := fun j => Nat.primeCounting (j^3)
  let c : ℕ → ℕ → ℕ := fun n r =>
    let s := Finset.range (4^n + 1)
    ((s ×ˢ s ×ˢ s).filter fun t =>
      0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ n < t.2.2 ∧
      Nat.dist (f t.1 + f t.2.1) (f t.2.2) = r).card
  intro hfin
  obtain ⟨M, hM⟩ := (hfin.image (fun t : ℕ × ℕ × ℕ => t.2.2)).bddAbove
  obtain ⟨n, hn, hA⟩ := hg (max L M)
  have hpos : 0 < c n 0 := force_zero (c n) n hA (hP n ((le_max_left _ _).trans hn))
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨_, hx, hxy, hyz, hz, he⟩ := Finset.mem_filter.mp ht
  have hle : t.2.2 ≤ M := hM ⟨t, ⟨hx, hxy, hyz, Nat.eq_of_dist_eq_zero he⟩, rfl⟩
  exact hz.not_ge (hle.trans ((le_max_right _ _).trans hn))

end OMA.R_oeis_a262409_R1
