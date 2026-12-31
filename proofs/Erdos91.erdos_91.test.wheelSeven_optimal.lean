import FormalConjectures.ErdosProblems.«91»

/-!
Erdős 91, optimality of the unit hexagon with its center. The integer
coordinates give squared distances 1, 3 and 4. For the lower bound,
a relation on the six quadratic monomials kills both halves of the
distance kernel after summation. The positive diagonal then contradicts
the nonzero coefficient.

The construction and the rank argument come from the earlier Left to Solve proofs.
The first solution was credited to shivareddy42 via the reduction.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1ea8c05e991870bb19c2082d22c26bbd1860f6fb/proofs/Erdos91.erdos_91.test.wheelSeven_optimal.lean (via LTS Wiki)
-- Source: https://www.erdosproblems.com/91

open Finset EuclideanGeometry Erdos91

private def xy : Fin 7 → ℤ × ℤ
  | 0 => (2, 1) | 1 => (4, 1) | 2 => (3, 2) | 3 => (1, 2) | 4 => (0, 1) | 5 => (1, 0) | 6 => (3, 0)

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.wheelSeven_optimal := by
  let a (i j : Fin 7) : ℤ := ((xy i).1 - (xy j).1) ^ 2 + 3 * ((xy i).2 - (xy j).2) ^ 2
  have b : ∀ i j : Fin 7, i ≠ j → a i j ∈ ({4, 12, 16} : Finset ℤ) := by decide
  classical
  let f (i : Fin 7) : ℝ² := !₂[(xy i).1 / (2 : ℝ), ((xy i).2 : ℝ) * Real.sqrt 3 / 2]
  have d (i j : Fin 7) : (a i j : ℝ) / 4 = dist (f i) (f j) ^ 2 := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, f, a]
    ring_nf; norm_num; ring
  have e : wheelSeven = univ.image f := by
    rw [show (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
    simp only [image_insert, image_singleton]
    norm_num [wheelSeven, f, xy, mul_comm (2 : ℝ)]
  have h : wheelSeven.card = 7 := by
    rw [e, card_image_of_injective _ fun i j e => by_contra fun h => by
      have o := d i j; norm_num [e] at o; exact absurd (o ▸ b i j h) (by simp)]
    simp
  refine ⟨h, le_antisymm ?_ (Nat.sInf_le ⟨_, h, rfl⟩)⟩
  refine (card_le_card (t := ({4, 12, 16} : Finset ℤ).image fun n : ℤ => Real.sqrt (n / 4)) fun t T => by
    simp only [distanceSet, e, mem_image, mem_offDiag] at T ⊢
    obtain ⟨⟨_, _⟩, ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩, N⟩, rfl⟩ := T
    exact ⟨a i j, b i j (mt (congrArg f) N), by rw [d, Real.sqrt_sq dist_nonneg]⟩).trans
    ((card_image_le.trans card_le_three).trans (le_csInf ⟨_, _, h, rfl⟩ ?_))
  rintro _ ⟨A, H, rfl⟩
  by_contra! l
  rw [distinctDistances] at l
  have m {t} (T : t ∈ distanceSet A) : 0 < t := by
    obtain ⟨⟨_, _⟩, h, rfl⟩ := mem_image.1 T; exact dist_pos.2 (mem_offDiag.1 h).2.2
  obtain ⟨r, R, u, U, n⟩ : ∃ r > 0, ∃ u > 0, ∀ t ∈ distanceSet A, t = r ∨ t = u := by
    by_contra! h
    obtain ⟨r, R, _, _⟩ := h 1 one_pos 1 one_pos
    obtain ⟨u, U, X, _⟩ := h r (m R) r (m R)
    obtain ⟨v, V, Y, Z⟩ := h r (m R) u (m U)
    exact (Nat.not_lt.2 (Nat.le_of_lt_succ l))
      (Finset.two_lt_card_iff.2 ⟨v, u, r, V, U, R, Z, Y, X⟩)
  let q (p : ℝ²) := p 0 ^ 2 + p 1 ^ 2
  let s := r ^ 2 + u ^ 2
  let v (p : ℝ²) : Fin 6 → ℝ := ![1, p 0, p 1, p 0 ^ 2, p 0 * p 1, p 1 ^ 2]
  let w (p : ℝ²) : Fin 6 → ℝ :=
    ![q p ^ 2 - s * q p + r ^ 2 * u ^ 2 / 2, (s - 4 * q p) * p 0, (s - 4 * q p) * p 1,
      q p + 2 * p 0 ^ 2, 4 * p 0 * p 1, q p + 2 * p 1 ^ 2]
  obtain ⟨c, h, i, j⟩ := (Fintype.not_linearIndependent_iff (R := ℝ)
    (v := fun i : A => v i.1)).1 fun L => by simpa [H] using L.fintype_card_le_finrank
  let K (i j : A) := (dist i.1 j.1 ^ 2 - r ^ 2) * (dist i.1 j.1 ^ 2 - u ^ 2)
  have k i j : K i j = w i.1 ⬝ᵥ v j.1 + w j.1 ⬝ᵥ v i.1 := by
    simp [K, EuclideanSpace.dist_sq_eq, Real.dist_eq, q, s, w, v,
      dotProduct, Fin.sum_univ_succ]; ring
  have o : ∑ i : A, ∑ j : A, c i * c j * (w i.1 ⬝ᵥ v j.1) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    simpa [dotProduct_sum, mul_sum, mul_assoc] using congrArg (fun z => c i * (w i.1 ⬝ᵥ z)) h
  have z : ∑ i : A, ∑ j : A, c i * c j * K i j = 0 := by
    simp_rw [k, mul_add, sum_add_distrib]
    rw [o, zero_add, sum_comm]
    simpa only [mul_comm] using o
  have y i j : K i j = if i = j then r ^ 2 * u ^ 2 else 0 := by
    split_ifs with e
    · simp [K, e]
    · rcases n _ (mem_image.2 ⟨(i.1, j.1), mem_offDiag.2 ⟨i.2, j.2, mt Subtype.ext e⟩, rfl⟩) with h | h <;>
        simp [K, h]
  have p : 0 < ∑ i : A, c i ^ 2 * (r ^ 2 * u ^ 2) :=
    sum_pos' (fun _ _ => by positivity) ⟨i, mem_univ _, by positivity⟩
  -- Only the diagonal survives in the quadratic form.
  exact p.ne' (by simpa [y, mul_ite, sq, mul_assoc] using z)
