import OMAReductions.R_initial_sidon_differences_R2
import Mathlib

-- Target step: initial-sidon-differences.R2.H1 (OMA.R_initial_sidon_differences_R2.H1)
theorem OMA.solution : OMA.R_initial_sidon_differences_R2.H1 := by
  unfold OMA.R_initial_sidon_differences_R2.H1
  intro A r ha hl X
  dsimp only
  let b : ℤ → ℝ := fun z => if z ∈ A then 1 else 0
  let c : ℕ → ℝ := fun j => if j < r then -1 else 1
  let F : ℤ → ℝ := fun x => ∑ i ∈ Finset.range r, b (x + (i : ℤ))
  change ∑ x ∈ X, (F (x + r) - F x) ^ 2 ≤ 2 * (r : ℝ) * A.card
  have hF : ∀ x : ℤ, F (x + r) - F x = ∑ j ∈ Finset.range (2 * r), c j * b (x + j) := by
    intro x
    rw [two_mul, Finset.sum_range_add]
    have h1 : ∑ j ∈ Finset.range r, c j * b (x + j) = -F x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < r := Finset.mem_range.mp hj
      simp [c, hj']
    have h2 : ∑ j ∈ Finset.range r, c (r + j) * b (x + ↑(r + j)) = F (x + r) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj' : ¬(r + j < r) := by omega
      simp [c, hj', Nat.cast_add, add_assoc]
    rw [h1, h2]
    ring
  let Y : Finset ℤ := X ∪ (A ×ˢ Finset.range (2 * r)).image (fun p => p.1 - (p.2 : ℤ))
  have hXY : X ⊆ Y := Finset.subset_union_left
  have hAY : ∀ a ∈ A, ∀ j ∈ Finset.range (2 * r), a - (j : ℤ) ∈ Y := by
    intro a ha' j hj
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, j), Finset.mem_product.mpr ⟨ha', hj⟩, rfl⟩)
  have hle : ∑ x ∈ X, (F (x + r) - F x) ^ 2 ≤ ∑ x ∈ Y, (F (x + r) - F x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hXY (fun _ _ _ => sq_nonneg _)
  have hexp : ∑ x ∈ Y, (F (x + r) - F x) ^ 2 =
      ∑ j ∈ Finset.range (2 * r), ∑ k ∈ Finset.range (2 * r),
        c j * c k * ∑ x ∈ Y, b (x + j) * b (x + k) := by
    calc
      ∑ x ∈ Y, (F (x + r) - F x) ^ 2
          = ∑ x ∈ Y, (∑ j ∈ Finset.range (2 * r), c j * b (x + j)) *
              (∑ k ∈ Finset.range (2 * r), c k * b (x + k)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hF x, sq]
      _ = ∑ x ∈ Y, ∑ j ∈ Finset.range (2 * r), ∑ k ∈ Finset.range (2 * r),
            c j * c k * (b (x + j) * b (x + k)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = ∑ j ∈ Finset.range (2 * r), ∑ x ∈ Y, ∑ k ∈ Finset.range (2 * r),
            c j * c k * (b (x + j) * b (x + k)) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (2 * r), ∑ k ∈ Finset.range (2 * r), ∑ x ∈ Y,
            c j * c k * (b (x + j) * b (x + k)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range (2 * r), ∑ k ∈ Finset.range (2 * r),
            c j * c k * ∑ x ∈ Y, b (x + j) * b (x + k) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
  have hshift : ∀ j ∈ Finset.range (2 * r), ∀ g : ℤ → ℝ,
      ∑ x ∈ Y, b (x + j) * g (x + j) = ∑ a ∈ A, g a := by
    intro j hj g
    have hsub : A.image (fun a => a - (j : ℤ)) ⊆ Y := by
      intro x hx
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hx
      exact hAY a ha' j hj
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ a' _ h => by omega)]
      refine Finset.sum_congr rfl fun a ha' => ?_
      simp [b, ha']
    · intro x _ hx
      have hnot : x + (j : ℤ) ∉ A := by
        intro hmem
        exact hx (Finset.mem_image.mpr ⟨x + (j : ℤ), hmem, by omega⟩)
      simp [b, hnot]
  have hinner_lt : ∀ j ∈ Finset.range (2 * r), ∀ k ∈ Finset.range (2 * r), j < k →
      ∑ x ∈ Y, b (x + j) * b (x + k) = 1 := by
    intro j hj k hk hlt
    have hj' : j < 2 * r := Finset.mem_range.mp hj
    have hk' : k < 2 * r := Finset.mem_range.mp hk
    have hrew : ∑ x ∈ Y, b (x + j) * b (x + k) =
        ∑ x ∈ Y, b (x + j) * b ((x + j) + ((k - j : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      omega
    rw [hrew, hshift j hj (fun z => b (z + ((k - j : ℕ) : ℤ)))]
    exact OMA.R_initial_sidon_differences_R2.pairOne A ha (k - j) (by omega) (by omega) b
      (fun _ => rfl)
  have hinner : ∀ j ∈ Finset.range (2 * r), ∀ k ∈ Finset.range (2 * r),
      ∑ x ∈ Y, b (x + j) * b (x + k) = (if j = k then (A.card : ℝ) - 1 else 0) + 1 := by
    intro j hj k hk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [hinner_lt j hj k hk hlt, if_neg (ne_of_lt hlt), zero_add]
    · rw [if_pos rfl, sub_add_cancel, hshift j hj b]
      calc
        ∑ a ∈ A, b a = ∑ _a ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun a ha' => by simp [b, ha']
        _ = (A.card : ℝ) := by simp
    · have hcomm : ∑ x ∈ Y, b (x + j) * b (x + k) = ∑ x ∈ Y, b (x + k) * b (x + j) :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hcomm, hinner_lt k hk j hj hgt, if_neg (ne_of_gt hgt), zero_add]
  have hsumc : ∑ j ∈ Finset.range (2 * r), c j = 0 := by
    rw [two_mul, Finset.sum_range_add]
    have h1 : ∑ j ∈ Finset.range r, c j = -(r : ℝ) := by
      calc
        ∑ j ∈ Finset.range r, c j = ∑ _j ∈ Finset.range r, (-1 : ℝ) :=
          Finset.sum_congr rfl fun j hj => by simp [c, Finset.mem_range.mp hj]
        _ = -(r : ℝ) := by simp
    have h2 : ∑ j ∈ Finset.range r, c (r + j) = (r : ℝ) := by
      calc
        ∑ j ∈ Finset.range r, c (r + j) = ∑ _j ∈ Finset.range r, (1 : ℝ) :=
          Finset.sum_congr rfl fun j _ => by simp [c, show ¬(r + j < r) by omega]
        _ = (r : ℝ) := by simp
    linarith
  have heval : ∑ j ∈ Finset.range (2 * r), ∑ k ∈ Finset.range (2 * r),
      c j * c k * ((if j = k then (A.card : ℝ) - 1 else 0) + 1) =
      2 * (r : ℝ) * ((A.card : ℝ) - 1) := by
    have hsplit : ∀ j ∈ Finset.range (2 * r),
        ∑ k ∈ Finset.range (2 * r),
          c j * c k * ((if j = k then (A.card : ℝ) - 1 else 0) + 1) =
        c j * c j * ((A.card : ℝ) - 1) + c j * ∑ k ∈ Finset.range (2 * r), c k := by
      intro j hj
      calc
        ∑ k ∈ Finset.range (2 * r),
            c j * c k * ((if j = k then (A.card : ℝ) - 1 else 0) + 1)
            = ∑ k ∈ Finset.range (2 * r),
                ((if k = j then c j * c j * ((A.card : ℝ) - 1) else 0) + c j * c k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hjk : j = k
              · subst hjk; simp; ring
              · have hkj : k ≠ j := Ne.symm hjk
                simp [hjk, hkj]
        _ = (∑ k ∈ Finset.range (2 * r), if k = j then c j * c j * ((A.card : ℝ) - 1) else 0) +
              ∑ k ∈ Finset.range (2 * r), c j * c k := Finset.sum_add_distrib
        _ = c j * c j * ((A.card : ℝ) - 1) + c j * ∑ k ∈ Finset.range (2 * r), c k := by
              rw [Finset.sum_ite_eq', if_pos hj, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hsplit]
    simp only [hsumc, mul_zero, add_zero]
    have hcsq : ∀ j ∈ Finset.range (2 * r), c j * c j * ((A.card : ℝ) - 1) = (A.card : ℝ) - 1 := by
      intro j _
      dsimp [c]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hcsq]
    simp [Nat.cast_mul]
    ring
  have hY : ∑ x ∈ Y, (F (x + r) - F x) ^ 2 = 2 * (r : ℝ) * ((A.card : ℝ) - 1) := by
    rw [hexp]
    calc
      ∑ j ∈ Finset.range (2 * r), ∑ k ∈ Finset.range (2 * r),
          c j * c k * ∑ x ∈ Y, b (x + j) * b (x + k)
          = ∑ j ∈ Finset.range (2 * r), ∑ k ∈ Finset.range (2 * r),
              c j * c k * ((if j = k then (A.card : ℝ) - 1 else 0) + 1) := by
            refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
            rw [hinner j hj k hk]
      _ = 2 * (r : ℝ) * ((A.card : ℝ) - 1) := heval
  linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
