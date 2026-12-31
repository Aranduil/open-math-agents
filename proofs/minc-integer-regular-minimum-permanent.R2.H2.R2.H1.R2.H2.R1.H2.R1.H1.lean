import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1_H2_R1

/-!
# Rectangle Lower Bound on Weighted Pinned Permutations

Proves the rectangle inequality for the flow of permutations pinned at two positions
`p x = h` and `p v = i`:
for any row subset `A ⊆ (univ.erase h).erase i` and column subset `B ⊆ (univ.erase x).erase v`,
`P * (A.card + B.card) ≤ P * (n - 2) + ∑ j ∈ A, ∑ y ∈ B, D j y * F y j`.

Method:
1. For each permutation `p` with `p x = h` and `p v = i`, `p` maps `B` injectively into
   `R = (univ.erase h).erase i` (of size `n - 2`), so inclusion-exclusion on `A ∪ B.image p ⊆ R`
   gives `A.card + B.card ≤ (n - 2) + (A ∩ B.image p).card`.
2. Expressing `(A ∩ B.image p).card = ∑ j ∈ A, ∑ y ∈ B, (if p y = j then 1 else 0)`,
   weighting by the permutation product `∏ b ∈ (univ.erase x).erase v, D (p b) b`,
   factoring out `D j y` at `y ∈ (univ.erase x).erase v`, and summing over all `p : Perm (Fin n)`
   yields the stated bound directly.
-/

theorem OMA.solution :
    OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro n D x v h i hxv hhi F P A hA B hB
  let R : Finset (Fin n) := (Finset.univ.erase h).erase i
  let C : Finset (Fin n) := (Finset.univ.erase x).erase v
  have hR_card : R.card = n - 2 := by
    have hi_mem : i ∈ Finset.univ.erase h := Finset.mem_erase.mpr ⟨hhi.symm, Finset.mem_univ i⟩
    have hh_mem : h ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ h
    have h1 : R.card = (Finset.univ.erase h).card - 1 := Finset.card_erase_of_mem hi_mem
    have h2 : (Finset.univ.erase h).card = (Finset.univ : Finset (Fin n)).card - 1 :=
      Finset.card_erase_of_mem hh_mem
    have h3 : (Finset.univ : Finset (Fin n)).card = n := by simp
    omega
  let w : Equiv.Perm (Fin n) → ℕ := fun p =>
    if p x = h ∧ p v = i then ∏ b ∈ C, D (p b) b else 0
  have hP_eq : P = ∑ p : Equiv.Perm (Fin n), w p := rfl
  have hperm_le : ∀ p : Equiv.Perm (Fin n),
      w p * (A.card + B.card) ≤
        w p * (n - 2) + ∑ j ∈ A, ∑ y ∈ B,
          D j y * (if p x = h ∧ p y = j ∧ p v = i then
            ∏ b ∈ ((Finset.univ.erase x).erase y).erase v, D (p b) b else 0) := by
    intro p
    by_cases hp : p x = h ∧ p v = i
    · have hwp : w p = ∏ b ∈ C, D (p b) b := if_pos hp
      have him_sub : B.image p ⊆ R := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨y, hyB, rfl⟩
        have hyC : y ∈ C := hB hyB
        have hyv : y ≠ v := (Finset.mem_erase.mp hyC).1
        have hyx : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hyC).2).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro heq
          exact hyv (p.injective (heq.trans hp.2.symm))
        · intro heq
          exact hyx (p.injective (heq.trans hp.1.symm))
      have hunion_le : (A ∪ B.image p).card ≤ n - 2 := by
        rw [← hR_card]
        exact Finset.card_le_card (Finset.union_subset hA him_sub)
      have hcard_im : (B.image p).card = B.card := Finset.card_image_of_injective B p.injective
      have hinc : A.card + B.card ≤ (n - 2) + (A ∩ B.image p).card := by
        have h := Finset.card_union_add_card_inter A (B.image p)
        omega
      have hinter_eq :
          (A ∩ B.image p).card = ∑ j ∈ A, ∑ y ∈ B, if p y = j then 1 else 0 := by
        have hinner : ∀ j ∈ A,
            (∑ y ∈ B, if p y = j then 1 else 0) = if j ∈ B.image p then 1 else 0 := by
          intro j _
          by_cases hj : j ∈ B.image p
          · rw [if_pos hj]
            rcases Finset.mem_image.mp hj with ⟨y0, hy0B, rfl⟩
            have hcongr : ∀ y ∈ B, (if p y = p y0 then 1 else 0) = if y = y0 then 1 else 0 := by
              intro y _
              by_cases hy : y = y0
              · subst hy; simp
              · rw [if_neg hy, if_neg (fun he => hy (p.injective he))]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' B y0, if_pos hy0B]
          · rw [if_neg hj]
            refine Finset.sum_eq_zero fun y hyB => ?_
            rw [if_neg]
            intro he
            exact hj (Finset.mem_image.mpr ⟨y, hyB, he⟩)
        rw [Finset.sum_congr rfl hinner]
        have hfilt : (∑ j ∈ A, if j ∈ B.image p then 1 else 0) =
            (A.filter (· ∈ B.image p)).card := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [hfilt]
        have hcap_eq : A ∩ B.image p = A.filter (· ∈ B.image p) := by
          ext j
          simp [Finset.mem_inter, Finset.mem_filter]
        rw [hcap_eq]
      have hmul_card :
          w p * (A.card + B.card) ≤
            w p * (n - 2) + ∑ j ∈ A, ∑ y ∈ B, w p * (if p y = j then 1 else 0) := by
        have h1 := Nat.mul_le_mul_left (w p) hinc
        rw [hinter_eq] at h1
        rw [Nat.mul_add (w p) (n - 2), Finset.mul_sum] at h1
        have h2 : (∑ j ∈ A, w p * ∑ y ∈ B, if p y = j then 1 else 0) =
            ∑ j ∈ A, ∑ y ∈ B, w p * (if p y = j then 1 else 0) :=
          Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        rwa [h2] at h1
      refine hmul_card.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y hyB => ?_
      by_cases hpy : p y = j
      · rw [if_pos hpy, mul_one, hwp, if_pos ⟨hp.1, hpy, hp.2⟩]
        have hyC : y ∈ C := hB hyB
        have hprod := Finset.mul_prod_erase C (fun b => D (p b) b) hyC
        rw [hpy] at hprod
        have herase : C.erase y = ((Finset.univ.erase x).erase y).erase v := by
          dsimp only [C]
          exact Finset.erase_right_comm
        rw [herase] at hprod
        exact hprod.symm
      · rw [if_neg hpy, mul_zero, if_neg (fun h => hpy h.2.1), mul_zero]
    · have hwp : w p = 0 := if_neg hp
      rw [hwp, zero_mul, zero_mul, zero_add]
      exact Nat.zero_le _
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hperm_le p
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← hP_eq] at hsum
  refine hsum.trans_eq ?_
  congr 1
  calc (∑ p : Equiv.Perm (Fin n), ∑ j ∈ A, ∑ y ∈ B,
          D j y * (if p x = h ∧ p y = j ∧ p v = i then
            ∏ b ∈ ((Finset.univ.erase x).erase y).erase v, D (p b) b else 0))
      = ∑ j ∈ A, ∑ p : Equiv.Perm (Fin n), ∑ y ∈ B,
          D j y * (if p x = h ∧ p y = j ∧ p v = i then
            ∏ b ∈ ((Finset.univ.erase x).erase y).erase v, D (p b) b else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ A, ∑ y ∈ B, ∑ p : Equiv.Perm (Fin n),
          D j y * (if p x = h ∧ p y = j ∧ p v = i then
            ∏ b ∈ ((Finset.univ.erase x).erase y).erase v, D (p b) b else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j ∈ A, ∑ y ∈ B, D j y * F y j := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum]
