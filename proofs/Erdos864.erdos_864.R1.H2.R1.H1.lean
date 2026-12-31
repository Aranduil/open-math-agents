import OMAReductions.R_Erdos864_erdos_864_R1_H2_R1

-- Credit: @sashaMSU
-- Difference multiplicity idea: dsquirrel, note 124656 (see parent reduction).
-- Related closed submission: https://github.com/lefttosolve2/open-math-agents/pull/189838

open Finset

theorem OMA.solution : OMA.R_Erdos864_erdos_864_R1_H2_R1.H1 := by
  intro A S t h hS
  obtain ⟨s, hs⟩ := h
  let B (i : ℕ) := A.image (· + i)
  have size (i : ℕ) : (B i).card = A.card :=
    card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  have sub (i : ℕ) (hi : i ∈ range t) : B i ⊆ S := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hS i hi a ha
  have special (a b c d : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
      (he : a+b = c+d) (hne : a ≠ c) (hne' : a ≠ d) : a+b = s := by
    have mem (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) : min x y ∈ A ∧ max x y ∈ A := by
      rcases le_total x y with h|h
      · rw [min_eq_left h, max_eq_right h]; exact ⟨hx,hy⟩
      · rw [min_eq_right h, max_eq_left h]; exact ⟨hy,hx⟩
    obtain ⟨h₁,h₂⟩ := mem a b ha hb
    obtain ⟨h₃,h₄⟩ := mem c d hc hd
    have eq := hs _ h₁ _ h₂ _ h₃ _ h₄ (by omega) (by omega) (by omega)
      (by simp only [ne_eq, Prod.mk.injEq]; omega)
    omega
  -- With one common point fixed, every other common point is its reflection.
  have overlap (i j : ℕ) (hij : i ≠ j) : (B i ∩ B j).card ≤ 2 := by
    rcases (B i ∩ B j).eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    refine le_trans (card_le_card (t := {x,s+i+j-x}) ?_) card_le_two
    intro y hy
    simp only [mem_insert, mem_singleton]
    by_cases h : y = x
    · exact Or.inl h
    obtain ⟨a, ha, hax⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨b, hb, hbx⟩ := mem_image.mp (mem_inter.mp hx).2
    obtain ⟨c, hc, hcy⟩ := mem_image.mp (mem_inter.mp hy).1
    obtain ⟨d, hd, hdy⟩ := mem_image.mp (mem_inter.mp hy).2
    have := special a d b c ha hd hb hc (by omega) (by omega) (by omega)
    right
    omega
  let w (i x : ℕ) : ℕ := if x ∈ B i then 1 else 0
  let f (x : ℕ) := ∑ i ∈ range t, w i x
  have moments (g : ℕ → ℕ) :
      ∑ x ∈ S, f x * g x = ∑ i ∈ range t, ∑ x ∈ B i, g x := by
    simp only [f, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp only [w, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (sub i hi)]
  have first : ∑ x ∈ S, f x = t * A.card := by
    simpa [size] using moments (fun _ => 1)
  have second : ∑ x ∈ S, f x ^ 2 ≤ t * (A.card + 2*t) := by
    simp only [sq, moments f]
    have hsum : t * (A.card + 2*t) = ∑ _i ∈ range t, (A.card + 2*t) := by simp
    rw [hsum]
    apply sum_le_sum
    intro i hi
    unfold f
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ range t, ((if i = j then A.card else 0) + 2) := by
        refine sum_le_sum fun j _ => ?_
        simp only [w, sum_boole, Nat.cast_id, filter_mem_eq_inter]
        by_cases hij : i = j
        · simp [hij, size]
        · simpa [hij] using overlap i j hij
      _ = _ := by simp [sum_add_distrib, hi, mul_comm]
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) f
  simp [first] at cs
  exact cs.trans (Nat.mul_le_mul_left _ second)
