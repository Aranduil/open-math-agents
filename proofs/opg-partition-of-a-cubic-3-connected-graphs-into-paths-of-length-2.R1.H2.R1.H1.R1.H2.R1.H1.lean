import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @GusEllerm

/-
Proof of `opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R1.H2.R1.H1.R1.H2.R1.H1`:
Expand the character sum over `z = (d, T) ∈ Fintype.piFinset N ×ˢ B.powersetCard s`, exchange
summation with `c : A → ZMod 3`, factor across `j : A`, and evaluate each factor via `ZMod 3`
additive character orthogonality (`3` when congruent mod `3`, `0` otherwise).
-/

namespace OpgCubicPath2H2R1H1Proof

open Finset

private lemma sum_addChar_zmod3_eq_zero (χ : AddChar (ZMod 3) ℂ) (hχ : Function.Injective χ) :
    ∑ x : ZMod 3, χ x = 0 := by
  have hshift : χ 1 * ∑ x : ZMod 3, χ x = ∑ x : ZMod 3, χ x := by
    rw [Finset.mul_sum]
    have heq : (∑ x : ZMod 3, χ 1 * χ x) = ∑ x : ZMod 3, χ (1 + x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (AddChar.map_add_eq_mul χ 1 x).symm
    rw [heq]
    exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod 3)) (fun x => χ x)
  have hne : χ 1 ≠ 1 := by
    intro h1
    have h0 : χ 1 = χ 0 := by rw [h1, AddChar.map_zero_eq_one]
    have : (1 : ZMod 3) = 0 := hχ h0
    exact one_ne_zero this
  have hmul : (χ 1 - 1) * ∑ x : ZMod 3, χ x = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma sum_addChar_zmod3_mul (χ : AddChar (ZMod 3) ℂ) (hχ : Function.Injective χ)
    (u : ZMod 3) :
    ∑ x : ZMod 3, χ (u * x) = if u = 0 then (3 : ℂ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [zero_mul, AddChar.map_zero_eq_one, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  · rw [if_neg hu]
    have heq : (∑ x : ZMod 3, χ (u * x)) = ∑ y : ZMod 3, χ y :=
      Equiv.sum_comp (Equiv.mulLeft₀ u hu) (fun y => χ y)
    rw [heq]
    exact sum_addChar_zmod3_eq_zero χ hχ

private lemma prod_addChar_apply {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (χ : AddChar (ZMod 3) ℂ) (c : A → ZMod 3) (d : V → A) :
    (∏ i : V, χ (c (d i))) =
      ∏ j : A, χ (((univ.filter fun i : V => d i = j).card : ZMod 3) * c j) := by
  have hpart : (∏ i : V, χ (c (d i))) =
      ∏ j : A, ∏ i ∈ univ.filter (fun i : V => d i = j), χ (c (d i)) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := d) (t := (univ : Finset A))
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hconst : (∏ i ∈ univ.filter (fun i : V => d i = j), χ (c (d i))) =
      ∏ _i ∈ univ.filter (fun i : V => d i = j), χ (c j) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.prod_const, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

private lemma prod_addChar_neg_mem {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (χ : AddChar (ZMod 3) ℂ) (c : A → ZMod 3)
    (N : V → Finset A) (T : Finset V) :
    (∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) =
      ∏ j : A, χ (-(((T.filter fun i : V => j ∈ N i).card : ZMod 3) * c j)) := by
  have hswap : (∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) =
      ∏ i ∈ T, ∏ j : A, if j ∈ N i then χ (-c j) else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  rw [hswap, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  congr 1
  ring

end OpgCubicPath2H2R1H1Proof

open Finset OpgCubicPath2H2R1H1Proof

theorem OMA.solution :
    OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V A _ _ _ _ N B s χ hχ
  have hexpand :
      (∑ c : A → ZMod 3, (∏ i : V, ∑ j ∈ N i, χ (c j)) *
        ∑ T ∈ B.powersetCard s, ∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) =
      ∑ z ∈ Fintype.piFinset N ×ˢ B.powersetCard s,
        ∏ j : A, ∑ x : ZMod 3,
          χ ((((univ.filter fun i : V => z.1 i = j).card : ZMod 3) -
            ((z.2.filter fun i : V => j ∈ N i).card : ZMod 3)) * x) := by
    have h1 : ∀ c : A → ZMod 3,
        (∏ i : V, ∑ j ∈ N i, χ (c j)) *
          (∑ T ∈ B.powersetCard s, ∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) =
        ∑ z ∈ Fintype.piFinset N ×ˢ B.powersetCard s,
          (∏ i : V, χ (c (z.1 i))) * (∏ i ∈ z.2, ∏ j ∈ N i, χ (-c j)) := by
      intro c
      rw [Finset.prod_univ_sum, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hinner : ∀ c : A → ZMod 3,
        (∏ i : V, χ (c (z.1 i))) * (∏ i ∈ z.2, ∏ j ∈ N i, χ (-c j)) =
        ∏ j : A,
          χ ((((univ.filter fun i : V => z.1 i = j).card : ZMod 3) -
            ((z.2.filter fun i : V => j ∈ N i).card : ZMod 3)) * c j) := by
      intro c
      rw [prod_addChar_apply, prod_addChar_neg_mem, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hinner]
    rw [Fintype.prod_sum]
  rw [hexpand]
  have hterm : ∀ z ∈ Fintype.piFinset N ×ˢ B.powersetCard s,
      (∏ j : A, ∑ x : ZMod 3,
        χ ((((univ.filter fun i : V => z.1 i = j).card : ZMod 3) -
          ((z.2.filter fun i : V => j ∈ N i).card : ZMod 3)) * x)) =
      if (∀ j : A, (univ.filter fun i : V => z.1 i = j).card % 3 =
        (z.2.filter fun i : V => j ∈ N i).card % 3) then (3 : ℂ) ^ Fintype.card A else 0 := by
    intro z _
    simp_rw [sum_addChar_zmod3_mul χ hχ]
    by_cases hall : ∀ j : A, (univ.filter fun i : V => z.1 i = j).card % 3 =
        (z.2.filter fun i : V => j ∈ N i).card % 3
    · rw [if_pos hall]
      have hsub0 : ∀ j : A,
          (((univ.filter fun i : V => z.1 i = j).card : ZMod 3) -
            ((z.2.filter fun i : V => j ∈ N i).card : ZMod 3)) = 0 := fun j =>
        sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff' _ _ 3).mpr (hall j))
      simp only [hsub0, ↓reduceIte, Finset.prod_const, Finset.card_univ]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hne0 :
          (((univ.filter fun i : V => z.1 i = j).card : ZMod 3) -
            ((z.2.filter fun i : V => j ∈ N i).card : ZMod 3)) ≠ 0 := by
        intro h0
        exact hj ((ZMod.natCast_eq_natCast_iff' _ _ 3).mp (sub_eq_zero.mp h0))
      rw [if_neg hne0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_comm]
