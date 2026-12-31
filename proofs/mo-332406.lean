import OMAStatements.S_mo_332406

/-!
# Proof of MathOverflow 332406

Take both polytopes to be the standard cross-polytope `conv {±eᵢ}` (the `ℓ¹` unit ball in `ℝⁿ`).
Every vertex `±eᵢ` is an extreme point of both polytopes, so `conv(E)` equals the `ℓ¹` unit ball.
For each sign vector `s ∈ {±1}ⁿ`, by finiteness of the half-space list, some inequality
`aⱼ x ≤ bⱼ` is violated at `(1/n + 1/(m+1)) s` for infinitely many `m`, which forces `bⱼ > 0`
and `sᵢ aⱼ(eᵢ) = bⱼ` for every coordinate `i`. Thus `s ↦ j(s)` is injective, so `2ⁿ ≤ k`.
-/

open Set
open scoped BigOperators

namespace OMA.P_mo_332406

private abbrev Sp (n : ℕ) := Fin n → ℝ

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma sgn_abs (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

private def vert (n : ℕ) (p : Fin n × Bool) : Sp n :=
  Pi.single p.1 (sgn p.2)

private def l1Ball (n : ℕ) : Set (Sp n) :=
  {x | ∑ i : Fin n, |x i| ≤ 1}

private lemma l1Ball_convex (n : ℕ) : Convex ℝ (l1Ball n) := by
  intro x hx y hy a b ha hb hab
  change ∑ i : Fin n, |a * x i + b * y i| ≤ 1
  calc ∑ i : Fin n, |a * x i + b * y i|
      ≤ ∑ i : Fin n, (|a * x i| + |b * y i|) :=
        Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ = a * (∑ i : Fin n, |x i|) + b * (∑ i : Fin n, |y i|) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
          simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

private lemma vert_mem_l1Ball (n : ℕ) (p : Fin n × Bool) : vert n p ∈ l1Ball n := by
  change ∑ i : Fin n, |Pi.single p.1 (sgn p.2) i| ≤ 1
  have h : (∑ i : Fin n, |Pi.single p.1 (sgn p.2) i|) = 1 := by
    rw [Finset.sum_eq_single p.1]
    · simp [sgn_abs]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  linarith

private lemma l1Ball_subset_hull (n : ℕ) (hn : 2 ≤ n) :
    l1Ball n ⊆ convexHull ℝ (Set.range (vert n)) := by
  intro x hx
  have hsum : ∑ i : Fin n, |x i| ≤ 1 := hx
  let i0 : Fin n := ⟨0, by omega⟩
  let r : ℝ := 1 - ∑ i : Fin n, |x i|
  have hr : 0 ≤ r := sub_nonneg.mpr hsum
  let w : Fin n × Bool → ℝ := fun p =>
    (if 0 ≤ x p.1 then (if p.2 then |x p.1| else 0) else (if p.2 then 0 else |x p.1|)) +
    (if p.1 = i0 then r / 2 else 0)
  have hw_nonneg : ∀ p, 0 ≤ w p := by
    intro p
    dsimp only [w]
    split_ifs <;> linarith [abs_nonneg (x p.1)]
  have hw_sum : ∑ p : Fin n × Bool, w p = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin n,
        (∑ b : Bool, w (i, b)) = |x i| + (if i = i0 then r else 0) := by
      intro i
      rw [Fintype.sum_bool]
      dsimp only [w]
      by_cases h2 : i = i0
      · subst h2; by_cases h1 : 0 ≤ x i0 <;> simp [h1] <;> ring
      · by_cases h1 : 0 ≤ x i <;> simp [h2, h1]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hite : (∑ i : Fin n, if i = i0 then r else 0) = r := by simp
    rw [hite]
    dsimp only [r]
    ring
  have hcm : Finset.univ.centerMass w (vert n) = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin n,
        (∑ b : Bool, w (i, b) * vert n (i, b) k) = if i = k then x i else 0 := by
      intro i
      rw [Fintype.sum_bool]
      dsimp only [w, vert, sgn]
      by_cases hik : i = k
      · subst hik
        by_cases hx0 : 0 ≤ x i
        · simp [hx0, abs_of_nonneg hx0]
        · have hlt : x i < 0 := lt_of_not_ge hx0
          simp [hx0, abs_of_neg hlt]
      · simp [hik]
    simp_rw [hinner]
    simp
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull _ (fun p _ => hw_nonneg p) (by linarith)
    (fun p _ => ⟨p, rfl⟩)

private lemma hull_eq_l1Ball (n : ℕ) (hn : 2 ≤ n) :
    convexHull ℝ (Set.range (vert n)) = l1Ball n := by
  apply Set.Subset.antisymm
  · exact convexHull_min (by rintro _ ⟨p, rfl⟩; exact vert_mem_l1Ball n p) (l1Ball_convex n)
  · exact l1Ball_subset_hull n hn

private lemma vert_extreme (n : ℕ) (p : Fin n × Bool) :
    vert n p ∈ (l1Ball n).extremePoints ℝ := by
  refine ⟨vert_mem_l1Ball n p, ?_⟩
  intro x hx y hy hseg
  rw [openSegment_eq_image'] at hseg
  obtain ⟨t, ⟨ht0, ht1⟩, hxy⟩ := hseg
  change x + t • (y - x) = vert n p at hxy
  have heq : (1 - t) • x + t • y = vert n p := by
    calc (1 - t) • x + t • y = x + t • (y - x) := by ext i; simp; ring
      _ = vert n p := hxy
  have hxsum_le : ∑ i : Fin n, |x i| ≤ 1 := hx
  have hysum_le : ∑ i : Fin n, |y i| ≤ 1 := hy
  have h1 : (1 - t) * (sgn p.2 * x p.1) + t * (sgn p.2 * y p.1) = 1 := by
    have hk := congrFun heq p.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vert, Pi.single_eq_same] at hk
    calc (1 - t) * (sgn p.2 * x p.1) + t * (sgn p.2 * y p.1)
        = sgn p.2 * ((1 - t) * x p.1 + t * y p.1) := by ring
      _ = sgn p.2 * sgn p.2 := by rw [hk]
      _ = 1 := sgn_mul_self p.2
  have hx_le : sgn p.2 * x p.1 ≤ ∑ i : Fin n, |x i| := by
    calc sgn p.2 * x p.1 ≤ |sgn p.2 * x p.1| := le_abs_self _
      _ = |x p.1| := by rw [abs_mul, sgn_abs, one_mul]
      _ ≤ ∑ i : Fin n, |x i| :=
          Finset.single_le_sum (f := fun i : Fin n => |x i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ p.1)
  have hy_le : sgn p.2 * y p.1 ≤ ∑ i : Fin n, |y i| := by
    calc sgn p.2 * y p.1 ≤ |sgn p.2 * y p.1| := le_abs_self _
      _ = |y p.1| := by rw [abs_mul, sgn_abs, one_mul]
      _ ≤ ∑ i : Fin n, |y i| :=
          Finset.single_le_sum (f := fun i : Fin n => |y i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ p.1)
  have hxp : sgn p.2 * x p.1 = 1 := by
    nlinarith [hxsum_le, hysum_le, hx_le, hy_le]
  have hxsum : ∑ i : Fin n, |x i| = 1 := by linarith
  have hxabs : |x p.1| = 1 := by
    have := congrArg abs hxp
    rwa [abs_mul, sgn_abs, one_mul, abs_one] at this
  ext i
  by_cases hi : i = p.1
  · subst hi
    simp only [vert, Pi.single_eq_same]
    calc x p.1 = (sgn p.2 * sgn p.2) * x p.1 := by rw [sgn_mul_self, one_mul]
      _ = sgn p.2 * (sgn p.2 * x p.1) := by ring
      _ = sgn p.2 := by rw [hxp, mul_one]
  · simp only [vert, Pi.single_eq_of_ne hi]
    have hrest : |x p.1| + |x i| ≤ ∑ j : Fin n, |x j| := by
      have hsub : ({p.1, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      calc |x p.1| + |x i| = ∑ j ∈ ({p.1, i} : Finset (Fin n)), |x j| := by
            rw [Finset.sum_pair (Ne.symm hi)]
        _ ≤ ∑ j : Fin n, |x j| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    have h0 : |x i| = 0 := by linarith [abs_nonneg (x i)]
    exact abs_eq_zero.mp h0

private lemma extreme_card_lower (n : ℕ) (hn : 2 ≤ n)
    (k : ℕ) (a : Fin k → Sp n →ₗ[ℝ] ℝ) (b : Fin k → ℝ)
    (hrep : l1Ball n = {x | ∀ j, a j x ≤ b j}) : 2 ^ n ≤ k := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmem_ball : ∀ s : Fin n → Bool, (fun i => sgn (s i) / (n : ℝ)) ∈ l1Ball n := by
    intro s
    change ∑ i : Fin n, |sgn (s i) / (n : ℝ)| ≤ 1
    have h1 : ∀ i : Fin n, |sgn (s i) / (n : ℝ)| = 1 / (n : ℝ) := by
      intro i; rw [abs_div, sgn_abs, abs_of_pos hn_pos]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div_cancel hn_pos.ne']
  have hex_j : ∀ s : Fin n → Bool, ∃ j : Fin k,
      0 < b j ∧ ∀ i : Fin n, sgn (s i) * a j (Pi.single i 1) = b j := by
    intro s
    let svec : Sp n := fun i => sgn (s i)
    have hviol : ∀ m : ℕ, ∃ j : Fin k,
        b j < ((1 : ℝ) / n + 1 / (m + 1 : ℝ)) * a j svec := by
      intro m
      let t : ℝ := 1 / (n : ℝ) + 1 / (m + 1 : ℝ)
      have ht_pos : 0 < t := by positivity
      have hnot : t • svec ∉ l1Ball n := by
        intro hmem
        change ∑ i : Fin n, |t * sgn (s i)| ≤ 1 at hmem
        have h1 : ∀ i : Fin n, |t * sgn (s i)| = t := by
          intro i; rw [abs_mul, abs_of_pos ht_pos, sgn_abs, mul_one]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmem
        have hgt : 1 < (n : ℝ) * t := by
          dsimp only [t]
          rw [mul_add, mul_one_div_cancel hn_pos.ne']
          have hp : 0 < (n : ℝ) * (1 / (m + 1 : ℝ)) := by positivity
          linarith
        linarith
      rw [hrep] at hnot
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hnot
      obtain ⟨j, hj⟩ := hnot
      refine ⟨j, ?_⟩
      simpa [t, map_smul, smul_eq_mul] using hj
    choose f hf using hviol
    have hinf : ∃ j : Fin k, Set.Infinite (f ⁻¹' {j}) := by
      by_contra hall
      simp only [not_exists, Set.not_infinite] at hall
      have hfin : (Set.univ : Set ℕ).Finite := by
        have : (Set.univ : Set ℕ) = ⋃ j : Fin k, f ⁻¹' {j} := by ext m; simp
        rw [this]
        exact Set.finite_iUnion hall
      exact Set.infinite_univ hfin
    obtain ⟨j, hj_inf⟩ := hinf
    have hzero_mem : (0 : Sp n) ∈ l1Ball n := by
      change ∑ i : Fin n, |(0 : ℝ)| ≤ 1; simp
    have hb_nonneg : 0 ≤ b j := by
      rw [hrep] at hzero_mem
      have := hzero_mem j
      simpa using this
    have hlow : b j ≤ (1 / (n : ℝ)) * a j svec := by
      by_contra hlt
      push Not at hlt
      have hgap : 0 < b j - (1 / (n : ℝ)) * a j svec := sub_pos.mpr hlt
      obtain ⟨M, hM⟩ := exists_nat_gt (a j svec / (b j - (1 / (n : ℝ)) * a j svec))
      obtain ⟨m, hm_mem, hm_gt⟩ := hj_inf.exists_gt M
      have hfm : f m = j := hm_mem
      have hstep : b j < ((1 : ℝ) / n + 1 / (m + 1 : ℝ)) * a j svec := hfm ▸ hf m
      have hmul : a j svec < (m + 1 : ℝ) * (b j - (1 / (n : ℝ)) * a j svec) := by
        have : (a j svec / (b j - (1 / (n : ℝ)) * a j svec)) < (m + 1 : ℝ) := by
          have : (M : ℝ) < m := by exact_mod_cast hm_gt
          linarith
        exact (div_lt_iff₀ hgap).mp this
      have hm1 : (0 : ℝ) < m + 1 := by positivity
      have hsmall : (1 / (m + 1 : ℝ)) * a j svec < b j - (1 / (n : ℝ)) * a j svec := by
        rw [one_div, inv_mul_lt_iff₀ hm1]
        exact hmul
      linarith
    have hup : (1 / (n : ℝ)) * a j svec ≤ b j := by
      have hm := hmem_ball s
      rw [hrep] at hm
      have hmj := hm j
      have heq : (fun i => sgn (s i) / (n : ℝ)) = (1 / (n : ℝ)) • svec := by
        ext i; dsimp only [svec]; simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, map_smul, smul_eq_mul] at hmj
      exact hmj
    have heq_b : (1 / (n : ℝ)) * a j svec = b j := le_antisymm hup hlow
    have hb_pos : 0 < b j := by
      by_contra hle
      have hb0 : b j = 0 := le_antisymm (le_of_not_gt hle) hb_nonneg
      have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      have ha0 : a j svec = 0 := by
        rw [hb0] at heq_b
        exact (mul_eq_zero.mp heq_b).resolve_left h1n_pos.ne'
      obtain ⟨m, hm_mem⟩ := hj_inf.nonempty
      have hfm : f m = j := hm_mem
      have hstep := hfm ▸ hf m
      rw [hb0, ha0, mul_zero] at hstep
      linarith
    have hcoord_le : ∀ i : Fin n, sgn (s i) * a j (Pi.single i 1) ≤ b j := by
      intro i
      have hm := vert_mem_l1Ball n (i, s i)
      rw [hrep] at hm
      have hmj := hm j
      have hveq : vert n (i, s i) = sgn (s i) • Pi.single i (1 : ℝ) := by
        ext r; dsimp only [vert]; by_cases hr : r = i <;> simp [hr, Pi.single_eq_of_ne]
      rw [hveq, map_smul, smul_eq_mul] at hmj
      exact hmj
    have hsum_eq : ∑ i : Fin n, sgn (s i) * a j (Pi.single i 1) = (n : ℝ) * b j := by
      have hsvec_eq : svec = ∑ i : Fin n, sgn (s i) • Pi.single i (1 : ℝ) := by
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, svec]
        rw [Finset.sum_eq_single r]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have : a j svec = ∑ i : Fin n, sgn (s i) * a j (Pi.single i 1) := by
        conv_lhs => rw [hsvec_eq]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul]
      rw [← this]
      have := congrArg (fun x => (n : ℝ) * x) heq_b
      rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this
      exact this
    refine ⟨j, hb_pos, ?_⟩
    intro i
    by_contra hne
    have hlt : sgn (s i) * a j (Pi.single i 1) < b j := lt_of_le_of_ne (hcoord_le i) hne
    have : ∑ r : Fin n, sgn (s r) * a j (Pi.single r 1) < ∑ _r : Fin n, b j :=
      Finset.sum_lt_sum (fun r _ => hcoord_le r) ⟨i, Finset.mem_univ i, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  choose jfun hjb hjcoord using hex_j
  have hinj : Function.Injective jfun := by
    intro s s' heq
    funext i
    by_contra hne
    have h1 := hjcoord s i
    have h2 := hjcoord s' i
    rw [heq] at h1
    have hbpos : 0 < b (jfun s') := hjb s'
    cases hs : s i <;> cases hs' : s' i <;> simp [hs, hs', sgn] at h1 h2
    · exact (hne (hs.trans hs'.symm)).elim
    · linarith
    · linarith
    · exact (hne (hs.trans hs'.symm)).elim
  have hcard := Fintype.card_le_of_injective jfun hinj
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hcard

end OMA.P_mo_332406

theorem OMA.solution : type_of% @OMA.S_mo_332406.main := by
  intro n hn
  refine ⟨OMA.P_mo_332406.vert n, OMA.P_mo_332406.vert n, ?_⟩
  dsimp only
  have hP : convexHull ℝ (Set.range (OMA.P_mo_332406.vert n)) = OMA.P_mo_332406.l1Ball n :=
    OMA.P_mo_332406.hull_eq_l1Ball n hn
  rw [hP, Set.inter_self]
  have hE_eq : convexHull ℝ ((OMA.P_mo_332406.l1Ball n).extremePoints ℝ) = OMA.P_mo_332406.l1Ball n := by
    apply Set.Subset.antisymm
    · exact convexHull_min extremePoints_subset (OMA.P_mo_332406.l1Ball_convex n)
    · conv_lhs => rw [← hP]
      refine convexHull_mono ?_
      rintro _ ⟨p, rfl⟩
      exact OMA.P_mo_332406.vert_extreme n p
  refine ⟨Set.Subset.rfl, ⟨OMA.P_mo_332406.vert n (⟨0, by omega⟩, true),
    OMA.P_mo_332406.vert_extreme n _⟩, ?_⟩
  intro k a b hrep
  rw [hE_eq] at hrep
  exact OMA.P_mo_332406.extreme_card_lower n hn k a b hrep
