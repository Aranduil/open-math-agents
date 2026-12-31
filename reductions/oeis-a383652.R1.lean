import OMAStatements.S_oeis_a383652

/-!
Source: https://oeis.org/A383652
Credit: Sudharsan Rajendiran

For the two normalized gaps, enclose the product region by vertical
rectangles. Independence supplies their finite-dimensional masses. The
missed mass of the lower rectangles and the excess of the upper bound
are controlled by the same exponential tail and a telescoping mesh bound.
-/

namespace OMA.R_oeis_a383652_R1

open Filter Finset OMA.S_oeis_a383652
open scoped Topology

private theorem normalized_region (p : ℕ) :
    InSeq p ↔ p.Prime ∧ 3 ≤ p ∧
      ((p - Nat.nth Nat.Prime (Nat.primeCounting p - 2) : ℕ) : ℝ) / Real.log p *
        (((Nat.nth Nat.Prime (Nat.primeCounting p) - p : ℕ) : ℝ) / Real.log p) < 1 := by
  have check (i : ℕ) (hi : 1 ≤ i) (hp : p = Nat.nth Nat.Prime i) :
      ((((Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1)) *
        (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i) : ℕ) : ℝ) < Real.log p ^ 2) ↔
      ((p - Nat.nth Nat.Prime (Nat.primeCounting p - 2) : ℕ) : ℝ) / Real.log p *
        (((Nat.nth Nat.Prime (Nat.primeCounting p) - p : ℕ) : ℝ) / Real.log p) < 1 := by
    have hpc : Nat.primeCounting p = i + 1 := by
      rw [hp]
      exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime i
    have hp₃ : 3 ≤ p := by rw [hp]; have := Nat.add_two_le_nth_prime i; omega
    have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
    rw [hpc, show i + 1 - 2 = i - 1 by omega, ← hp, Nat.cast_mul, div_mul_div_comm,
      div_lt_iff₀ (mul_pos hlog hlog), one_mul, pow_two]
  constructor
  · rintro ⟨i, hi, hp, h⟩
    refine ⟨hp ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i, ?_, (check i hi hp).1 h⟩
    rw [hp]
    have := Nat.add_two_le_nth_prime i
    omega
  · rintro ⟨hp, hp₃, h⟩
    have hidx := Nat.nth_count hp
    have hi : 1 ≤ Nat.count Nat.Prime p := by
      by_contra! hbad
      rw [show Nat.count Nat.Prime p = 0 by omega, Nat.nth_prime_zero_eq_two] at hidx
      omega
    exact ⟨_, hi, hidx.symm, (check _ hi hidx.symm).2 h⟩

private theorem column_count_le (N m : ℕ) (hm : 0 < m) (X Y : ℕ → ℝ)
    (D : ℕ → ℝ → Prop) (P : ℕ → Prop)
    (hsub : ∀ k p, k < m * m → p.Prime → 3 ≤ p →
      (k : ℝ) / m ≤ X p → X p < ((k : ℝ) + 1) / m → D k (Y p) → P p) :
    open Classical in
    (∑ k ∈ range (m * m), ((range (N + 1)).filter (fun p =>
      p.Prime ∧ 3 ≤ p ∧ (k : ℝ) / m ≤ X p ∧ X p < ((k : ℝ) + 1) / m ∧ D k (Y p))).card) ≤
      ((range (N + 1)).filter P).card := by
  classical
  let C := fun k : ℕ => (range (N + 1)).filter (fun p =>
      p.Prime ∧ 3 ≤ p ∧ (k : ℝ) / m ≤ X p ∧ X p < ((k : ℝ) + 1) / m ∧ D k (Y p))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hdis : (range (m * m) : Set ℕ).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply disjoint_left.2
    intro p hp hq
    have hi := (mem_filter.1 hp).2.2.2
    have hj := (mem_filter.1 hq).2.2.2
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
      exact (not_lt_of_ge (hj.1.trans' (div_le_div_of_nonneg_right h' hm'.le))) hi.2.1
    · have h' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
      exact (not_lt_of_ge (hi.1.trans' (div_le_div_of_nonneg_right h' hm'.le))) hj.2.1
  change ∑ k ∈ range (m * m), (C k).card ≤ _
  rw [← card_biUnion hdis]
  apply card_le_card
  intro p hp
  obtain ⟨k, hk, hpk⟩ := mem_biUnion.1 hp
  obtain ⟨hN, hp', hp₃, hlo, hhi, hd⟩ := mem_filter.1 hpk
  exact mem_filter.2 ⟨hN, hsub k p (mem_range.1 hk) hp' hp₃ hlo hhi hd⟩

private theorem mesh_error (m : ℕ) (hm : 0 < m) :
    let w := fun k : ℕ => Real.exp (-(k : ℝ) / m) - Real.exp (-((k : ℝ) + 1) / m)
    let v := fun k : ℕ => if k = 0 then 0 else Real.exp (-(m : ℝ) / k)
    1 - (∑ k ∈ range (m * m), w k * v k) ≤
      (∑ k ∈ range (m * m), w k * (1 - v (k + 1))) + (Real.exp (-(m : ℝ)) + 1 / m) := by
  intro w v
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hv : Monotone v := by
    intro i j hij
    by_cases hi : i = 0
    · rw [show v i = 0 by simp [v, hi]]
      dsimp only [v]
      split <;> positivity
    · have hj : j ≠ 0 := by omega
      simp only [v, if_neg hi, if_neg hj, Real.exp_le_exp, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hm'.le (by exact_mod_cast Nat.pos_of_ne_zero hi) (by exact_mod_cast hij)
  have hw (k : ℕ) : w k ≤ 1 / (m : ℝ) := by
    change Real.exp (-(k : ℝ) / m) - Real.exp (-((k : ℝ) + 1) / m) ≤ _
    rw [show -((k : ℝ) + 1) / m = -(k : ℝ) / m + -(1 / m) by ring, Real.exp_add, ← mul_one_sub]
    have he : Real.exp (-(k : ℝ) / m) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hm'.le)
    have h₀ : 0 ≤ 1 - Real.exp (-(1 / (m : ℝ))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity)))
    have h₁ := Real.add_one_le_exp (-(1 / (m : ℝ)))
    calc
      _ ≤ 1 * (1 - Real.exp (-(1 / (m : ℝ)))) := mul_le_mul_of_nonneg_right he h₀
      _ ≤ _ := by linarith
  have hsum : (∑ k ∈ range (m * m), w k) = 1 - Real.exp (-(m : ℝ)) := by
    change (∑ k ∈ range (m * m), (Real.exp (-(k : ℝ) / m) - Real.exp (-((k : ℝ) + 1) / m))) = _
    simp_rw [← Nat.cast_succ]
    rw [Finset.sum_range_sub']
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, Nat.cast_mul]
    rw [show -((m : ℝ) * m) / m = -(m : ℝ) by field_simp]
  have hvariation : (∑ k ∈ range (m * m), (v (k + 1) - v k)) ≤ 1 := by
    rw [Finset.sum_range_sub]
    simp only [v, if_pos rfl, sub_zero]
    split
    · norm_num
    · exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm'.le) (Nat.cast_nonneg _))
  have herror : (∑ k ∈ range (m * m), w k * (v (k + 1) - v k)) ≤ 1 / (m : ℝ) := by
    calc
      _ ≤ ∑ k ∈ range (m * m), (1 / (m : ℝ)) * (v (k + 1) - v k) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hw k) (sub_nonneg.mpr (hv (by omega)))
      _ ≤ 1 / (m : ℝ) := by rw [← mul_sum]; simpa using mul_le_mul_of_nonneg_left hvariation (by positivity : 0 ≤ 1 / (m : ℝ))
  simp only [mul_sub, mul_one, sum_sub_distrib] at herror ⊢
  linarith

private theorem nth_density (S : ℕ → Prop) [DecidablePred S] {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun x : ℕ => (Nat.count S (x + 1) : ℝ) / Nat.primeCounting x) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n : ℝ) / Nat.primeCounting (Nat.nth S (n - 1))) atTop (𝓝 d) := by
  have hInf : {p | S p}.Infinite := by
    intro hfin
    have hup := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (hfin.toFinset.card : ℝ)).comp
      Nat.tendsto_primeCounting
    have hu (x : ℕ) : (Nat.count S (x + 1) : ℝ) / Nat.primeCounting x ≤
        (hfin.toFinset.card : ℝ) / Nat.primeCounting x :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hfin (x + 1)) (Nat.cast_nonneg _)
    exact (not_le_of_gt hd) (le_of_tendsto_of_tendsto' h hup hu)
  have ha : Tendsto (fun n : ℕ => Nat.nth S (n - 1)) atTop atTop :=
    (Nat.nth_strictMono hInf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  refine (h.comp ha).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  dsimp only [Function.comp_apply]
  rw [Nat.count_nth_succ_of_infinite hInf, Nat.sub_add_cancel hn]

/-- On each fixed rectangle, the normalized preceding and following gaps
have the frequency of independent exponential variables of mean one. -/
def H1 : Prop :=
  open Classical in
  let X := fun p : ℕ => ((p - Nat.nth Nat.Prime (Nat.primeCounting p - 2) : ℕ) : ℝ) / Real.log p
  let Y := fun p : ℕ => ((Nat.nth Nat.Prime (Nat.primeCounting p) - p : ℕ) : ℝ) / Real.log p
  ∀ l u t : ℝ, 0 ≤ l → l ≤ u → 0 ≤ t → ∀ b : Bool,
    Tendsto (fun N : ℕ =>
      (((range (N + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ l ≤ X p ∧ X p < u ∧
        (if b then Y p < t else t ≤ Y p))).card : ℝ) / Nat.primeCounting N)
      atTop (𝓝 ((Real.exp (-l) - Real.exp (-u)) * (if b then 1 - Real.exp (-t) else Real.exp (-t))))

/-- Numerical certification of the limiting lower Riemann sums for the
product of two independent exponential variables. -/
def H2 : Prop := ∃ c : ℝ, 0.720268 ≤ c ∧ c < 0.720269 ∧
  Tendsto (fun m : ℕ => ∑ k ∈ range (m * m),
    (Real.exp (-(k : ℝ) / m) - Real.exp (-((k : ℝ) + 1) / m)) *
      (1 - Real.exp (-(m : ℝ) / ((k : ℝ) + 1)))) atTop (𝓝 c)

open Classical in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383652.main := by
  intro hrect ⟨c, hc, hc', hlower⟩
  refine ⟨c, hc, hc', nth_density InSeq (lt_of_lt_of_le (by norm_num) hc) ?_⟩
  let X := fun p : ℕ => ((p - Nat.nth Nat.Prime (Nat.primeCounting p - 2) : ℕ) : ℝ) / Real.log p
  let Y := fun p : ℕ => ((Nat.nth Nat.Prime (Nat.primeCounting p) - p : ℕ) : ℝ) / Real.log p
  let w := fun (m k : ℕ) => Real.exp (-(k : ℝ) / m) - Real.exp (-((k : ℝ) + 1) / m)
  let v := fun (m k : ℕ) => if k = 0 then 0 else Real.exp (-(m : ℝ) / k)
  let L := fun m : ℕ => ∑ k ∈ range (m * m), w m k * (1 - v m (k + 1))
  let U := fun m : ℕ => 1 - ∑ k ∈ range (m * m), w m k * v m k
  let freq := fun (m : ℕ) (D : ℕ → ℝ → Prop) (N : ℕ) =>
    ∑ k ∈ range (m * m), (((range (N + 1)).filter (fun p =>
      p.Prime ∧ 3 ≤ p ∧ (k : ℝ) / m ≤ X p ∧ X p < ((k : ℝ) + 1) / m ∧ D k (Y p))).card : ℝ) /
      Nat.primeCounting N
  let low := fun (m k : ℕ) (y : ℝ) => y < (m : ℝ) / ((k : ℝ) + 1)
  let high := fun (m k : ℕ) (y : ℝ) => k ≠ 0 ∧ (m : ℝ) / k ≤ y
  have hL : Tendsto L atTop (𝓝 c) := by simpa [L, w, v, Nat.cast_succ] using hlower
  have hnorm (p : ℕ) : InSeq p ↔ p.Prime ∧ 3 ≤ p ∧ X p * Y p < 1 := by
    exact normalized_region p
  have hlow (m : ℕ) (hm : 0 < m) : Tendsto (freq m (low m)) atTop (𝓝 (L m)) := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    apply tendsto_finsetSum
    intro k _
    have hle : (k : ℝ) / m ≤ ((k : ℝ) + 1) / m := by gcongr; linarith
    have h := hrect ((k : ℝ) / m) (((k : ℝ) + 1) / m) ((m : ℝ) / ((k : ℝ) + 1))
      (by positivity) hle (by positivity) true
    simpa only [low, X, Y, w, v, neg_div, Nat.cast_succ, Nat.succ_ne_zero, if_false, if_true] using h
  have hhigh (m : ℕ) (hm : 0 < m) :
      Tendsto (fun N => 1 - freq m (high m) N) atTop (𝓝 (U m)) := by
    apply Tendsto.const_sub
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    apply tendsto_finsetSum
    intro k _
    by_cases hk : k = 0
    · subst k
      simp [high, v]
    · have hle : (k : ℝ) / m ≤ ((k : ℝ) + 1) / m := by gcongr; linarith
      have h := hrect ((k : ℝ) / m) (((k : ℝ) + 1) / m) ((m : ℝ) / k)
        (by positivity) hle (by positivity) false
      have hkn : (k ≠ 0) = True := propext (iff_true_intro hk)
      simpa only [high, X, Y, w, v, if_neg hk, hkn, true_and, neg_div, Bool.false_eq_true, if_false] using h
  have hboundL (m : ℕ) (hm : 0 < m) (N : ℕ) :
      freq m (low m) N ≤ (Nat.count InSeq (N + 1) : ℝ) / Nat.primeCounting N := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [freq, ← sum_div, ← Nat.cast_sum, Nat.count_eq_card_filter_range]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast column_count_le N m hm X Y (low m) InSeq (by
      intro k p _ hp hp₃ hxl hxu hy
      change Y p < (m : ℝ) / ((k : ℝ) + 1) at hy
      have hx₀ : 0 ≤ X p := (by positivity : 0 ≤ (k : ℝ) / m).trans hxl
      have ht : 0 < (m : ℝ) / ((k : ℝ) + 1) := by positivity
      have hidentity : (((k : ℝ) + 1) / m) * ((m : ℝ) / ((k : ℝ) + 1)) = 1 := by field_simp
      apply (hnorm p).2
      refine ⟨hp, hp₃, ?_⟩
      calc
        X p * Y p ≤ X p * ((m : ℝ) / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hy.le hx₀
        _ < (((k : ℝ) + 1) / m) * ((m : ℝ) / ((k : ℝ) + 1)) := mul_lt_mul_of_pos_right hxu ht
        _ = 1 := hidentity)
  have hboundU (m : ℕ) (hm : 0 < m) (N : ℕ) :
      (Nat.count InSeq (N + 1) : ℝ) / Nat.primeCounting N ≤ 1 - freq m (high m) N := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    let P := fun p : ℕ => p.Prime ∧ ¬ InSeq p
    have hcol := column_count_le N m hm X Y (high m) P (by
      intro k p _ hp _ hxl _ hy
      obtain ⟨hk, hy⟩ := hy
      have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have ht : 0 ≤ (m : ℝ) / k := by positivity
      have hx₀ : 0 ≤ X p := (by positivity : 0 ≤ (k : ℝ) / m).trans hxl
      have hidentity : ((k : ℝ) / m) * ((m : ℝ) / k) = 1 := by field_simp
      refine ⟨hp, fun h => (not_lt_of_ge ?_) ((hnorm p).1 h).2.2⟩
      rw [← hidentity]
      exact (mul_le_mul_of_nonneg_right hxl ht).trans (mul_le_mul_of_nonneg_left hy hx₀))
    have hpCount : Nat.count P (N + 1) + Nat.count InSeq (N + 1) = Nat.primeCounting N := by
      rw [show Nat.primeCounting N = Nat.count Nat.Prime (N + 1) from rfl]
      simp only [Nat.count_eq_card_filter_range]
      rw [← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [mem_union, mem_filter, P]
        constructor
        · rintro (⟨hr, hp, _⟩ | ⟨hr, hs⟩)
          · exact ⟨hr, hp⟩
          · exact ⟨hr, ((hnorm p).1 hs).1⟩
        · rintro ⟨hr, hp⟩
          by_cases hs : InSeq p
          · exact Or.inr ⟨hr, hs⟩
          · exact Or.inl ⟨hr, hp, hs⟩
      · exact disjoint_left.2 fun p hp hs => (mem_filter.1 hp).2.2 (mem_filter.1 hs).2
    have hfreq : freq m (high m) N ≤ (Nat.count P (N + 1) : ℝ) / Nat.primeCounting N := by
      simp only [freq, ← sum_div, ← Nat.cast_sum, Nat.count_eq_card_filter_range]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (show _ ≤ ((range (N + 1)).filter P).card from
        hcol.trans_eq (congrArg Finset.card (Finset.filter_congr_decidable _ P (Classical.decPred P))))
    have htot : ((Nat.count P (N + 1) : ℝ) + Nat.count InSeq (N + 1)) / Nat.primeCounting N ≤ 1 := by
      rw [← Nat.cast_add, hpCount]
      by_cases hn : (Nat.primeCounting N : ℝ) = 0 <;> simp [hn]
    rw [add_div] at htot
    linarith only [htot, hfreq]
  have herr : Tendsto (fun m : ℕ => Real.exp (-(m : ℝ)) + 1 / (m : ℝ)) atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [add_zero, Function.comp_apply] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcast).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hb := hL.add herr
  rw [add_zero] at hb
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨m, hbm, hm⟩ := ((hL.eventually (lt_mem_nhds hb)).and (eventually_gt_atTop (0 : ℕ))).exists
    exact ((hlow m hm).eventually (lt_mem_nhds hbm)).mono fun N h => h.trans_le (hboundL m hm N)
  · intro b hcb
    obtain ⟨m, hmb, hm⟩ := ((hb.eventually (gt_mem_nhds hcb)).and (eventually_gt_atTop (0 : ℕ))).exists
    have hu : U m < b := (mesh_error m hm).trans_lt hmb
    exact ((hhigh m hm).eventually (gt_mem_nhds hu)).mono fun N h => (hboundU m hm N).trans_lt h

end OMA.R_oeis_a383652_R1
