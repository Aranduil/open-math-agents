import OMAStatements.S_mo_352596_c2

open OMA.S_mo_352596_c2
open Set MeasureTheory
open scoped BigOperators

private theorem quotient_constant (u v du dv : ℝ → ℝ) (D : Set ℝ)
    (hD : Convex ℝ D) (ho : IsOpen D) (hu : ∀ x ∈ D, HasDerivAt u (du x) x)
    (hv : ∀ x ∈ D, HasDerivAt v (dv x) x)
    (hn : ∀ x ∈ D, v x ≠ 0)
    (h : ∀ x ∈ D, v x * du x = u x * dv x) (z : ℝ) (hz : z ∈ D) :
    ∀ x ∈ D, u x = (u z / v z) * v x := by
  intro x hx
  have hd (y : ℝ) (hy : y ∈ D) : HasDerivAt (fun t => u t / v t) 0 y := by
    have hh := (hu y hy).fun_div (hv y hy) (hn y hy)
    rwa [mul_comm (du y), h y hy, sub_self, zero_div] at hh
  have he := hD.is_const_of_fderivWithin_eq_zero
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by simpa using (hd y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin (ho.uniqueDiffOn y hy))
    hz hx
  exact (div_eq_iff (hn x hx)).mp he.symm

private theorem hasDerivAt_uFin (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (uFin s a) (duFin s a x) x := by
  unfold uFin duFin
  apply HasDerivAt.fun_sum
  intro k hk
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (((hasDerivAt_id x).const_mul (k : ℝ)).sin.const_mul (a k))

private theorem hasDerivAt_vFin (s : Finset ℕ) (a : ℕ → ℝ)
    (hs : ∀ k ∈ s, 1 ≤ k) (x : ℝ) :
    HasDerivAt (vFin s a) (dvFin s a x) x := by
  unfold vFin dvFin
  apply HasDerivAt.fun_sum
  intro k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by have := hs k hk; omega : k ≠ 0)
  convert (((hasDerivAt_id x).const_mul (k : ℝ)).sin.const_mul (a k / (k : ℝ))) using 1 <;>
    (try simp only [id_eq, mul_one]) <;> (try field_simp) <;> first | rfl | ring

private theorem sin_inner (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin ((i : ℝ) * x) * Real.sin ((j : ℝ) * x)) =
      if i = j then Real.pi / 2 else 0 := by
  have hcos (k : ℤ) (hk : k ≠ 0) :
      (∫ x in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * x)) = 0 := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left Real.cos hk', integral_cos]
    have hsin : Real.sin (Real.pi * (k : ℝ)) = 0 := by
      simpa only [mul_comm Real.pi] using Real.sin_int_mul_pi k
    simp [hsin]
  have hprod (x y : ℝ) : Real.sin x * Real.sin y =
      (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
    linarith [Real.two_mul_sin_mul_sin x y]
  simp_rw [hprod]
  rw [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub]
  · simp_rw [← sub_mul, ← add_mul]
    have hp : (∫ x in (0 : ℝ)..Real.pi, Real.cos (((i : ℝ) + j) * x)) = 0 := by
      exact_mod_cast hcos ((i : ℤ) + j) (by omega)
    rw [hp, sub_zero]
    split_ifs with he
    · subst j
      simp
    · have hm : (∫ x in (0 : ℝ)..Real.pi, Real.cos (((i : ℝ) - j) * x)) = 0 := by
        exact_mod_cast hcos ((i : ℤ) - j) (by omega)
      rw [hm, zero_div]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem sine_unique (b : ℕ → ℝ) (hb : Summable fun k => |b k|)
    (h : ∀ x ∈ Ioo 0 Real.pi, (∑' k : ℕ, b k * Real.sin ((k : ℝ) * x)) = 0)
    (i : ℕ) (hi : 1 ≤ i) : b i = 0 := by
  let f (k : ℕ) (x : ℝ) := b k * Real.sin ((k : ℝ) * x) * Real.sin ((i : ℝ) * x)
  have hbound (k : ℕ) (x : ℝ) : ‖f k x‖ ≤ |b k| := by
    simp only [f, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (b k), abs_nonneg (Real.sin ((k : ℝ) * x)),
      abs_nonneg (Real.sin ((i : ℝ) * x)), Real.abs_sin_le_one ((k : ℝ) * x),
      Real.abs_sin_le_one ((i : ℝ) * x),
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((i : ℝ) * x))
        (mul_nonneg (abs_nonneg (b k)) (abs_nonneg (Real.sin ((k : ℝ) * x)))),
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((k : ℝ) * x)) (abs_nonneg (b k))]
  have hsum (x : ℝ) : Summable fun k => f k x := hb.of_norm_bounded (fun k => hbound k x)
  have he : (∫ x in (0 : ℝ)..Real.pi, ∑' k, f k x) = 0 := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp_rw [f, tsum_mul_right, h x hx, zero_mul]
  have hiSum : HasSum (fun k => ∫ x in (0 : ℝ)..Real.pi, f k x)
      (∫ x in (0 : ℝ)..Real.pi, ∑' k, f k x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => |b k|)
    · intro k
      exact (show Continuous (f k) by unfold f; fun_prop).aestronglyMeasurable
    · exact fun k => ae_of_all _ fun x _ => hbound k x
    · exact ae_of_all _ fun _ _ => hb
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun x _ => (hsum x).hasSum
  rw [← hiSum.tsum_eq] at he
  have hk (k : ℕ) : (∫ x in (0 : ℝ)..Real.pi, f k x) =
      if k = i then b i * (Real.pi / 2) else 0 := by
    simp_rw [f, mul_assoc, intervalIntegral.integral_const_mul]
    by_cases hz : k = 0
    · subst k
      simp [show 0 ≠ i by omega]
    · rw [sin_inner k i (by omega) hi]
      split_ifs with hh <;> simp_all
  simp_rw [hk, tsum_ite_eq] at he
  exact (mul_eq_zero.mp he).resolve_right (by positivity)

private theorem proportional (a : ℕ → ℝ) (ha : Summable fun k => |a k|)
    (c : ℝ) (h : ∀ x ∈ Ioo 0 Real.pi, uSer a x = c * vSer a x) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i ≠ 0 → a j ≠ 0 → i = j := by
  let b (k : ℕ) := a k / (k : ℝ)
  have hbnd (k : ℕ) : |b k| ≤ |a k| := by
    by_cases hk : k = 0
    · simp [b, hk]
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    simpa [b, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using
      (div_le_self (abs_nonneg (a k)) h₁)
  have hb : Summable fun k => |b k| :=
    .of_nonneg_of_le (fun _ => abs_nonneg _) hbnd ha
  have hs (d : ℕ → ℝ) (hd : Summable fun k => |d k|) (x : ℝ) :
      Summable fun k => d k * Real.sin ((k : ℝ) * x) := by
    apply Summable.of_norm_bounded (g := fun k => |d k|) hd
    intro k
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((k : ℝ) * x)) (abs_nonneg (d k))
  have hcoef (i : ℕ) (hi : 1 ≤ i) (hai : a i ≠ 0) : (i : ℝ) = c := by
    have hdiff : Summable fun k => |a k - c * b k| := by
      refine .of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (ha.add (hb.mul_left |c|))
      simpa [abs_mul] using abs_sub (a k) (c * b k)
    have hz := sine_unique (fun k => a k - c * b k) hdiff
      (fun x hx => by
        simp_rw [sub_mul, mul_assoc]
        rw [(hs a ha x).tsum_sub ((hs b hb x).mul_left c), tsum_mul_left]
        exact sub_eq_zero.mpr (h x hx)) i hi
    have hi0 : (i : ℝ) ≠ 0 := by positivity
    dsimp [b] at hz
    field_simp at hz
    exact (mul_right_cancel₀ hai (by nlinarith : (i : ℝ) * a i = c * a i))
  intro i j hi hj hai haj
  exact_mod_cast (hcoef i hi hai).trans (hcoef j hj haj).symm

private theorem inside (x : ℝ) (hx : x ∈ Ioo 0 Real.pi) : x ∈ Icc (-Real.pi) Real.pi :=
  ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩

private theorem finite_forward (s : Finset ℕ) (a : ℕ → ℝ) (hs : ∀ k ∈ s, 1 ≤ k)
    (h : ∀ x ∈ Icc (-Real.pi) Real.pi, vFin s a x * duFin s a x =
      uFin s a x * dvFin s a x) : (s.filter fun k => a k ≠ 0).card ≤ 1 := by
  classical
  let b (k : ℕ) := if k ∈ s then a k else 0
  have bzero (k : ℕ) (hk : k ∉ s) : b k = 0 := if_neg hk
  have hsum : Summable fun k => |b k| := by
    apply summable_of_ne_finset_zero (s := s)
    intro k hk
    simp [bzero k hk]
  have hu (x : ℝ) : uSer b x = uFin s a x := by
    rw [uSer, tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl fun k hk => by simp [b, hk]
    · intro k hk
      simp [bzero k hk]
  have hv (x : ℝ) : vSer b x = vFin s a x := by
    rw [vSer, tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl fun k hk => by simp [b, hk]
    · intro k hk
      simp [bzero k hk]
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter] at hi hj
  by_cases hn : ∃ z ∈ Ioo 0 Real.pi, vFin s a z ≠ 0
  · obtain ⟨z, hz, hzv⟩ := hn
    have hcv : Continuous (vFin s a) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_vFin s a hs x).continuousAt
    have hopen : IsOpen (Ioo 0 Real.pi ∩ (vFin s a) ⁻¹' {0}ᶜ) :=
      isOpen_Ioo.inter (isClosed_singleton.isOpen_compl.preimage hcv)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z ⟨hz, hzv⟩
    let c := uFin s a z / vFin s a z
    have he := quotient_constant _ _ _ _ (Metric.ball z r) (convex_ball _ _) Metric.isOpen_ball
      (fun x _ => hasDerivAt_uFin s a x) (fun x _ => hasDerivAt_vFin s a hs x)
      (fun x hx => (hball hx).2) (fun x hx => h x (inside x (hball hx).1))
      z (Metric.mem_ball_self hr)
    have haU : AnalyticOnNhd ℝ (uFin s a) univ := by
      intro x hx
      unfold uFin
      fun_prop
    have haV : AnalyticOnNhd ℝ (fun x => c * vFin s a x) univ := by
      intro x hx
      unfold vFin
      fun_prop
    have heq := haU.eq_of_eventuallyEq haV
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) he)
    apply proportional b hsum c (fun x _ => by rw [hu, hv, congrFun heq x])
      i j (hs _ hi.1) (hs _ hj.1)
    · simpa [b, hi.1] using hi.2
    · simpa [b, hj.1] using hj.2
  · have hsumv : Summable fun k => |b k / (k : ℝ)| := by
      apply summable_of_ne_finset_zero (s := s)
      intro k hk
      simp [bzero k hk]
    have hz := sine_unique _ hsumv (fun x hx => by
      change vSer b x = 0
      rw [hv]
      exact not_ne_iff.mp (fun hh => hn ⟨x, hx, hh⟩)) i (hs i hi.1)
    have hi0 : (i : ℝ) ≠ 0 := by have := hs i hi.1; positivity
    exact (hi.2 (by simpa [b, hi.1, hi0] using hz)).elim

theorem OMA.solution : type_of% @OMA.S_mo_352596_c2.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    constructor
    · intro h
      have hh := h (Real.pi / 2)
      rw [show 2 * (Real.pi / 2) = Real.pi by ring] at hh
      simp at hh
      rcases hh with hh | hh
      · exact Or.inr (by linarith)
      · exact Or.inl hh
    · rintro (rfl | rfl) x <;> simp <;> ring
  · intro s a hs
    refine ⟨finite_forward s a hs, ?_⟩
    rw [Finset.card_le_one]
    intro h x hx
    by_cases hn : ∃ k ∈ s, a k ≠ 0
    · obtain ⟨k, hk, ha⟩ := hn
      have hz : ∀ j ∈ s, j ≠ k → a j = 0 := by
        intro j hj hjk
        by_contra hh
        exact hjk (h j (Finset.mem_filter.mpr ⟨hj, hh⟩) k (Finset.mem_filter.mpr ⟨hk, ha⟩))
      have hk0 : (k : ℝ) ≠ 0 := by have := hs k hk; positivity
      unfold vFin duFin uFin dvFin
      rw [Finset.sum_eq_single_of_mem k hk (fun j hj hjk => by simp [hz j hj hjk]),
        Finset.sum_eq_single_of_mem k hk (fun j hj hjk => by simp [hz j hj hjk]),
        Finset.sum_eq_single_of_mem k hk (fun j hj hjk => by simp [hz j hj hjk]),
        Finset.sum_eq_single_of_mem k hk (fun j hj hjk => by simp [hz j hj hjk])]
      field_simp
    · have hz : ∀ k ∈ s, a k = 0 := fun k hk => not_ne_iff.mp (fun h => hn ⟨k, hk, h⟩)
      have hu0 : uFin s a x = 0 := Finset.sum_eq_zero fun k hk => by simp [hz k hk]
      have hv0 : vFin s a x = 0 := Finset.sum_eq_zero fun k hk => by simp [hz k hk]
      simp [hu0, hv0]
  · intro a ha0 ha
    have hab : Summable fun k => |a k| := .of_nonneg_of_le (fun _ => abs_nonneg _) (by
      intro k
      rcases k with _ | k
      · simp [ha0]
      · exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (Nat.succ_pos k))) ha
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      exact proportional a hab c fun x hx => hc x (inside x hx)
    · intro hn hw
      have hu (x : ℝ) : HasDerivAt (uSer a) (duSer a x) x := by
        unfold uSer duSer
        refine hasDerivAt_tsum (y₀ := (0 : ℝ))
          (g := fun k y => a k * Real.sin ((k : ℝ) * y))
          (g' := fun k y => (a k * (k : ℝ)) * Real.cos ((k : ℝ) * y)) ha ?_ ?_ ?_ x
        · intro k y
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (((hasDerivAt_id y).const_mul (k : ℝ)).sin.const_mul (a k))
        · intro k y
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
          calc
            |a k| * (k : ℝ) * |Real.cos ((k : ℝ) * y)| ≤ |a k| * k := by
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            _ = k * |a k| := mul_comm ..
        · simp
      have hv (x : ℝ) : HasDerivAt (vSer a) (dvSer a x) x := by
        unfold vSer dvSer
        refine hasDerivAt_tsum (y₀ := (0 : ℝ))
          (g := fun k y => (a k / (k : ℝ)) * Real.sin ((k : ℝ) * y))
          (g' := fun k y => a k * Real.cos ((k : ℝ) * y)) hab ?_ ?_ ?_ x
        · intro k y
          have hh := (((hasDerivAt_id y).const_mul (k : ℝ)).sin.const_mul (a k / (k : ℝ)))
          rcases k with _ | k
          · simpa [ha0] using hh
          · have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            convert hh using 1 <;> (try simp only [id_eq, mul_one]) <;> (try field_simp) <;> first | rfl | ring
        · intro k y
          simpa [Real.norm_eq_abs, abs_mul] using
            mul_le_of_le_one_right (abs_nonneg (a k)) (Real.abs_cos_le_one ((k : ℝ) * y))
        · simp
      have hz : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact proportional a hab _ (quotient_constant _ _ _ _ _ (convex_Ioo _ _) isOpen_Ioo
        (fun x _ => hu x) (fun x _ => hv x) hn (fun x hx => hw x (inside x hx)) _ hz)
