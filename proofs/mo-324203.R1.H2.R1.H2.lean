import OMAReductions.R_mo_324203_R1_H2_R1

/-! Prefixing two prescribed levels maps a full smaller family injectively into the tower
integrals in a prescribed open interval. The fixed increase in size is independent of the
original member and size of that smaller family. Credit: @parton69 with Codex (gpt-6.2-sol). -/

section

open MeasureTheory Set Filter OMA.S_mo_324203
open scoped Topology

/-- Use `a` as each successive exponent, starting from the variable. -/
def repeatPow (a : Tower) : ℕ → Tower
  | 0 => .var
  | j + 1 => .pow (repeatPow a j) a

theorem repeat_eval (a : Tower) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (repeatPow a k).eval x = x ^ (a.eval x ^ k : ℝ) := by
  induction k <;> simp [repeatPow, Tower.eval, *, ← Real.rpow_mul hx, pow_succ]

theorem eval_range (t : Tower) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x ≤ t.eval x ∧ t.eval x ≤ 1 := by
  induction t with
  | var => exact ⟨le_rfl, hx.2⟩
  | pow a b ha hb =>
    have apos := hx.1.trans_le ha.1
    exact ⟨ha.1.trans (Real.self_le_rpow_of_le_one apos.le ha.2 hb.2),
      Real.rpow_le_one apos.le ha.2 (hx.1.le.trans hb.1)⟩

theorem size_pos (t : Tower) : 0 < t.size := by induction t <;> simp [Tower.size, *]

theorem finset_mem {n : ℕ} {f : Dom → ℝ} : f ∈ SFinset n ↔ f ∈ S n := by
  have towers (m : ℕ) : {t : Tower | t.size ≤ m}.Finite := by
    induction m with
    | zero => exact finite_empty.subset fun t ht => ((size_pos t).trans_le ht).false
    | succ m ih =>
      refine ((ih.image2 .pow ih).insert .var).subset ?_
      rintro (_ | ⟨a, b⟩) ht
      · exact mem_insert _ _
      · have := size_pos a
        have := size_pos b
        change a.size + b.size ≤ m + 1 at ht
        exact .inr ⟨a, show a.size ≤ m by omega, b, show b.size ≤ m by omega, rfl⟩
  have : (S n).Finite := ((towers n).image fun t (x : Dom) => t.eval x).subset
    fun _ ⟨t, ht, e⟩ => ⟨t, ht.le, e.symm⟩
  simp [SFinset, this]

theorem cut_integral {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫ x in Ioc (0 : ℝ) 1, if x ≤ r then x else 1) = 1 - r + r ^ 2 / 2 := by
  have e (x : ℝ) : (if x ≤ r then x else 1) = 1 - (Iic r).indicator (1 - ·) x := by
    by_cases h : x ≤ r <;> simp [h]
  simp_rw [e]
  rw [integral_sub (integrable_const _), setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    min_eq_right hr1.le, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_comp_sub_left (fun x => x), integral_id]
  · simp
    ring
  · exact (continuous_sub_left 1).integrableOn_Ioc.indicator measurableSet_Iic

theorem side {x r : ℝ} (hx : 0 < x) (hx1 : x < 1) (hr : 0 < r) (hr1 : r < 1) (hne : x ≠ r) :
    Tendsto (fun n => (repeatPow (repeatPow .var n) ⌈r⁻¹ ^ n⌉₊).eval x) atTop
      (𝓝 (if x ≤ r then x else 1)) := by
  have c {g : ℕ → ℝ} {y : ℝ} (h : Tendsto g atTop (𝓝 y)) :
      Tendsto (fun n => x ^ g n) atTop (𝓝 (x ^ y)) := tendsto_const_nhds.rpow h (.inl hx.ne')
  have q := tendsto_nat_ceil_div_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hr).2 hr1))
  have f (n : ℕ) : (⌈r⁻¹ ^ n⌉₊ / r⁻¹ ^ n * (x / r) ^ n : ℝ) = x ^ n * ⌈r⁻¹ ^ n⌉₊ := by
    rw [div_pow, inv_pow]; field_simp
  have e (n : ℕ) : (repeatPow (repeatPow .var n) ⌈r⁻¹ ^ n⌉₊).eval x =
      x ^ x ^ (x ^ n * ⌈r⁻¹ ^ n⌉₊ : ℝ) := by
    simp only [repeat_eval _ _ hx.le, Tower.eval, ← Real.rpow_mul_natCast hx.le]
  simp_rw [e]
  split_ifs with h
  · simpa using c (c ((q.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hr).2 (h.lt_of_ne hne)))).congr f))
  · simpa using c ((tendsto_rpow_atTop_of_base_lt_one x (by linarith) hx1).comp
      ((q.pos_mul_atTop one_pos (tendsto_pow_atTop_atTop_of_one_lt
        ((one_lt_div hr).2 (not_le.1 h)))).congr f))

theorem OMA.solution : OMA.R_mo_324203_R1_H2_R1.H2 := by
  intro a b ha hab hb
  set r := 1 - √(a + b - 1) with hr
  have sq := Real.sq_sqrt (show 0 ≤ a + b - 1 by linarith)
  have r0 : 0 < r := by
    rw [hr, sub_pos, Real.sqrt_lt' one_pos]; linarith
  have r1 : r < 1 := sub_lt_self _ (Real.sqrt_pos.2 (by linarith))
  let B j := repeatPow .var j
  let A j := repeatPow (B j) ⌈r⁻¹ ^ j⌉₊
  have e (s : Tower) : integral01 (fun x => s.eval x) = ∫ x in Ioc (0 : ℝ) 1, s.eval x :=
    setIntegral_congr_fun measurableSet_Ioc fun _ h => dif_pos h
  obtain ⟨j, hj⟩ : ∃ j, ∀ t, integral01 (fun x => (Tower.pow (A j) (.pow (B j) t)).eval x) ∈ Ioo a b := by
    by_contra! h
    choose t ht using h
    have lim : Tendsto (fun j => ∫ x in Ioc (0 : ℝ) 1, (Tower.pow (A j) (.pow (B j) (t j))).eval x) atTop
        (𝓝 (1 - r + r ^ 2 / 2)) := by
      rw [← cut_integral r0 r1]
      have meas (s : Tower) : Measurable s.eval := by
        induction s <;> unfold Tower.eval <;> fun_prop
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun _ => (meas _).aestronglyMeasurable) (integrable_const _) (fun j => ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have h := eval_range (.pow (A j) (.pow (B j) (t j))) hx
        rw [Real.norm_of_nonneg (hx.1.le.trans h.1)]
        exact h.2
      · filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ne _ r, Measure.ae_ne _ 1] with x hx hne h1
        have hx1 := hx.2.lt_of_ne h1
        have hB : Tendsto (fun j => (B j).eval x) atTop (𝓝 1) := by
          simpa only [B, repeat_eval _ _ hx.1.le, Tower.eval, Real.rpow_zero] using
            tendsto_const_nhds.rpow (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx1) (.inl hx.1.ne')
        have := (side hx.1 hx1 r0 r1 hne).rpow
          (tendsto_of_tendsto_of_tendsto_of_le_of_le hB tendsto_const_nhds
            (fun j => Real.self_le_rpow_of_le_one (hx.1.le.trans (eval_range (B j) hx).1)
              (eval_range (B j) hx).2 (eval_range (t j) hx).2)
            (fun j => (eval_range (.pow (B j) (t j)) hx).2)) (.inr one_pos)
        rwa [Real.rpow_one] at this
    rw [show 1 - r + r ^ 2 / 2 = (a + b) / 2 by rw [hr]; linear_combination sq / 2] at lim
    obtain ⟨j, hj⟩ := (lim.eventually (Ioo_mem_nhds (a := a) (b := b) (by linarith) (by linarith))).exists
    exact ht j (e _ ▸ hj)
  refine ⟨(A j).size + (B j).size, fun n => Finset.card_le_card_of_injOn
    (fun f x => (A j).eval x ^ (B j).eval x ^ f x) (fun f hf => ?_) fun f hf g hg eq => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := finset_mem.1 hf
    refine Finset.mem_filter.2 ⟨finset_mem.2 ⟨.pow (A j) (.pow (B j) t), ?_, rfl⟩, (hj t).1, (hj t).2.le⟩
    simp only [Tower.size]; omega
  · obtain ⟨t, -, rfl⟩ := finset_mem.1 hf
    obtain ⟨u, -, rfl⟩ := finset_mem.1 hg
    funext x
    rcases x.2.2.lt_or_eq with h | h
    · have q (s : Tower) (k : ℕ) : 0 < (repeatPow s k).eval x ∧ (repeatPow s k).eval x ≠ 1 := by
        refine ⟨x.2.1.trans_le (eval_range _ x.2).1, ?_⟩
        rw [repeat_eval _ _ x.2.1.le]
        exact (Real.rpow_lt_one x.2.1.le h (pow_pos (x.2.1.trans_le (eval_range s x.2).1) _)).ne
      exact (Real.rpow_right_inj (q _ _).1 (q _ _).2).1
        ((Real.rpow_right_inj (q _ _).1 (q _ _).2).1 (congrFun eq x))
    · linarith [eval_range t x.2, eval_range u x.2]

end
