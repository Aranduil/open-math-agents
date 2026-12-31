import OMAStatements.S_mo_349735

open OMA.S_mo_349735

/-- Each slice lies in an integer interval starting at its least varying coordinate. -/
private theorem card_le_of_slices {α : Type*} (s : Finset α) (fixed varying : α → ℤ)
    (N : ℕ) (D : ℝ)
    (hinj : Function.Injective (fun x => (fixed x, varying x)))
    (hfixed : ∀ x ∈ s, fixed x ∈ Finset.Icc (-(N : ℤ)) N)
    (hgap : ∀ x ∈ s, ∀ y ∈ s, fixed x = fixed y → (varying x : ℝ) - varying y ≤ D) :
    s.card ≤ (2 * N + 1) * (⌊D⌋₊ + 1) := by
  classical
  calc
    s.card ≤ (⌊D⌋₊ + 1) * (Finset.Icc (-(N : ℤ)) N).card := by
      apply Finset.card_le_mul_card_image_of_maps_to hfixed
      intro b _
      let fiber := s.filter (fun x => fixed x = b)
      by_cases h : fiber.Nonempty
      · let values := fiber.image varying
        have hvalues : values.Nonempty := h.image _
        let m := values.min' hvalues
        obtain ⟨y, hy, hym⟩ := Finset.mem_image.mp (values.min'_mem hvalues)
        have hsy := Finset.mem_filter.mp hy
        have hcard : fiber.card ≤ (Finset.Icc m (m + (⌊D⌋₊ : ℤ))).card := by
          apply Finset.card_le_card_of_injOn varying
          · intro x hx
            have hsx := Finset.mem_filter.mp hx
            have hmin : m ≤ varying x :=
              values.min'_le _ (Finset.mem_image_of_mem varying hx)
            have hdiff : ((varying x - m : ℤ) : ℝ) ≤ D := by
              rw [Int.cast_sub, ← show varying y = m from hym]
              exact hgap x hsx.1 y hsy.1 (hsx.2.trans hsy.2.symm)
            have hcast : ((varying x - m).toNat : ℝ) ≤ D := by
              rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hmin)]
              exact hdiff
            have hfloor := Nat.le_floor hcast
            exact Finset.mem_Icc.mpr ⟨hmin, by omega⟩
          · intro x hx y hy he
            have hx' := (Finset.mem_filter.mp (show x ∈ fiber from hx)).2
            have hy' := (Finset.mem_filter.mp (show y ∈ fiber from hy)).2
            exact hinj (Prod.ext (hx'.trans hy'.symm) he)
        exact hcard.trans (by rw [Int.card_Icc]; omega)
      · rw [show s.filter (fun x => fixed x = b) = ∅ from Finset.not_nonempty_iff_eq_empty.mp h]
        simp
    _ = _ := by
      rw [mul_comm, Int.card_Icc]
      congr 1
      omega

private theorem coordinate_gap {u a P M : ℝ} (hP : 0 < P)
    (ha : P ≤ Real.sqrt 2 * |a|) (hstrip : |u * a| ≤ 2 * M) :
    u ≤ 2 * Real.sqrt 2 * M / P := by
  apply (le_div_iff₀ hP).2
  calc
    u * P ≤ |u| * P := mul_le_mul_of_nonneg_right (le_abs_self _) hP.le
    _ ≤ |u| * (Real.sqrt 2 * |a|) := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = Real.sqrt 2 * |u * a| := by rw [abs_mul]; ring
    _ ≤ Real.sqrt 2 * (2 * M) := mul_le_mul_of_nonneg_left hstrip (Real.sqrt_nonneg _)
    _ = _ := by ring

private theorem annulus_coordinates {T : ℝ} {x : GaussianInt} (hx : x ∈ annulus T) :
    x.re ∈ Finset.Icc (-(⌊2 * T⌋₊ : ℤ)) ⌊2 * T⌋₊ ∧
    x.im ∈ Finset.Icc (-(⌊2 * T⌋₊ : ℤ)) ⌊2 * T⌋₊ := by
  unfold annulus at hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  exact Finset.mem_product.mp hp

private theorem annulus_lt_norm {T : ℝ} {z : GaussianInt} (hz : z ∈ annulus T) :
    T < ‖(z : ℂ)‖ := by
  unfold annulus at hz
  exact (Finset.mem_filter.mp hz).2.1

/-- The larger coordinate of the complex multiplier controls the width of the slices. -/
private theorem card_strip {T P M : ℝ} (w : ℂ) (hP : 0 < P) (hw : P ≤ ‖w‖) :
    ((annulus T).filter (fun x : GaussianInt => |((x : ℂ) * w).re| ≤ M)).card ≤
      (2 * ⌊2 * T⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / P⌋₊ + 1) := by
  classical
  let s := (annulus T).filter (fun x : GaussianInt => |((x : ℂ) * w).re| ≤ M)
  have hmax := hw.trans (Complex.norm_le_sqrt_two_mul_max w)
  have hstrip (x y : GaussianInt) (hx : x ∈ s) (hy : y ∈ s) :
      |((x : ℂ) * w).re - ((y : ℂ) * w).re| ≤ 2 * M := by
    have hx' := abs_le.mp (Finset.mem_filter.mp hx).2
    have hy' := abs_le.mp (Finset.mem_filter.mp hy).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total |w.im| |w.re| with hre | him
  · rw [max_eq_left hre] at hmax
    apply card_le_of_slices s (fun x => x.im) (fun x => x.re)
    · intro x y he
      exact Zsqrtd.ext_iff.mpr ⟨congrArg Prod.snd he, congrArg Prod.fst he⟩
    · intro x hx
      exact (annulus_coordinates (Finset.mem_filter.mp hx).1).2
    · intro x hx y hy he
      apply coordinate_gap hP hmax
      convert hstrip x y hx hy using 1
      congr 1
      rw [Complex.mul_re, Complex.mul_re]
      simp only [← GaussianInt.intCast_re, ← GaussianInt.intCast_im, he]
      ring
  · rw [max_eq_right him] at hmax
    apply card_le_of_slices s (fun x => x.re) (fun x => x.im)
    · intro x y he
      exact Zsqrtd.ext_iff.mpr ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · intro x hx
      exact (annulus_coordinates (Finset.mem_filter.mp hx).1).1
    · intro x hx y hy he
      apply coordinate_gap hP hmax
      convert hstrip y x hy hx using 1
      congr 1
      rw [Complex.mul_re, Complex.mul_re]
      simp only [← GaussianInt.intCast_re, ← GaussianInt.intCast_im, he]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := by
  classical
  intro T₁ T₂ M k _ hT₂ _ _
  unfold count
  calc
    _ ≤ ∑ _z ∈ annulus T₂,
        (2 * ⌊2 * T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) := by
      apply Finset.sum_le_sum
      intro z hz
      have hw : T₂ ^ k ≤ ‖(z : ℂ) ^ k‖ := by
        rw [norm_pow]
        exact pow_le_pow_left₀ hT₂.le (annulus_lt_norm hz).le k
      exact card_strip ((z : ℂ) ^ k) (pow_pos hT₂ k) hw
    _ = _ := by simp
