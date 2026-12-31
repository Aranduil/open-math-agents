import OMAStatements.S_mo_435313_c2

open OMA.S_mo_435313_c2

private theorem powerLe {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n : ℕ} (hn : n ≠ 0) : a ^ n ≤ b ^ n ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) (pow_lt_pow_left₀ h' hb hn)
  · intro h
    gcongr

private theorem powerEq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n : ℕ} (hn : n ≠ 0) : a ^ n = b ^ n ↔ a = b := by
  rw [le_antisymm_iff, powerLe ha hb hn, powerLe hb ha hn, le_antisymm_iff]

private theorem productNonpos {a b : ℝ} (hb : 0 < b) : a * b ≤ 0 ↔ a ≤ 0 := by
  constructor
  · intro h
    exact le_of_not_gt (fun ha => (not_lt_of_ge h) (mul_pos ha hb))
  · exact fun h => mul_nonpos_of_nonpos_of_nonneg h hb.le

private theorem guarded {a b L : ℝ} (hb : 0 ≤ b)
    (he : a = 1 ↔ b = L) (hl : a ≤ 1 ↔ b ≤ L)
    {E P : Prop} (hE : 0 ≤ L → (E ↔ b = L))
    (hP : 0 ≤ L → (P ↔ b ≤ L)) :
    (a = 1 ↔ 0 ≤ L ∧ E) ∧ (a ≤ 1 ↔ 0 ≤ L ∧ P) := by
  constructor
  · constructor
    · intro h
      have h' := he.mp h
      have hL : 0 ≤ L := h' ▸ hb
      exact ⟨hL, (hE hL).mpr h'⟩
    · rintro ⟨hL, h⟩
      exact he.mpr ((hE hL).mp h)
  · constructor
    · intro h
      have h' := hl.mp h
      have hL := hb.trans h'
      exact ⟨hL, (hP hL).mpr h'⟩
    · rintro ⟨hL, h⟩
      exact hl.mpr ((hP hL).mp h)

private theorem rootPower (x : ℝ) (m n : ℕ) (hn : n ≠ 0) :
    (|x| ^ ((m : ℝ) / (n : ℝ))) ^ n = |x| ^ m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h : (m : ℝ) / n * n = m := div_mul_cancel₀ _ hn'
  rw [← Real.rpow_natCast (|x| ^ ((m : ℝ) / n)) n,
    ← Real.rpow_mul (abs_nonneg x), h, Real.rpow_natCast]

private theorem pairTwo (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v = 1 ↔ u ^ 2 + v ^ 2 ≤ 1 ∧
      4 * u ^ 2 * v ^ 2 = (u ^ 2 + v ^ 2 - 1) ^ 2) ∧
    (u + v ≤ 1 ↔ u ^ 2 + v ^ 2 ≤ 1 ∧
      4 * u ^ 2 * v ^ 2 ≤ (u ^ 2 + v ^ 2 - 1) ^ 2) := by
  have hb : 0 ≤ 2 * u * v := by positivity
  have he : u + v = 1 ↔ 2 * u * v = 1 - u ^ 2 - v ^ 2 := by
    rw [← powerEq (n := 2) (add_nonneg hu hv) (by norm_num : 0 ≤ (1 : ℝ)) (by decide)]
    simp only [one_pow]
    constructor <;> intro h <;> nlinarith
  have hl : u + v ≤ 1 ↔ 2 * u * v ≤ 1 - u ^ 2 - v ^ 2 := by
    rw [← powerLe (n := 2) (add_nonneg hu hv) (by norm_num : 0 ≤ (1 : ℝ)) (by decide)]
    simp only [one_pow]
    constructor <;> intro h <;> nlinarith
  have h := guarded hb he hl
    (E := 4 * u ^ 2 * v ^ 2 = (u ^ 2 + v ^ 2 - 1) ^ 2)
    (P := 4 * u ^ 2 * v ^ 2 ≤ (u ^ 2 + v ^ 2 - 1) ^ 2)
    (fun hL => by convert powerEq hb hL (n := 2) (by decide) using 2 <;> ring)
    (fun hL => by convert powerLe hb hL (n := 2) (by decide) using 2 <;> ring)
  have hg : 0 ≤ 1 - u ^ 2 - v ^ 2 ↔ u ^ 2 + v ^ 2 ≤ 1 := by
    constructor <;> intro h <;> linarith
  simpa only [hg] using h

private theorem pairThree (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v = 1 ↔ u ^ 3 + v ^ 3 ≤ 1 ∧
      27 * u ^ 3 * v ^ 3 = (1 - u ^ 3 - v ^ 3) ^ 3) ∧
    (u + v ≤ 1 ↔ u ^ 3 + v ^ 3 ≤ 1 ∧
      27 * u ^ 3 * v ^ 3 ≤ (1 - u ^ 3 - v ^ 3) ^ 3) := by
  have hb : 0 ≤ 3 * u * v := by positivity
  have hf : 0 < 1 + u + v + (u - v) ^ 2 + u * v := by positivity
  have hid : 3 * u * v - (1 - u ^ 3 - v ^ 3) =
      (u + v - 1) * (1 + u + v + (u - v) ^ 2 + u * v) := by ring
  have he : u + v = 1 ↔ 3 * u * v = 1 - u ^ 3 - v ^ 3 := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := 3 * u * v), hid, mul_eq_zero]
    simp [ne_of_gt hf]
  have hl : u + v ≤ 1 ↔ 3 * u * v ≤ 1 - u ^ 3 - v ^ 3 := by
    rw [← sub_nonpos, ← sub_nonpos (a := 3 * u * v), hid,
      productNonpos hf]
  have h := guarded hb he hl
    (E := 27 * u ^ 3 * v ^ 3 = (1 - u ^ 3 - v ^ 3) ^ 3)
    (P := 27 * u ^ 3 * v ^ 3 ≤ (1 - u ^ 3 - v ^ 3) ^ 3)
    (fun hL => by convert powerEq hb hL (n := 3) (by decide) using 2 <;> ring)
    (fun hL => by convert powerLe hb hL (n := 3) (by decide) using 2 <;> ring)
  have hg : 0 ≤ 1 - u ^ 3 - v ^ 3 ↔ u ^ 3 + v ^ 3 ≤ 1 := by
    constructor <;> intro h <;> linarith
  simpa only [hg] using h

private theorem pairFour (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let c := c5 (u ^ 4) (v ^ 4)
    (u + v = 1 ↔ u ^ 4 + v ^ 4 ≤ 1 ∧
      16 * c * (1 + c) ^ 2 = (1 + 6 * c + c ^ 2 - u ^ 4 * v ^ 4) ^ 2) ∧
    (u + v ≤ 1 ↔ u ^ 4 + v ^ 4 ≤ 1 ∧
      16 * c * (1 + c) ^ 2 ≤ (1 + 6 * c + c ^ 2 - u ^ 4 * v ^ 4) ^ 2) := by
  let c := c5 (u ^ 4) (v ^ 4)
  change (_ ↔ _ ∧ 16 * c * (1 + c) ^ 2 = _) ∧
    (_ ↔ _ ∧ 16 * c * (1 + c) ^ 2 ≤ _)
  let r := Real.sqrt c
  let t := u * v
  have hc0 : 0 ≤ c := by dsimp [c, c5]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = c := Real.sq_sqrt hc0
  have ht : 0 ≤ t := mul_nonneg hu hv
  have hf : 0 < (u - v) ^ 2 + 1 := by positivity
  have hid : 2 * (r ^ 2 - (1 - t) ^ 2) =
      ((u + v) ^ 2 - 1) * ((u - v) ^ 2 + 1) := by
    rw [hr2]
    dsimp [c, c5, t]
    ring
  have hg : u ^ 4 + v ^ 4 ≤ 1 ↔ 0 ≤ 1 - r := by
    have h : r ^ 2 ≤ (1 : ℝ) ^ 2 ↔ r ≤ 1 :=
      powerLe hr (by norm_num) (by decide)
    rw [hr2] at h
    dsimp [c, c5] at h
    norm_num at h
    constructor
    · intro h'
      have := h.mp (by linarith)
      linarith
    · intro h'
      have := h.mpr (by linarith)
      linarith
  have ht1 (hL : 0 ≤ 1 - r) : t ≤ 1 := by
    have hA := hg.mpr hL
    have hsq : t ^ 2 ≤ (1 : ℝ) ^ 2 := by
      dsimp [t]
      nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    exact (powerLe ht (by norm_num) (by decide)).mp hsq
  have he : u + v = 1 ↔ t = 1 - r := by
    constructor
    · intro h
      have hA : u ^ 4 + v ^ 4 ≤ 1 := by
        have hu1 : u ≤ 1 := by linarith
        have hv1 : v ≤ 1 := by linarith
        have hu4 : u ^ 4 ≤ u := by
          calc
            u ^ 4 = u * u ^ 3 := by ring
            _ ≤ u * 1 := by gcongr; simpa only [one_pow] using (powerLe (n := 3) hu (by norm_num) (by decide)).mpr hu1
            _ = u := mul_one _
        have hv4 : v ^ 4 ≤ v := by
          calc
            v ^ 4 = v * v ^ 3 := by ring
            _ ≤ v * 1 := by gcongr; simpa only [one_pow] using (powerLe (n := 3) hv (by norm_num) (by decide)).mpr hv1
            _ = v := mul_one _
        linarith
      have ht' := ht1 (hg.mp hA)
      have hsq : r ^ 2 = (1 - t) ^ 2 := by rw [h] at hid; norm_num at hid; linarith
      have := (powerEq (n := 2) hr (sub_nonneg.mpr ht') (by decide)).mp hsq
      linarith
    · intro h
      have hsq : r ^ 2 = (1 - t) ^ 2 := by rw [h]; ring
      rw [hsq, sub_self, mul_zero] at hid
      have h0 := (mul_eq_zero.mp hid.symm).resolve_right (ne_of_gt hf)
      exact (powerEq (n := 2) (add_nonneg hu hv) (by norm_num : 0 ≤ (1 : ℝ)) (by decide)).mp (by simp only [one_pow]; linarith)
  have hl : u + v ≤ 1 ↔ t ≤ 1 - r := by
    constructor
    · intro h
      have hs : (u + v) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        (powerLe (n := 2) (add_nonneg hu hv) (by norm_num) (by decide)).mpr h
      have hp := mul_nonpos_of_nonpos_of_nonneg (show (u + v) ^ 2 - 1 ≤ 0 by simp only [one_pow] at hs; linarith) hf.le
      have ht' : t ≤ 1 := by
        dsimp [t]
        nlinarith [sq_nonneg (u - v)]
      have hsq : r ^ 2 ≤ (1 - t) ^ 2 := by linarith
      have := (powerLe hr (sub_nonneg.mpr ht') (by decide)).mp hsq
      linarith
    · intro h
      have hrt : r ≤ 1 - t := by linarith
      have hsq := (powerLe hr (hr.trans hrt) (n := 2) (by decide)).mpr hrt
      have hp : ((u + v) ^ 2 - 1) * ((u - v) ^ 2 + 1) ≤ 0 := by linarith
      have h' := (productNonpos hf).mp hp
      exact (powerLe (n := 2) (add_nonneg hu hv) (by norm_num : 0 ≤ (1 : ℝ)) (by decide)).mp (by simp only [one_pow]; linarith)
  let A := 4 * r * (1 + c)
  let B := 1 + 6 * c + c ^ 2 - u ^ 4 * v ^ 4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB (hL : 0 ≤ 1 - r) : 0 ≤ B := by
    have hh := (powerLe ht (by norm_num : 0 ≤ (1 : ℝ)) (n := 4) (by decide)).mpr (ht1 hL)
    dsimp [t] at hh
    rw [mul_pow] at hh
    norm_num at hh
    dsimp [B]
    nlinarith [sq_nonneg c]
  have hA2 : A ^ 2 = 16 * c * (1 + c) ^ 2 := by
    calc
      A ^ 2 = 16 * r ^ 2 * (1 + c) ^ 2 := by dsimp [A]; ring
      _ = _ := by rw [hr2]
  have hdiff : B - A = (1 - r) ^ 4 - t ^ 4 := by
    dsimp [A, B, t]
    rw [← hr2]
    ring
  have he' (hL : 0 ≤ 1 - r) : A ^ 2 = B ^ 2 ↔ t = 1 - r := by
    rw [powerEq hA (hB hL) (by decide), ← powerEq (n := 4) ht hL (by decide)]
    constructor <;> intro h <;> linarith
  have hl' (hL : 0 ≤ 1 - r) : A ^ 2 ≤ B ^ 2 ↔ t ≤ 1 - r := by
    rw [powerLe hA (hB hL) (by decide), ← powerLe (n := 4) ht hL (by decide)]
    constructor <;> intro h <;> linarith
  have H := guarded ht he hl he' hl'
  rw [← hg, hA2] at H
  exact H

theorem OMA.solution : type_of% @OMA.S_mo_435313_c2.main := by
  have p3 : ∀ x y : ℝ, _ := fun x y => by
    have H := pairTwo (|x| ^ ((3 : ℝ) / 2)) (|y| ^ ((3 : ℝ) / 2))
      (by positivity) (by positivity)
    rw [show (|x| ^ ((3 : ℝ) / 2)) ^ 2 = |x| ^ 3 from rootPower x 3 2 (by decide),
        show (|y| ^ ((3 : ℝ) / 2)) ^ 2 = |y| ^ 3 from rootPower y 3 2 (by decide)] at H
    exact H
  refine ⟨p3, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have H := pairThree (|x| ^ ((4 : ℝ) / 3)) (|y| ^ ((4 : ℝ) / 3))
      (by positivity) (by positivity)
    rwa [show (|x| ^ ((4 : ℝ) / 3)) ^ 3 = |x| ^ 4 from rootPower x 4 3 (by decide),
        show (|y| ^ ((4 : ℝ) / 3)) ^ 3 = |y| ^ 4 from rootPower y 4 3 (by decide)] at H
  · intro x y
    have H := pairFour (|x| ^ ((5 : ℝ) / 4)) (|y| ^ ((5 : ℝ) / 4))
      (by positivity) (by positivity)
    rwa [show (|x| ^ ((5 : ℝ) / 4)) ^ 4 = |x| ^ 5 from rootPower x 5 4 (by decide),
        show (|y| ^ ((5 : ℝ) / 4)) ^ 4 = |y| ^ 5 from rootPower y 5 4 (by decide)] at H
  · intro x y
    rw [(p3 x y).1]
    constructor
    · intro h
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · exact Or.inl ⟨hx, hy, by simpa [abs_of_nonneg hx, abs_of_nonneg hy] using h⟩
      · exact Or.inr (Or.inl ⟨hx, hy, by
          rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
          convert h using 2 <;> ring⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy, by
          rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
          convert h using 2 <;> ring⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hy, by
          rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
          convert h using 2 <;> ring⟩))
    · rintro (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
      · simpa [abs_of_nonneg hx, abs_of_nonneg hy] using h
      · rw [abs_of_nonneg hx, abs_of_nonpos hy]
        convert h using 2 <;> ring
      · rw [abs_of_nonpos hx, abs_of_nonneg hy]
        convert h using 2 <;> ring
      · rw [abs_of_nonpos hx, abs_of_nonpos hy]
        convert h using 2 <;> ring
  · constructor
    · norm_num
    · intro h
      have := ((p3 2 0).2.mp h).1
      norm_num at this
  · intro x y
    have h (u : ℝ) (hu : 0 ≤ u) (hs : u ^ 2 = |x|) :
        |x| ^ ((3 : ℝ) / 2) = u ^ 3 := by
      apply (powerEq (n := 2) (by positivity) (by positivity) (by decide)).mp
      rw [show (|x| ^ ((3 : ℝ) / 2)) ^ 2 = |x| ^ 3 from rootPower x 3 2 (by decide), ← hs]
      ring
    have j (v : ℝ) (hv : 0 ≤ v) (hs : v ^ 2 = |y|) :
        |y| ^ ((3 : ℝ) / 2) = v ^ 3 := by
      apply (powerEq (n := 2) (by positivity) (by positivity) (by decide)).mp
      rw [show (|y| ^ ((3 : ℝ) / 2)) ^ 2 = |y| ^ 3 from rootPower y 3 2 (by decide), ← hs]
      ring
    constructor
    · intro H
      refine ⟨Real.sqrt |x|, Real.sqrt |y|, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
        Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y), ?_⟩
      rwa [h _ (Real.sqrt_nonneg _) (Real.sq_sqrt (abs_nonneg x)),
        j _ (Real.sqrt_nonneg _) (Real.sq_sqrt (abs_nonneg y))] at H
    · rintro ⟨u, v, hu, hv, hx, hy, H⟩
      rwa [h u hu hx, j v hv hy]
