import OMAReductions.R_oeis_a375204_R3_H1_R1

-- Step: oeis-a375204.R3.H1.R1.H2
-- Credit: @CainMinami

namespace OMA.P_oeis_a375204_R3_H1_R1_H2

open OMA.S_oeis_a375204

private lemma zmod7_refl_zero (r s : ZMod 7) (hr : r ≠ 0)
    (h1 : (r - 3 * s) ^ 2 = (r + 2 * s) ^ 2)
    (h2 : (r + 2 * s) ^ 2 = (r + s) ^ 2) : s = 0 := by
  revert r s
  decide

private lemma zmod7_ne_neg (r : ZMod 7) (hr : r ≠ 0) : r ≠ -r := by
  revert r
  decide

private lemma zmod7_step {n : ℕ}
    (h7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (hrep7 : ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n →
      (x : ZMod 7) = y ∧ (y : ZMod 7) = z)
    {m : ℕ} (hm : 1 ≤ m)
    (ih : ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n →
      (7 : ℤ) ^ m ∣ ((x : ℤ) - y) ∧ (7 : ℤ) ^ m ∣ ((x : ℤ) - z))
    {x y z : ℕ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n)
    {u v : ℤ} (hu : (x : ℤ) - y = 7 ^ m * u) (hv : (x : ℤ) - z = 7 ^ m * v) :
    (7 : ℤ) ∣ (2 * u + v) := by
  have hxy7 := hrep7 x y z he
  set r : ZMod 7 := (x : ZMod 7) with hr_def
  have hy7 : (y : ZMod 7) = r := hxy7.1.symm
  have hz7 : (z : ZMod 7) = r := hxy7.2.symm.trans hy7
  have hr0 : r ≠ 0 := by
    intro h0
    have hn7 : (n : ZMod 7) = 0 := by
      have : (n : ZMod 7) = (x : ZMod 7) ^ 2 + (y : ZMod 7) ^ 2 + (z : ZMod 7) ^ 2 := by
        have hc := congrArg (fun t : ℕ => (t : ZMod 7)) he.symm
        simpa using hc
      rw [this, ← hr_def, hy7, hz7, h0]
      norm_num
    have hd7 : 7 ∣ n := (ZMod.natCast_eq_zero_iff n 7).mp hn7
    omega
  set k : ℤ := 7 ^ (m - 1) * (2 * u + v)
  have h7k : 7 * k = 3 * (x : ℤ) - 2 * (y : ℤ) - (z : ℤ) := by
    have hp : (7 : ℤ) * 7 ^ (m - 1) = 7 ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc 7 * k = (7 * 7 ^ (m - 1)) * (2 * u + v) := by ring
      _ = 7 ^ m * (2 * u + v) := by rw [hp]
      _ = 2 * (7 ^ m * u) + 7 ^ m * v := by ring
      _ = 2 * ((x : ℤ) - y) + ((x : ℤ) - z) := by rw [← hu, ← hv]
      _ = 3 * (x : ℤ) - 2 * (y : ℤ) - (z : ℤ) := by ring
  set x' : ℤ := (x : ℤ) - 3 * k
  set y' : ℤ := (y : ℤ) + 2 * k
  set z' : ℤ := (z : ℤ) + k
  have heZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast he
  have he' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    dsimp only [x', y', z']
    linear_combination heZ + 2 * k * h7k
  set a' : ℕ := x'.natAbs
  set b' : ℕ := y'.natAbs
  set c' : ℕ := z'.natAbs
  have ha' : a' ^ 2 + b' ^ 2 + c' ^ 2 = n := by
    have : ((a' ^ 2 + b' ^ 2 + c' ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
      push_cast
      simpa only [a', b', c', Int.natCast_natAbs, sq_abs] using he'
    exact_mod_cast this
  have habc7 := hrep7 a' b' c' ha'
  have hx'sq : (x' : ZMod 7) ^ 2 = (a' : ZMod 7) ^ 2 := by
    have : x' ^ 2 = ((a' : ℤ) ^ 2) := by
      simp only [a', Int.natCast_natAbs, sq_abs]
    have hcast := congrArg (fun t : ℤ => (t : ZMod 7)) this
    simpa using hcast
  have hy'sq : (y' : ZMod 7) ^ 2 = (b' : ZMod 7) ^ 2 := by
    have : y' ^ 2 = ((b' : ℤ) ^ 2) := by
      simp only [b', Int.natCast_natAbs, sq_abs]
    have hcast := congrArg (fun t : ℤ => (t : ZMod 7)) this
    simpa using hcast
  have hz'sq : (z' : ZMod 7) ^ 2 = (c' : ZMod 7) ^ 2 := by
    have : z' ^ 2 = ((c' : ℤ) ^ 2) := by
      simp only [c', Int.natCast_natAbs, sq_abs]
    have hcast := congrArg (fun t : ℤ => (t : ZMod 7)) this
    simpa using hcast
  have hx'7 : (x' : ZMod 7) = r - 3 * (k : ZMod 7) := by
    dsimp only [x']
    push_cast
    rw [← hr_def]
  have hy'7 : (y' : ZMod 7) = r + 2 * (k : ZMod 7) := by
    dsimp only [y']
    push_cast
    rw [hy7]
  have hz'7 : (z' : ZMod 7) = r + (k : ZMod 7) := by
    dsimp only [z']
    push_cast
    rw [hz7]
  have hk7 : (k : ZMod 7) = 0 := by
    apply zmod7_refl_zero r (k : ZMod 7) hr0
    · rw [← hx'7, ← hy'7, hx'sq, hy'sq, habc7.1]
    · rw [← hy'7, ← hz'7, hy'sq, hz'sq, habc7.2]
  have hx'r : (x' : ZMod 7) = r := by rw [hx'7, hk7]; ring
  have hy'r : (y' : ZMod 7) = r := by rw [hy'7, hk7]; ring
  have hsign : (a' : ℤ) - (b' : ℤ) = x' - y' ∨ (a' : ℤ) - (b' : ℤ) = -(x' - y') := by
    have hae : (a' : ℤ) = x' ∨ (a' : ℤ) = -x' := by
      rcases Int.natAbs_eq x' with h | h
      · left; exact h.symm
      · right; linarith
    have hbe : (b' : ℤ) = y' ∨ (b' : ℤ) = -y' := by
      rcases Int.natAbs_eq y' with h | h
      · left; exact h.symm
      · right; linarith
    rcases hae with hae | hae <;> rcases hbe with hbe | hbe
    · left; linarith
    · exfalso
      have h1 : (a' : ZMod 7) = r := by
        have := congrArg (fun t : ℤ => (t : ZMod 7)) hae
        simpa [hx'r] using this
      have h2 : (b' : ZMod 7) = -r := by
        have := congrArg (fun t : ℤ => (t : ZMod 7)) hbe
        simpa [hy'r] using this
      exact zmod7_ne_neg r hr0 (h1.symm.trans (habc7.1.trans h2))
    · exfalso
      have h1 : (a' : ZMod 7) = -r := by
        have := congrArg (fun t : ℤ => (t : ZMod 7)) hae
        simpa [hx'r] using this
      have h2 : (b' : ZMod 7) = r := by
        have := congrArg (fun t : ℤ => (t : ZMod 7)) hbe
        simpa [hy'r] using this
      exact zmod7_ne_neg r hr0 (h2.symm.trans (habc7.1.symm.trans h1))
    · right; linarith
  have hd_ab : (7 : ℤ) ^ m ∣ ((a' : ℤ) - b') := (ih a' b' c' ha').1
  have hd_xy' : (7 : ℤ) ^ m ∣ (x' - y') := by
    rcases hsign with h | h
    · rwa [← h]
    · have : (7 : ℤ) ^ m ∣ -(x' - y') := by rwa [← h]
      exact dvd_neg.mp this
  have hxy'_eq : x' - y' = 7 ^ (m - 1) * (-3 * u - 5 * v) := by
    have hp : (7 : ℤ) * 7 ^ (m - 1) = 7 ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc x' - y' = ((x : ℤ) - y) - 5 * k := by dsimp only [x', y']; ring
      _ = 7 ^ m * u - 5 * (7 ^ (m - 1) * (2 * u + v)) := by rw [hu]
      _ = (7 * 7 ^ (m - 1)) * u - 5 * (7 ^ (m - 1) * (2 * u + v)) := by rw [hp]
      _ = 7 ^ (m - 1) * (-3 * u - 5 * v) := by ring
  have hd7_lin : (7 : ℤ) ∣ (-3 * u - 5 * v) := by
    have hpow : (7 : ℤ) ^ m = 7 ^ (m - 1) * 7 := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hxy'_eq, hpow] at hd_xy'
    exact (mul_dvd_mul_iff_left (pow_ne_zero (m - 1) (by decide : (7 : ℤ) ≠ 0))).mp hd_xy'
  obtain ⟨t, ht⟩ := hd7_lin
  refine ⟨4 * t + 2 * u + 3 * v, ?_⟩
  linear_combination 4 * ht

private lemma dvd_all_pow {n : ℕ}
    (h7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (hrep7 : ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n →
      (x : ZMod 7) = y ∧ (y : ZMod 7) = z) :
    ∀ m : ℕ, 1 ≤ m → ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n →
      (7 : ℤ) ^ m ∣ ((x : ℤ) - y) ∧ (7 : ℤ) ^ m ∣ ((x : ℤ) - z) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ k ih =>
    intro _
    by_cases hk : k = 0
    · subst hk
      intro x y z he
      have hxy7 := hrep7 x y z he
      have hd1 : (7 : ℤ) ∣ ((x : ℤ) - y) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
        push_cast
        exact sub_eq_zero.mpr hxy7.1
      have hd2 : (7 : ℤ) ∣ ((x : ℤ) - z) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
        push_cast
        exact sub_eq_zero.mpr (hxy7.1.trans hxy7.2)
      simpa using And.intro hd1 hd2
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have ihk := ih hk1
      intro x y z he
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ihk x y z he
      have h1 : (7 : ℤ) ∣ (2 * u + v) := zmod7_step h7 hrep7 hk1 ihk he hu hv
      have h2 : (7 : ℤ) ∣ (2 * v + u) :=
        zmod7_step h7 hrep7 hk1 ihk (by linarith only [he]) hv hu
      obtain ⟨t1, ht1⟩ := h1
      obtain ⟨t2, ht2⟩ := h2
      have hdu : (7 : ℤ) ∣ u := ⟨10 * t1 - 5 * t2 - 2 * u, by linear_combination 10 * ht1 - 5 * ht2⟩
      have hdv : (7 : ℤ) ∣ v := ⟨10 * t2 - 5 * t1 - 2 * v, by linear_combination 10 * ht2 - 5 * ht1⟩
      obtain ⟨u', rfl⟩ := hdu
      obtain ⟨v', rfl⟩ := hdv
      constructor
      · refine ⟨u', ?_⟩
        rw [hu, pow_succ]
        ring
      · refine ⟨v', ?_⟩
        rw [hv, pow_succ]
        ring

private lemma eq_of_dvd_all_pow (d : ℤ) (h : ∀ m : ℕ, 1 ≤ m → (7 : ℤ) ^ m ∣ d) : d = 0 := by
  by_contra hd
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hdvd : (7 : ℤ) ^ (d.natAbs + 1) ∣ d := h (d.natAbs + 1) (by omega)
  have hdvdN : 7 ^ (d.natAbs + 1) ∣ d.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_pow] using this
  have hle : 7 ^ (d.natAbs + 1) ≤ d.natAbs := Nat.le_of_dvd hpos hdvdN
  have hgt : d.natAbs + 1 < 7 ^ (d.natAbs + 1) := by
    calc d.natAbs + 1 < 2 ^ (d.natAbs + 1) := Nat.lt_two_pow_self
      _ ≤ 7 ^ (d.natAbs + 1) := Nat.pow_le_pow_left (by decide) _
  omega

end OMA.P_oeis_a375204_R3_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a375204_R3_H1_R1.H2 := by
  intro n _ _ _ h3 _ _ _ h7 _ _ _ hrep7
  by_cases hex : ∃ x : ℕ, ∃ y z : ℤ, (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2
  · exfalso
    obtain ⟨x, y, z, he⟩ := hex
    have heN : x ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = n := by
      have : ((x ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        push_cast
        simpa only [Int.natCast_natAbs, sq_abs] using he.symm
      exact_mod_cast this
    have hall := OMA.P_oeis_a375204_R3_H1_R1_H2.dvd_all_pow h7 hrep7
    have hxy : (x : ℤ) - (y.natAbs : ℤ) = 0 :=
      OMA.P_oeis_a375204_R3_H1_R1_H2.eq_of_dvd_all_pow _ fun m hm =>
        (hall m hm x y.natAbs z.natAbs heN).1
    have hxz : (x : ℤ) - (z.natAbs : ℤ) = 0 :=
      OMA.P_oeis_a375204_R3_H1_R1_H2.eq_of_dvd_all_pow _ fun m hm =>
        (hall m hm x y.natAbs z.natAbs heN).2
    have hyx : y.natAbs = x := by omega
    have hzx : z.natAbs = x := by omega
    have hn3 : n = 3 * x ^ 2 := by rw [← heN, hyx, hzx]; ring
    have h30 : (n : ZMod 3) = 0 := by
      rw [hn3]
      push_cast
      have : (3 : ZMod 3) = 0 := by decide
      rw [this, zero_mul]
    rw [h3] at h30
    exact (by decide : (1 : ZMod 3) ≠ 0) h30
  · have ha : OMA.S_oeis_a375204.a n = -1 := by
      unfold OMA.S_oeis_a375204.a
      exact dif_neg hex
    simp [ha]
