import OMAReductions.R_oeis_a375204_R3_H1_R1

-- Step: oeis-a375204.R3.H1.R1.H1
-- Credit: @CainMinami

namespace OMA.P_oeis_a375204_R3_H1_R1_H1

open OMA.S_oeis_a375204

private def Good7 (n : ℕ) (r : ZMod 7) (x y z : ℤ) : Prop :=
  x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
  (x : ZMod 7) = r ∧ (y : ZMod 7) = r ∧ (z : ZMod 7) = r

private lemma zmod21_to_zmod7 {n : ℕ}
    (h21 : ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n →
      ∃ r : ZMod 21,
        ((x : ZMod 21) = r ∨ (x : ZMod 21) = -r) ∧
        ((y : ZMod 21) = r ∨ (y : ZMod 21) = -r) ∧
        ((z : ZMod 21) = r ∨ (z : ZMod 21) = -r))
    (x y z : ℤ) (he : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) :
    ∃ r : ZMod 7,
      ((x : ZMod 7) = r ∨ (x : ZMod 7) = -r) ∧
      ((y : ZMod 7) = r ∨ (y : ZMod 7) = -r) ∧
      ((z : ZMod 7) = r ∨ (z : ZMod 7) = -r) := by
  have heN : x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = n := by
    zify
    simpa only [Int.natCast_natAbs, sq_abs] using he
  obtain ⟨r21, hx21, hy21, hz21⟩ := h21 x.natAbs y.natAbs z.natAbs heN
  let f : ZMod 21 →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 21) (ZMod 7)
  have cast_pm (v : ℤ) (hv : (v.natAbs : ZMod 21) = r21 ∨ (v.natAbs : ZMod 21) = -r21) :
      (v : ZMod 7) = f r21 ∨ (v : ZMod 7) = -f r21 := by
    have hv7 : (v.natAbs : ZMod 7) = f r21 ∨ (v.natAbs : ZMod 7) = -f r21 := by
      rcases hv with h | h
      · left; simpa [f] using congrArg f h
      · right; simpa [f] using congrArg f h
    rcases Int.natAbs_eq v with h | h
    · have hc : (v : ZMod 7) = (v.natAbs : ZMod 7) := by
        conv_lhs => rw [h]
        simp
      rwa [hc]
    · have hc : (v : ZMod 7) = -(v.natAbs : ZMod 7) := by
        conv_lhs => rw [h]
        simp
      rw [hc]
      rcases hv7 with e | e
      · right; rw [e]
      · left; rw [e, neg_neg]
  exact ⟨f r21, cast_pm x hx21, cast_pm y hy21, cast_pm z hz21⟩

private lemma zmod7_sq_eq (r s : ZMod 7) (h : 3 * s ^ 2 = 3 * r ^ 2) :
    s = r ∨ s = -r := by
  revert r s
  decide

private lemma zmod7_sum_forced (r a b c : ZMod 7) (hr : r ≠ 0)
    (ha : a = r ∨ a = -r) (hb : b = r ∨ b = -r) (hc : c = r ∨ c = -r)
    (hsum : a + b + c = 3 * r) :
    a = r ∧ b = r ∧ c = r := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact ⟨ha, hb, hc⟩
  all_goals
    exfalso
    rw [ha, hb, hc] at hsum
    clear ha hb hc
    revert r hr hsum
    decide

private lemma rot_good {n : ℕ} {r : ZMod 7} (hr : r ≠ 0)
    (h7all : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) →
      ∃ s : ZMod 7,
        ((a : ZMod 7) = s ∨ (a : ZMod 7) = -s) ∧
        ((b : ZMod 7) = s ∨ (b : ZMod 7) = -s) ∧
        ((c : ZMod 7) = s ∨ (c : ZMod 7) = -s))
    {x y z : ℤ} (hg : Good7 n r x y z) :
    ∃ x' y' z' : ℤ, Good7 n r x' y' z' ∧
      7 * x' = 3 * x - 2 * y + 6 * z ∧
      7 * y' = 6 * x + 3 * y - 2 * z ∧
      7 * z' = -2 * x + 6 * y + 3 * z := by
  obtain ⟨he, hx, hy, hz⟩ := hg
  have h7z : (7 : ZMod 7) = 0 := by decide
  have d1 : (7 : ℤ) ∣ 3 * x - 2 * y + 6 * z := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
    push_cast; rw [hx, hy, hz]; linear_combination r * h7z
  have d2 : (7 : ℤ) ∣ 6 * x + 3 * y - 2 * z := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
    push_cast; rw [hx, hy, hz]; linear_combination r * h7z
  have d3 : (7 : ℤ) ∣ -2 * x + 6 * y + 3 * z := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
    push_cast; rw [hx, hy, hz]; linear_combination r * h7z
  obtain ⟨x', hx'⟩ := d1
  obtain ⟨y', hy'⟩ := d2
  obtain ⟨z', hz'⟩ := d3
  have he' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h49 : (7 * x') ^ 2 + (7 * y') ^ 2 + (7 * z') ^ 2 = 49 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      rw [← hx', ← hy', ← hz']
      ring
    linarith
  have hsum : x' + y' + z' = x + y + z := by linarith
  obtain ⟨s, hs1, hs2, hs3⟩ := h7all x' y' z' he'
  have hsq : 3 * s ^ 2 = 3 * r ^ 2 := by
    have h1 : (x' : ZMod 7) ^ 2 + (y' : ZMod 7) ^ 2 + (z' : ZMod 7) ^ 2 = (n : ZMod 7) := by
      have := congrArg (fun t : ℤ => (t : ZMod 7)) he'
      simpa using this
    have h2 : (x : ZMod 7) ^ 2 + (y : ZMod 7) ^ 2 + (z : ZMod 7) ^ 2 = (n : ZMod 7) := by
      have := congrArg (fun t : ℤ => (t : ZMod 7)) he
      simpa using this
    have hsq_eq (v : ZMod 7) (hv : v = s ∨ v = -s) : v ^ 2 = s ^ 2 := by
      rcases hv with rfl | rfl <;> ring
    rw [hsq_eq _ hs1, hsq_eq _ hs2, hsq_eq _ hs3] at h1
    rw [hx, hy, hz] at h2
    linear_combination h1 - h2
  have hs_pm : s = r ∨ s = -r := zmod7_sq_eq r s hsq
  have to_r (v : ZMod 7) (hv : v = s ∨ v = -s) : v = r ∨ v = -r := by
    rcases hs_pm with rfl | rfl
    · exact hv
    · rcases hv with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg r)
  have hsumZ : (x' : ZMod 7) + (y' : ZMod 7) + (z' : ZMod 7) = 3 * r := by
    have := congrArg (fun t : ℤ => (t : ZMod 7)) hsum
    push_cast at this
    rw [this, hx, hy, hz]
    ring
  obtain ⟨hxr, hyr, hzr⟩ := zmod7_sum_forced r _ _ _ hr (to_r _ hs1) (to_r _ hs2) (to_r _ hs3) hsumZ
  exact ⟨x', y', z', ⟨he', hxr, hyr, hzr⟩, hx'.symm, hy'.symm, hz'.symm⟩

private lemma good_dvd_pow {n : ℕ} {r : ZMod 7} (hr : r ≠ 0)
    (h7all : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) →
      ∃ s : ZMod 7,
        ((a : ZMod 7) = s ∨ (a : ZMod 7) = -s) ∧
        ((b : ZMod 7) = s ∨ (b : ZMod 7) = -s) ∧
        ((c : ZMod 7) = s ∨ (c : ZMod 7) = -s)) :
    ∀ e : ℕ, ∀ x y z : ℤ, Good7 n r x y z → (7 : ℤ) ^ e ∣ (x - y) := by
  intro e
  induction e with
  | zero =>
    intro x y z _
    simp
  | succ e ih =>
    intro x y z hg
    obtain ⟨x1, y1, z1, hg1, hx1, hy1, _⟩ := rot_good hr h7all hg
    have hg_swap : Good7 n r x z y := ⟨by linarith only [hg.1], hg.2.1, hg.2.2.2, hg.2.2.1⟩
    obtain ⟨x2, z2, y2, hg2, hx2, _, hy2⟩ := rot_good hr h7all hg_swap
    have hg2' : Good7 n r x2 y2 z2 := ⟨by linarith only [hg2.1], hg2.2.1, hg2.2.2.2, hg2.2.2.1⟩
    have hd1 : (7 : ℤ) ^ e ∣ (x1 - y1) := ih x1 y1 z1 hg1
    have hd2 : (7 : ℤ) ^ e ∣ (x2 - y2) := ih x2 y2 z2 hg2'
    have hrel : 7 * ((x1 - y1) + (x2 - y2)) = 2 * (x - y) := by linarith
    have hd_mul : (7 : ℤ) ^ (e + 1) ∣ 2 * (x - y) := by
      rw [← hrel, pow_succ']
      exact mul_dvd_mul_left 7 (dvd_add hd1 hd2)
    have hcop : IsCoprime ((7 : ℤ) ^ (e + 1)) 2 :=
      (show IsCoprime (7 : ℤ) 2 from ⟨1, -3, by norm_num⟩).pow_left
    exact hcop.dvd_of_dvd_mul_left hd_mul

private lemma good_eq_xy {n : ℕ} {r : ZMod 7} (hr : r ≠ 0)
    (h7all : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) →
      ∃ s : ZMod 7,
        ((a : ZMod 7) = s ∨ (a : ZMod 7) = -s) ∧
        ((b : ZMod 7) = s ∨ (b : ZMod 7) = -s) ∧
        ((c : ZMod 7) = s ∨ (c : ZMod 7) = -s))
    {x y z : ℤ} (hg : Good7 n r x y z) : x = y := by
  by_contra hne
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  set m := (x - y).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hsub_ne
  have hd : (7 : ℤ) ^ m ∣ (x - y) := good_dvd_pow hr h7all m x y z hg
  have hdN : 7 ^ m ∣ m := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [m] using this
  have hle : 7 ^ m ≤ m := Nat.le_of_dvd hm_pos hdN
  have hlt : m < 7 ^ m := Nat.lt_pow_self (by decide : 1 < 7)
  omega

private lemma all_abs_eq {n : ℕ} (hn7 : (n : ZMod 7) ≠ 0)
    (h7all : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) →
      ∃ s : ZMod 7,
        ((a : ZMod 7) = s ∨ (a : ZMod 7) = -s) ∧
        ((b : ZMod 7) = s ∨ (b : ZMod 7) = -s) ∧
        ((c : ZMod 7) = s ∨ (c : ZMod 7) = -s))
    (x y z : ℤ) (he : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) :
    |x| = |y| ∧ |y| = |z| := by
  obtain ⟨r, hx, hy, hz⟩ := h7all x y z he
  have hr : r ≠ 0 := by
    intro hr0
    subst hr0
    apply hn7
    have h1 : (x : ZMod 7) ^ 2 + (y : ZMod 7) ^ 2 + (z : ZMod 7) ^ 2 = (n : ZMod 7) := by
      have := congrArg (fun t : ℤ => (t : ZMod 7)) he
      simpa using this
    rw [← h1]
    rcases hx with h | h <;> rcases hy with h' | h' <;> rcases hz with h'' | h'' <;>
      simp [h, h', h'']
  have mk_sign (v : ℤ) (hv : (v : ZMod 7) = r ∨ (v : ZMod 7) = -r) :
      ∃ s : ℤ, s ^ 2 = 1 ∧ |s * v| = |v| ∧ ((s * v : ℤ) : ZMod 7) = r := by
    rcases hv with h | h
    · exact ⟨1, by norm_num, by simp, by simp [h]⟩
    · exact ⟨-1, by norm_num, by simp, by simp [h]⟩
  obtain ⟨sx, hsx2, hsxa, hrx⟩ := mk_sign x hx
  obtain ⟨sy, hsy2, hsya, hry⟩ := mk_sign y hy
  obtain ⟨sz, hsz2, hsza, hrz⟩ := mk_sign z hz
  have hsq' : (sx * x) ^ 2 + (sy * y) ^ 2 + (sz * z) ^ 2 = (n : ℤ) := by
    linear_combination he + x ^ 2 * hsx2 + y ^ 2 * hsy2 + z ^ 2 * hsz2
  have hg1 : Good7 n r (sx * x) (sy * y) (sz * z) := ⟨hsq', hrx, hry, hrz⟩
  have hg2 : Good7 n r (sy * y) (sz * z) (sx * x) :=
    ⟨by linarith only [hsq'], hry, hrz, hrx⟩
  have e1 : sx * x = sy * y := good_eq_xy hr h7all hg1
  have e2 : sy * y = sz * z := good_eq_xy hr h7all hg2
  exact ⟨by rw [← hsxa, ← hsya, e1], by rw [← hsya, ← hsza, e2]⟩

private lemma quat_non_equal (p a b c d : ℤ)
    (hp_odd : p % 2 = 1) (hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p)
    (h1 : ¬ (b = c ∧ c = d)) (h2 : a ^ 2 + b * c + c * d + d * b ≠ 0) :
    ∃ X Y Z : ℤ, X ^ 2 + Y ^ 2 + Z ^ 2 = 3 * p ^ 2 ∧ ¬ (|X| = |Y| ∧ |Y| = |Z|) := by
  set X : ℤ := (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) + 2 * (b * c - a * d) + 2 * (b * d + a * c)
  set Y : ℤ := 2 * (b * c + a * d) + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) + 2 * (c * d - a * b)
  set Z : ℤ := 2 * (b * d - a * c) + 2 * (c * d + a * b) + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2)
  set S : ℤ := a ^ 2 + b * c + c * d + d * b with hSdef
  have hnorm : X ^ 2 + Y ^ 2 + Z ^ 2 = 3 * p ^ 2 := by
    rw [← hsum]
    dsimp [X, Y, Z]
    ring
  have hS : X + Y + Z = 4 * S - p := by
    rw [← hsum]
    dsimp [X, Y, Z, S]
    ring
  clear_value X Y Z
  refine ⟨X, Y, Z, hnorm, ?_⟩
  rintro ⟨hxy, hyz⟩
  have ey : Y ^ 2 = X ^ 2 := by rw [← sq_abs Y, ← sq_abs X, hxy]
  have ez : Z ^ 2 = X ^ 2 := by rw [← sq_abs Z, ← hyz, ← hxy, sq_abs X]
  have hx2 : X ^ 2 = p ^ 2 := by linarith only [hnorm, ey, ez]
  have hy2 : Y ^ 2 = p ^ 2 := by linarith only [ey, hx2]
  have hz2 : Z ^ 2 = p ^ 2 := by linarith only [ez, hx2]
  have hX : X = p ∨ X = -p := sq_eq_sq_iff_eq_or_eq_neg.mp hx2
  have hY : Y = p ∨ Y = -p := sq_eq_sq_iff_eq_or_eq_neg.mp hy2
  have hZ : Z = p ∨ Z = -p := sq_eq_sq_iff_eq_or_eq_neg.mp hz2
  rcases hX with eX | eX <;> rcases hY with eY | eY <;> rcases hZ with eZ | eZ
  · have hSp : S = p := by linarith only [hS, eX, eY, eZ]
    have hbcd : (b - c) ^ 2 + (c - d) ^ 2 + (d - b) ^ 2 = 0 := by
      rw [hSdef] at hSp
      linear_combination 2 * hsum - 2 * hSp
    have hbc : b = c := by nlinarith [sq_nonneg (b - c), sq_nonneg (c - d), sq_nonneg (d - b)]
    have hcd : c = d := by nlinarith [sq_nonneg (b - c), sq_nonneg (c - d), sq_nonneg (d - b)]
    exact h1 ⟨hbc, hcd⟩
  · have : 4 * S = 2 * p := by linarith only [hS, eX, eY, eZ]
    omega
  · have : 4 * S = 2 * p := by linarith only [hS, eX, eY, eZ]
    omega
  · have : S = 0 := by linarith only [hS, eX, eY, eZ]
    exact h2 this
  · have : 4 * S = 2 * p := by linarith only [hS, eX, eY, eZ]
    omega
  · have : S = 0 := by linarith only [hS, eX, eY, eZ]
    exact h2 this
  · have : S = 0 := by linarith only [hS, eX, eY, eZ]
    exact h2 this
  · have : 4 * S = -2 * p := by linarith only [hS, eX, eY, eZ]
    omega

private lemma prime_ne_sq {p t : ℕ} (hp : p.Prime) (h : p = t ^ 2) : False := by
  have hd : t ∣ p := ⟨t, by simpa [pow_two] using h⟩
  rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
  · simp at h; exact hp.ne_one h
  · have := hp.two_le; nlinarith

private lemma exists_non_equal_3sq_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ X Y Z : ℤ, X ^ 2 + Y ^ 2 + Z ^ 2 = 3 * (p : ℤ) ^ 2 ∧ ¬ (|X| = |Y| ∧ |Y| = |Z|) := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares p
  have hp_oddN : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hp_odd : (p : ℤ) % 2 = 1 := by exact_mod_cast hp_oddN
  have hsumZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (p : ℤ) := by
    exact_mod_cast habcd
  by_cases hbcd : b = c ∧ c = d
  · rcases hbcd with ⟨rfl, rfl⟩
    have hb_ne : b ≠ 0 := by
      intro hb0; subst hb0
      exact prime_ne_sq hp (by linarith : p = a ^ 2)
    have hsum' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (b : ℤ) ^ 2 + (-(b : ℤ)) ^ 2 = (p : ℤ) := by
      linarith
    refine quat_non_equal (p : ℤ) (a : ℤ) (b : ℤ) (b : ℤ) (-(b : ℤ)) hp_odd hsum' ?_ ?_
    · rintro ⟨_, hneg⟩
      omega
    · intro hz
      have hab : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by linarith
      have haeq : a = b := by
        have : (a : ℤ) = (b : ℤ) ∨ (a : ℤ) = -(b : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hab
        omega
      subst haeq
      omega
  · refine quat_non_equal (p : ℤ) (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) hp_odd hsumZ ?_ ?_
    · rintro ⟨hbc, hcd⟩
      exact hbcd ⟨by exact_mod_cast hbc, by exact_mod_cast hcd⟩
    · intro hz
      have hzN : a ^ 2 + b * c + c * d + d * b = 0 := by exact_mod_cast hz
      have ha0 : a = 0 := by nlinarith
      have hbc0 : b * c = 0 := by omega
      have hcd0 : c * d = 0 := by omega
      have hdb0 : d * b = 0 := by omega
      subst ha0
      rcases mul_eq_zero.mp hbc0 with rfl | rfl
      · rcases mul_eq_zero.mp hcd0 with rfl | rfl
        · exact prime_ne_sq hp (by linarith : p = d ^ 2)
        · exact prime_ne_sq hp (by linarith : p = c ^ 2)
      · rcases mul_eq_zero.mp hdb0 with rfl | rfl
        · exact prime_ne_sq hp (by linarith : p = b ^ 2)
        · exact prime_ne_sq hp (by linarith : p = d ^ 2)

end OMA.P_oeis_a375204_R3_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a375204_R3_H1_R1.H1 := by
  unfold OMA.R_oeis_a375204_R3_H1_R1.H1
  intro n hn h4 _ _ _ _ _ h7 _ _ _ _ _ h21
  by_cases hex : ∃ x : ℕ, ∃ y z : ℤ, (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2
  · exfalso
    obtain ⟨x0, y0, z0, he0⟩ := hex
    have hn7 : (n : ZMod 7) ≠ 0 := by
      intro hz
      have hd : 7 ∣ n := (ZMod.natCast_eq_zero_iff n 7).mp hz
      have hm : n % 7 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    have h7all := OMA.P_oeis_a375204_R3_H1_R1_H1.zmod21_to_zmod7 h21
    obtain ⟨hxy0, hyz0⟩ := OMA.P_oeis_a375204_R3_H1_R1_H1.all_abs_eq hn7 h7all (x0 : ℤ) y0 z0 he0.symm
    have hn3 : n = 3 * x0 ^ 2 := by
      have ey : y0 ^ 2 = (x0 : ℤ) ^ 2 := by rw [← sq_abs y0, ← hxy0, sq_abs]
      have ez : z0 ^ 2 = (x0 : ℤ) ^ 2 := by rw [← sq_abs z0, ← hyz0, ← hxy0, sq_abs]
      have : (n : ℤ) = 3 * (x0 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have hx0_ne1 : x0 ≠ 1 := by intro h1; subst h1; omega
    have hx0_ne0 : x0 ≠ 0 := by intro h0; subst h0; omega
    let p := x0.minFac
    have hp : p.Prime := Nat.minFac_prime hx0_ne1
    have hp_dvd : p ∣ x0 := Nat.minFac_dvd x0
    obtain ⟨m, hm⟩ := hp_dvd
    have hm_ne0 : m ≠ 0 := by intro h0; subst h0; simp at hm; exact hx0_ne0 hm
    have hp2 : p ≠ 2 := by
      intro h2
      apply h4
      refine ⟨3 * m ^ 2, ?_⟩
      rw [hn3, hm, h2]
      ring
    obtain ⟨X, Y, Z, hXYZ, hne⟩ :=
      OMA.P_oeis_a375204_R3_H1_R1_H1.exists_non_equal_3sq_of_odd_prime hp hp2
    have hscaled : ((m : ℤ) * X) ^ 2 + ((m : ℤ) * Y) ^ 2 + ((m : ℤ) * Z) ^ 2 = (n : ℤ) := by
      have h1 : (n : ℤ) = 3 * ((p : ℤ) * (m : ℤ)) ^ 2 := by
        rw [hn3, hm]; push_cast; ring
      linear_combination (m : ℤ) ^ 2 * hXYZ - h1
    obtain ⟨heq1, heq2⟩ :=
      OMA.P_oeis_a375204_R3_H1_R1_H1.all_abs_eq hn7 h7all ((m : ℤ) * X) ((m : ℤ) * Y) ((m : ℤ) * Z) hscaled
    have hm_abs : (0 : ℤ) < |(m : ℤ)| := abs_pos.mpr (by exact_mod_cast hm_ne0)
    rw [abs_mul, abs_mul] at heq1 heq2
    exact hne ⟨mul_left_cancel₀ hm_abs.ne' heq1, mul_left_cancel₀ hm_abs.ne' heq2⟩
  · have ha : OMA.S_oeis_a375204.a n = -1 := by
      unfold OMA.S_oeis_a375204.a
      simp [hex]
    simp [ha]
