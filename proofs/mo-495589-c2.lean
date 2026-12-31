import OMAStatements.S_mo_495589_c2

open OMA.S_mo_495589_c2

private def s (k a : ℕ) := a + a ^ k

private theorem den_test (a b : ℕ) (hb : b ≠ 0) :
    ((a : ℚ) / b).den = 1 ↔ b ∣ a := by
  constructor
  · intro h
    have hz := (Rat.den_eq_one_iff _).mp h
    have he : (a : ℚ) = (((a : ℚ) / b).num : ℚ) * b :=
      (div_eq_iff (by exact_mod_cast hb)).mp hz.symm
    have hi : (a : ℤ) = ((a : ℚ) / b).num * (b : ℤ) := by exact_mod_cast he
    exact_mod_cast (show (b : ℤ) ∣ (a : ℤ) from ⟨_, hi.trans (mul_comm _ _)⟩)
  · intro h
    rw [← Nat.cast_div h (by exact_mod_cast hb)]
    simp

private theorem cast_shift {m d l : ℕ} (h : m ∣ d) :
    ((l % d : ℕ) : ZMod m) = (l : ZMod m) := by
  have hd : (d : ZMod m) = 0 := by rw [ZMod.natCast_eq_zero_iff]; exact h
  have he := congrArg (fun n : ℕ => (n : ZMod m)) (Nat.mod_add_div l d)
  push_cast at he
  simpa [hd] using he

private theorem wrap_pow {p : ℕ} (d k : ℕ) (hd : 0 < d) (hk : 1 ≤ k)
    (a : ZMod p) (ha : a = 0 ∨ a ^ d = 1) :
    a ^ k = a ^ ((k - 1) % d + 1) := by
  obtain rfl | ha := ha
  · simp [zero_pow (by omega : k ≠ 0)]
  · have he : k = ((k - 1) % d + 1) + d * ((k - 1) / d) := by
      have := Nat.mod_add_div (k - 1) d
      omega
    conv_lhs => rw [he]
    simp [pow_add, pow_mul, ha]

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem cyc3 (a : ZMod 3) : a = 0 ∨ a ^ 4 = 1 := by
  by_cases h : a = 0
  · exact Or.inl h
  · exact Or.inr (by rw [show 4 = 2 * 2 by decide, pow_mul,
      show a ^ 2 = 1 from ZMod.pow_card_sub_one_eq_one h, one_pow])

private theorem cyc5 (a : ZMod 5) : a = 0 ∨ a ^ 4 = 1 := by
  by_cases h : a = 0
  · exact Or.inl h
  · exact Or.inr (ZMod.pow_card_sub_one_eq_one h)

private def f {p : ℕ} (e : ℕ) (a : ZMod p) := a + a ^ e

private def xmod {p : ℕ} (e : ℕ) (l : ZMod p) := f e l * (((p + 1) / 2 : ℕ) : ZMod p)
private def ymod (e : ℕ) (l : ZMod 5) := f e (xmod e l) * 4
private def zmod (e : ℕ) (l : ZMod 5) := f e (ymod e l) * 2

private theorem table (r : Fin 4) (a : Fin 15) :
    (f (r.val + 1) (xmod (r.val + 1) (a.val : ZMod 3)) ≠ 0 ↔
      ((r.val + 1) % 2 = 1 ∧ (a.val % 3 = 1 ∨ a.val % 3 = 2)) ∨
        ((r.val + 1) % 2 = 0 ∧ a.val % 3 = 1)) ∧
    ((f (r.val + 1) (xmod (r.val + 1) (a.val : ZMod 3)) = 0 ∧
        f (r.val + 1) (zmod (r.val + 1) (a.val : ZMod 5)) ≠ 0) ↔
      ((r.val + 1) % 4 = 1 ∧ (a.val = 3 ∨ a.val = 6 ∨ a.val = 9 ∨ a.val = 12)) ∨
        ((r.val + 1) % 4 = 0 ∧ (a.val = 3 ∨ a.val = 6 ∨ a.val = 8 ∨ a.val = 11))) := by
  simp only [← ZMod.val_eq_zero]
  revert r a
  decide

private theorem cast_s {p : ℕ} (k a : ℕ) (hk : 1 ≤ k)
    (hp : ∀ a : ZMod p, a = 0 ∨ a ^ 4 = 1) :
    (s k a : ZMod p) = f ((k - 1) % 4 + 1) (a : ZMod p) := by
  simp only [s, Nat.cast_add, Nat.cast_pow, f, wrap_pow 4 k (by decide) hk _ (hp _)]

private theorem wone (l j : ℕ) : weighted 1 l j = (l : ℚ) * 2 ^ j / (j + 1) := by
  induction j with
  | zero => simp [weighted]
  | succ j ih =>
    rw [weighted, pow_one, ih, pow_succ]
    have hn : (j : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    <;> ring

private theorem wone_den (l n : ℕ) (hn : 0 < n) :
    (weighted 1 l (n - 1)).den = 1 ↔ n ∣ l * 2 ^ (n - 1) := by
  rw [wone]
  have he : n - 1 + 1 = n := by omega
  have hc : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast he
  rw [hc]
  simpa using den_test (l * 2 ^ (n - 1)) n (by omega)

private theorem unbounded (B : ℕ) :
    ∃ k l n : ℕ, 1 ≤ k ∧ 2 ≤ l ∧ B < n ∧ firstFailure k l n := by
  let l := (B + 2).factorial
  have hl : 2 ≤ l := by
    have h : 2 ∣ l := Nat.dvd_factorial (by decide) (by omega)
    exact Nat.le_of_dvd (Nat.factorial_pos _) h
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (l + 1)
  have hbad : (weighted 1 l (p - 1)).den ≠ 1 := by
    intro hden
    have h := (wone_den l p hprime.pos).mp hden
    rcases hprime.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (Nat.factorial_pos (B + 2)) h
      omega
    · have htwo := hprime.dvd_of_dvd_pow h
      have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
  let P := fun n : ℕ => 0 < n ∧ (weighted 1 l (n - 1)).den ≠ 1
  have hex : ∃ n, P n := ⟨p, hprime.pos, hbad⟩
  obtain ⟨hn, hden⟩ := Nat.find_spec hex
  refine ⟨1, l, Nat.find hex, le_rfl, hl, ?_, hn, hden, ?_⟩
  · by_contra! hh
    apply hden
    rw [wone_den l _ hn]
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial hn (by omega)) _
  · intro j hj hjn
    by_contra h
    exact Nat.find_min hex hjn ⟨hj, h⟩

theorem OMA.solution : type_of% @OMA.S_mo_495589_c2.main := by
  refine ⟨?_, unbounded⟩
  intro k l hk hl
  let e := (k - 1) % 4 + 1
  let x := s k l / 2
  let y := 2 * s k x / 3
  let z := 3 * s k y / 4
  have even_s (a : ℕ) : 2 ∣ s k a := by
    rw [← ZMod.natCast_eq_zero_iff]
    change (s k a : ZMod 2) = 0
    rw [s, Nat.cast_add, Nat.cast_pow]
    generalize (a : ZMod 2) = b
    fin_cases b
    · change (0 : ZMod 2) + 0 ^ k = 0
      simp [zero_pow (by omega : k ≠ 0)]
    · change (1 : ZMod 2) + 1 ^ k = 0
      rw [one_pow]
      decide
  have wx : weighted k l 1 = x := by
    rw [weighted]
    change _ = (((s k l) / 2 : ℕ) : ℚ)
    rw [Nat.cast_div (even_s l) (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num [s, weighted]
  have wy : weighted k l 2 = ((2 * s k x : ℕ) : ℚ) / 3 := by
    rw [weighted, wx]
    norm_num [s]
  have dy : (weighted k l 2).den = 1 ↔ 3 ∣ 2 * s k x := by
    rw [wy]
    exact den_test _ 3 (by decide)
  have wy' (h : (weighted k l 2).den = 1) : weighted k l 2 = y := by
    rw [wy, show (y : ℚ) = _ from Nat.cast_div (dy.mp h) (by norm_num)]
    rfl
  have hz (h : (weighted k l 2).den = 1) : 4 ∣ 3 * s k y := by
    have hy : 3 * y = 2 * s k x := by
      rw [Nat.mul_comm, Nat.div_mul_cancel (dy.mp h)]
    have h4 : 4 ∣ 3 * y := by
      rw [hy]
      obtain ⟨t, ht⟩ := even_s x
      exact ⟨t, by omega⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [s, mul_add, pow_succ]
    exact dvd_add h4 (by
      rw [mul_comm (y ^ j), ← mul_assoc]
      exact dvd_mul_of_dvd_left h4 _)
  have wz (h : (weighted k l 2).den = 1) : weighted k l 3 = z := by
    rw [weighted, wy' h]
    change _ = (((3 * s k y) / 4 : ℕ) : ℚ)
    rw [Nat.cast_div (hz h) (by norm_num : (4 : ℚ) ≠ 0)]
    norm_num [s]
  have dw (h : (weighted k l 2).den = 1) :
      (weighted k l 4).den = 1 ↔ 5 ∣ 4 * s k z := by
    have hw : weighted k l 4 = ((4 * s k z : ℕ) : ℚ) / 5 := by
      rw [weighted, wz h]
      norm_num [s]
    rw [hw]
    exact den_test _ 5 (by decide)
  have x3 : (x : ZMod 3) = xmod e l := by
    dsimp only [x]
    rw [Nat.cast_div (even_s l) (by decide : (2 : ZMod 3) ≠ 0), cast_s k l hk cyc3]
    change f e (l : ZMod 3) / 2 = f e (l : ZMod 3) * 2
    apply (div_eq_iff (by decide : (2 : ZMod 3) ≠ 0)).mpr
    rw [mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, mul_one]
  have x5 : (x : ZMod 5) = xmod e l := by
    dsimp only [x]
    rw [Nat.cast_div (even_s l) (by decide : (2 : ZMod 5) ≠ 0), cast_s k l hk cyc5]
    change f e (l : ZMod 5) / 2 = f e (l : ZMod 5) * 3
    apply (div_eq_iff (by decide : (2 : ZMod 5) ≠ 0)).mpr
    rw [mul_assoc, show (3 : ZMod 5) * 2 = 1 by decide, mul_one]
  have y5 (h : (weighted k l 2).den = 1) : (y : ZMod 5) = ymod e l := by
    dsimp only [y]
    rw [Nat.cast_div (dy.mp h) (by decide : (3 : ZMod 5) ≠ 0),
      Nat.cast_mul, cast_s k x hk cyc5, x5, ymod]
    change 2 * f e (xmod e (l : ZMod 5)) / 3 = _
    apply (div_eq_iff (by decide : (3 : ZMod 5) ≠ 0)).mpr
    rw [mul_assoc, show (4 : ZMod 5) * 3 = 2 by decide, mul_comm]
  have z5 (h : (weighted k l 2).den = 1) : (z : ZMod 5) = zmod e l := by
    dsimp only [z]
    rw [Nat.cast_div (hz h) (by decide : (4 : ZMod 5) ≠ 0), Nat.cast_mul,
      cast_s k y hk cyc5, y5 h, zmod]
    change 3 * f e (ymod e (l : ZMod 5)) / 4 = _
    apply (div_eq_iff (by decide : (4 : ZMod 5) ≠ 0)).mpr
    rw [mul_assoc, show (2 : ZMod 5) * 4 = 3 by decide, mul_comm]
  have dy' : (weighted k l 2).den = 1 ↔ f e (xmod e (l : ZMod 3)) = 0 := by
    rw [dy, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, cast_s k x hk cyc3, x3, mul_eq_zero]
    norm_num [show (2 : ZMod 3) ≠ 0 by decide]
    rfl
  have dw' (h : (weighted k l 2).den = 1) :
      (weighted k l 4).den = 1 ↔ f e (zmod e (l : ZMod 5)) = 0 := by
    rw [dw h, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, cast_s k z hk cyc5, z5 h, mul_eq_zero]
    norm_num [show (4 : ZMod 5) ≠ 0 by decide]
    rfl
  have h0 : (weighted k l 0).den = 1 := by simp [weighted]
  have h1 : (weighted k l 1).den = 1 := by simp [wx]
  have ff3 : firstFailure k l 3 ↔ (weighted k l 2).den ≠ 1 := by
    simp only [firstFailure, Nat.reduceSub]
    refine ⟨fun h => h.2.1, fun h => ⟨by decide, h, ?_⟩⟩
    intro j hj hj'
    interval_cases j <;> assumption
  have ff5 : firstFailure k l 5 ↔
      (weighted k l 2).den = 1 ∧ f e (zmod e (l : ZMod 5)) ≠ 0 := by
    constructor
    · rintro ⟨_, h, hp⟩
      have h3 := hp 3 (by decide) (by decide)
      exact ⟨h3, fun hh => h ((dw' h3).mpr hh)⟩
    · rintro ⟨h3, h⟩
      refine ⟨by decide, fun hh => h ((dw' h3).mp hh), ?_⟩
      have h4 : (weighted k l 3).den = 1 := by simp [wz h3]
      intro j hj hj'
      interval_cases j <;> assumption
  have ek : e % 4 = k % 4 := by
    have := Nat.mod_add_div (k - 1) 4
    omega
  have ek2 : e % 2 = k % 2 := by omega
  have la : l % 15 % 3 = l % 3 := by omega
  obtain ⟨t3, t5⟩ := table ⟨(k - 1) % 4, Nat.mod_lt _ (by decide)⟩
    ⟨l % 15, Nat.mod_lt _ (by decide)⟩
  change (_ ↔ (e % 2 = 1 ∧ (_ ∨ _)) ∨ (e % 2 = 0 ∧ _)) at t3
  change (_ ↔ (e % 4 = 1 ∧ (_ ∨ _ ∨ _ ∨ _)) ∨ (e % 4 = 0 ∧ (_ ∨ _ ∨ _ ∨ _))) at t5
  rw [cast_shift (by decide : 3 ∣ 15), ek2, la] at t3
  rw [cast_shift (by decide : 3 ∣ 15), cast_shift (by decide : 5 ∣ 15), ek] at t5
  rw [ff3, ne_eq, dy', ff5, dy']
  exact ⟨t3, t5⟩
