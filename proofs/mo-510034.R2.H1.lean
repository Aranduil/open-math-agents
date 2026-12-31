import OMAReductions.R_mo_510034_R2

/-
# Proof of `mo-510034.R2.H1`: Base-Three Fermat Quotient Harmonic Sum Identity

With `a x = (3 * x) % q`, `b x = (3 * x) / q`, the map `a` permutes `Ico 1 q`. Summing
`(a x) ^ (q - 1)` modulo `q ^ 2` and using `3 ^ (q - 1) ≡ 1` gives `∑ b x * (a x) ^ (q - 2) = 0`
modulo `q`, i.e. `∑ b x * (a x)⁻¹ = 0`. Pairing the term `y` of the target sum with `q - y` and
substituting `y = a x` turns twice the target into `∑ (b x - 1) * (a x)⁻¹ = 0`.
-/

open Finset in
theorem OMA.solution : OMA.R_mo_510034_R2.H1 := by
  intro q hq h5 hf
  have : Fact q.Prime := ⟨hq⟩
  have c3 : q.Coprime 3 := (Nat.coprime_primes hq Nat.prime_three).2 (by omega)
  have h3 : q % 3 ≠ 0 := fun h => by
    have := c3.symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero h)
    omega
  have nz : ∀ y ∈ Ico 1 q, (y : ZMod q) ≠ 0 := fun y hy =>
    (ZMod.natCast_eq_zero_iff _ _).not.2
      (Nat.not_dvd_of_pos_of_lt (mem_Ico.1 hy).1 (mem_Ico.1 hy).2)
  have maps : ∀ x ∈ Ico 1 q, 3 * x % q ∈ Ico 1 q := fun x hx => by
    rw [mem_Ico] at hx ⊢
    exact ⟨Nat.pos_of_ne_zero fun h => Nat.not_dvd_of_pos_of_lt hx.1 hx.2
      (c3.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h)), Nat.mod_lt _ hq.pos⟩
  have perm (n) (g : ℕ → ZMod n) : ∑ x ∈ Ico 1 q, g (3 * x % q) = ∑ x ∈ Ico 1 q, g x := by
    have inj : Set.InjOn (fun x => 3 * x % q) (Ico 1 q) := fun x hx y hy h =>
      (Nat.ModEq.cancel_left_of_coprime c3 h).eq_of_lt_of_lt (mem_Ico.1 hx).2 (mem_Ico.1 hy).2
    have img : (Ico 1 q).image (fun x => 3 * x % q) = Ico 1 q :=
      eq_of_subset_of_card_le (image_subset_iff.2 maps) (card_image_of_injOn inj).ge
    conv_rhs => rw [← img, sum_image inj]
  have h1 : (3 : ZMod (q ^ 2)) ^ (q - 1) = 1 := mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 hf
  have e (x : ℕ) : ((3 * x % q : ℕ) : ZMod (q ^ 2)) ^ (q - 1) = (x : ZMod (q ^ 2)) ^ (q - 1)
      + q * ((3 * x / q : ℕ) * ((3 * x % q : ℕ) : ZMod (q ^ 2)) ^ (q - 1 - 1)) := by
    have q2 : (q : ZMod (q ^ 2)) ^ 2 = 0 := mod_cast ZMod.natCast_self (q ^ 2)
    have h := sq_dvd_add_pow_sub_sub (q * (3 * x / q : ℕ) : ZMod (q ^ 2)) (3 * x % q : ℕ) (q - 1)
    rw [mul_pow, q2, zero_mul, zero_dvd_iff, Nat.cast_pred hq.pos, ← Nat.cast_mul, ← Nat.cast_add,
      Nat.mod_add_div, Nat.cast_mul, mul_pow, Nat.cast_ofNat, h1, one_mul] at h
    push_cast at h
    linear_combination -h
      - (3 * x / q : ℕ) * ((3 * x % q : ℕ) : ZMod (q ^ 2)) ^ (q - 1 - 1) * q2
  have key : ((q * ∑ x ∈ Ico 1 q, 3 * x / q * (3 * x % q) ^ (q - 1 - 1) : ℕ) : ZMod (q ^ 2)) = 0 := by
    have := sum_congr rfl fun x (_ : x ∈ Ico 1 q) => e x
    rw [sum_add_distrib, perm _ fun y => (y : ZMod (q ^ 2)) ^ (q - 1), ← mul_sum, left_eq_add] at this
    exact_mod_cast this
  rw [ZMod.natCast_eq_zero_iff, sq, Nat.mul_dvd_mul_iff_left hq.pos, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sum] at key
  have S : ∑ x ∈ Ico 1 q, ((3 * x / q : ℕ) : ZMod q) * ((3 * x % q : ℕ) : ZMod q)⁻¹ = 0 := by
    rw [← key]
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      inv_eq_of_mul_eq_one_right (b := ((3 * x % q : ℕ) : ZMod q) ^ (q - 1 - 1))]
    rw [← pow_succ', show q - 1 - 1 + 1 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (nz _ (maps x hx))
  have two : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have refl (f : ℕ → ZMod q) : ∑ x ∈ Ico 1 q, (f x + f (q - x)) = 2 * ∑ x ∈ Ico 1 q, f x := by
    rw [sum_add_distrib, sum_Ico_reflect f 1 q.le_succ]
    simp [two_mul]
  have neg : ∀ x ∈ Ico 1 q, ((q - x : ℕ) : ZMod q) = -x := fun x hx => by
    simp [Nat.cast_sub (mem_Ico.1 hx).2.le]
  have inv0 : ∑ x ∈ Ico 1 q, (x : ZMod q)⁻¹ = 0 := by
    refine (mul_eq_zero.1 ((refl _).symm.trans (sum_eq_zero fun x hx => ?_))).resolve_left two
    rw [neg x hx, inv_neg, add_neg_cancel]
  rw [sum_filter]
  refine (mul_eq_zero.1 ((refl _).symm.trans ?_)).resolve_left two
  refine (perm q fun y => (if y % 3 = q % 3 then (y : ZMod q)⁻¹ else 0)
    + if (q - y) % 3 = q % 3 then ((q - y : ℕ) : ZMod q)⁻¹ else 0).symm.trans ?_
  rw [sum_congr rfl (g := fun x => ((3 * x / q : ℕ) : ZMod q) * ((3 * x % q : ℕ) : ZMod q)⁻¹
    - ((3 * x % q : ℕ) : ZMod q)⁻¹) fun x hx => ?_,
    sum_sub_distrib, S, perm q fun y => (y : ZMod q)⁻¹, inv0, sub_zero]
  rw [neg _ (maps x hx), inv_neg]
  rw [mem_Ico] at hx
  have hb : 3 * x / q < 3 := Nat.div_lt_of_lt_mul (by omega)
  have := Nat.mod_add_div (3 * x) q
  have := Nat.mod_lt (3 * x) hq.pos
  generalize 3 * x % q = a, 3 * x / q = b at *
  interval_cases b <;> split_ifs <;> first | omega | (push_cast; ring)
