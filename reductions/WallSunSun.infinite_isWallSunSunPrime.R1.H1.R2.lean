import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1

/-! Even binomial coefficients and two bands of additive frequencies. -/
-- Credit: @kumagi
namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R2

open OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1 Finset Filter

theorem binet (n : ℕ) (x : ℝ) (hx : x^2 = 5) :
    (x+1)^n + (-x+1)^n = 2^n * (lucasNumber n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucasNumber, LucasSequence.V]
  | one => norm_num [lucasNumber, LucasSequence.V]; ring
  | more k h0 h1 =>
    have hr : lucasNumber (k+2) = lucasNumber (k+1) + lucasNumber k := by
      simp [lucasNumber, LucasSequence.V]
    rw [hr,Int.cast_add]
    linear_combination (norm := ring_nf)
      2 * h1 + 4 * h0 + ((x+1)^k + (-x+1)^k) * hx

theorem parity_term (i : ℕ) (x : ℝ) (hx : x^2 = 5) :
    x^i + (-x)^i - (1^i + (-1)^i) =
      if Even i then 2*(5^(i/2)-1) else 0 := by
  rcases Nat.even_or_odd i with he|ho
  · rw [if_pos he,he.neg_pow,he.neg_pow,one_pow]
    obtain ⟨j,hj⟩ := he
    rw [hj, ← two_mul j, pow_mul, hx, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho),ho.neg_pow,ho.neg_pow]
    ring

theorem identity {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (2:ℤ)^p * (lucasNumber p - 1) = 2 * p *
      (∑ i ∈ range (p+1), if Even i then
        ((p.choose i / p : ℕ) : ℤ) * (5^(i/2) - 1) else 0) := by
  let x := Real.sqrt 5
  have hx : x^2 = 5 := Real.sq_sqrt (by norm_num)
  apply Int.cast_injective (α := ℝ)
  push_cast
  have h : (2:ℝ)^p * ((lucasNumber p : ℝ)-1) =
      ((x+1)^p + (-x+1)^p) - (((1:ℝ)+1)^p + (-1+1)^p) := by
    rw [binet p x hx,neg_add_cancel,zero_pow hp.ne_zero,one_add_one_eq_two]
    ring
  rw [h,add_pow,add_pow,add_pow,add_pow,← sum_add_distrib,← sum_add_distrib,
    ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp only [one_pow, mul_one]
  have hterm := parity_term i x hx
  rw [one_pow] at hterm
  by_cases he : Even i
  · rw [if_pos he] at hterm
    simp only [if_pos he]
    by_cases h0 : i = 0
    · subst i; norm_num
    have hil : i < p := by
      have hne : i ≠ p := fun h => Nat.not_even_iff_odd.mpr ho (h ▸ he)
      omega
    have hdiv : (p.choose i : ℝ) = (p : ℝ) * ((p.choose i / p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hp.dvd_choose_self h0 hil)).symm
    simp only [← Int.natCast_ediv, Int.cast_natCast]
    rw [hdiv]
    linear_combination ((p:ℝ) * ((p.choose i / p : ℕ) : ℝ)) * hterm
  · rw [if_neg he] at hterm
    simp only [if_neg he]
    linear_combination (p.choose i : ℝ) * hterm

theorem row {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : (p.choose (k+1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) hk)
    have he : p.choose (k+1) = (p-1).choose k + (p-1).choose (k+1) := by
      simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos] using
        Nat.choose_succ_succ (p-1) k
    rw [he,Nat.cast_add,ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

theorem harmonic {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (((∑ i ∈ range (p+1), if Even i then
        ((p.choose i / p : ℕ) : ℤ) * (5^(i/2) - 1) else 0) : ℤ) : ZMod p) =
      ∑ i ∈ range (p+1), if Even i then
        ((1 : ZMod p)-5^(i/2)) * (i : ZMod p)⁻¹ else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  split_ifs with he
  · by_cases hi0 : i = 0
    · simp [hi0]
    have hil : i < p := by
      have hle := mem_range.mp hi
      have hne : i ≠ p := fun h => Nat.not_even_iff_odd.mpr ho (h ▸ he)
      omega
    have hne : (i : ZMod p) ≠ 0 := fun h =>
      hil.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h))
    have hid : (p.choose i / p) * i = (p-1).choose (i-1) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc, Nat.mul_div_cancel' (hp.dvd_choose_self hi0 hil)]
      symm
      simpa only [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel (show 1 ≤ i by omega)] using
        Nat.add_one_mul_choose_eq (p-1) (i-1)
    have hodd : Odd (i-1) := by
      obtain ⟨k,hk⟩ := he
      exact ⟨k-1,by omega⟩
    have hc : ((p.choose i / p : ℕ) : ZMod p) * (i : ZMod p) = -1 := by
      rw [← Nat.cast_mul,hid,row hp _ (by omega),hodd.neg_one_pow]
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,
      Int.cast_one,← div_eq_mul_inv,eq_div_iff hne]
    linear_combination (5^(i/2)-1)*hc
  · simp

theorem to_wss {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hz : (((∑ i ∈ range (p+1), if Even i then
        ((p.choose i / p : ℕ) : ℤ) * (5^(i/2) - 1) else 0) : ℤ) : ZMod p) = 0) :
    IsWallSunSunPrime p := by
  refine ⟨hp,Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)⟩
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd'
    omega
  apply hpr.pow_dvd_of_dvd_mul_left 2 (show ¬(p:ℤ) ∣ 2^p from
    fun h => hne (hpr.dvd_of_dvd_pow h))
  rw [identity hp (hp.odd_of_ne_two (by omega))]
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [hm]
  exact ⟨2*m,by ring⟩

/-- The truncated logarithm detects precisely the desired primes. -/
theorem criterion {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    IsWallSunSunPrime p ↔
    (∑ i ∈ range (p+1), if Even i then
       ((1 : ZMod p)-5^(i/2)) * (i : ZMod p)⁻¹ else 0) = 0 := by
  have ho := hp.odd_of_ne_two (by omega)
  rw [← harmonic hp ho]
  refine ⟨?_,to_wss hp h5⟩
  intro hw
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd'
    omega
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hw.lucasNumber_modeq.symm
  have hid := identity hp ho
  rw [hu,mul_comm 2 (p:ℤ),mul_assoc (p:ℤ) 2] at hid
  apply (hpr.dvd_mul.mp _).resolve_left hne
  refine ⟨2^p*u,?_⟩
  apply mul_left_cancel₀ hpr.ne_zero
  rw [← hid]
  ring

/-- Each band receives half the contribution at frequency zero.
For a nonzero argument their combined contribution vanishes. -/
theorem cancel {p : ℕ} [NeZero p] (z : ZMod p) (hz : z ≠ 0)
    (f : ZMod p → Prop) [DecidablePred f] :
    (1/2 + (∑ a ∈ (univ.erase (0 : ZMod p)).filter f,
      (ZMod.stdAddChar (a*z)).re)) / p +
    (1/2 + (∑ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => ¬ f a),
      (ZMod.stdAddChar (a*z)).re)) / p = 0 := by
  have h := AddChar.sum_mulShift z (ZMod.isPrimitive_stdAddChar p)
  rw [if_neg hz,Nat.cast_zero] at h
  have hh := congrArg Complex.re h
  rw [Complex.re_sum,Complex.zero_re,
    ← add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_mul,
    AddChar.map_zero_eq_one,Complex.one_re] at hh
  rw [← add_div,add_add_add_comm, sum_filter_add_sum_filter_not]
  rw [show (1:ℝ)/2+1/2=1 by norm_num, hh,zero_div]

/-- Positive compensated outer band on arbitrarily long prime intervals. -/
def H1 : Prop := ∀ B ≥ 5, ∀ L : ℕ, ∃ X ≥ L,
    0 < ∑ t ∈ (Icc B X).filter (fun t => (t+1).Prime),
      let p := t+1
      let Q : ZMod p := ∑ i ∈ range (p+1), if Even i then
        ((1 : ZMod p)-5^(i/2)) * (i : ZMod p)⁻¹ else 0
      let freq := fun a : ZMod p => 4*a.val < p ∨ 3*p < 4*a.val
      (1/2 + (∑ a ∈ (univ.erase (0 : ZMod p)).filter freq,
        (ZMod.stdAddChar (a * Q)).re)) / p

/-- Eventually nonnegative compensated middle band. -/
def H2 : Prop := ∀ B ≥ 5, ∀ᶠ X : ℕ in atTop,
    0 ≤ ∑ t ∈ (Icc B X).filter (fun t => (t+1).Prime),
      let p := t+1
      let Q : ZMod p := ∑ i ∈ range (p+1), if Even i then
        ((1 : ZMod p)-5^(i/2)) * (i : ZMod p)⁻¹ else 0
      let freq := fun a : ZMod p => 4*a.val < p ∨ 3*p < 4*a.val
      (1/2 + (∑ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => ¬ freq a),
        (ZMod.stdAddChar (a * Q)).re)) / p

theorem main : H1 → H2 → OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1.H1 := by
  intro h1 h2 B
  let b := max B 5
  have hb : 5 ≤ b := le_max_right _ _
  obtain ⟨L,hL⟩ := eventually_atTop.mp (h2 b hb)
  obtain ⟨X,hX,hpos⟩ := h1 b hb L
  have h := add_pos_of_pos_of_nonneg hpos (hL X hX)
  rw [← sum_add_distrib] at h
  by_contra hn
  apply h.ne'
  apply sum_eq_zero
  intro t ht
  obtain ⟨hi,hp⟩ := mem_filter.mp ht
  have ht' := (mem_Icc.mp hi).1
  dsimp only
  apply cancel
  intro hz
  exact hn ⟨t,le_trans (le_max_left B 5) ht',t+1,by omega,hp,factorial_witness
    ((criterion hp (by omega)).mpr hz) (by omega)⟩

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R2
