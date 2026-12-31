import OMAReductions.R_oeis_a383131_R1_H2_R1_H2_R1

namespace A383131SignedRange

open OMA.S_oeis_a383131 OMA.R_oeis_a383131_R1_H2_R1_H2_R1

private def signedPowerInput (n : ℤ) : Prop :=
  ∃ j : ℕ, 27 * n + 7 = 4 * (2 : ℤ)^j ∨ 27 * n + 7 = -(4 * (2 : ℤ)^j)

private theorem even_step {x y : ℤ} (h : x = 2 * y) : f x = -y := by
  have he : Even x := ⟨y, by omega⟩
  rw [f, if_pos he]
  omega

private theorem odd_step {x y : ℤ} (h : x = 2 * y + 1) : f x = 3*x + 1 := by
  have he : ¬ Even x := by
    rintro ⟨z, hz⟩
    omega
  rw [f, if_neg he]

private theorem five_steps (n : ℤ) (hr : n % 16 = 11) :
    4 * f^[5] n = 27*n + 7 := by
  let t := n / 16
  have ht : n = 16*t + 11 := by dsimp [t]; omega
  have h1 : f n = 48*t + 34 := by
    rw [odd_step (y := 8*t+5) (by omega)]
    omega
  have h2 : f (48*t + 34) = -24*t-17 := by
    rw [even_step (y := 24*t+17) (by omega)]
    omega
  have h3 : f (-24*t-17) = -72*t-50 := by
    rw [odd_step (y := -12*t-9) (by omega)]
    omega
  have h4 : f (-72*t-50) = 36*t+25 := by
    rw [even_step (y := -36*t-25) (by omega)]
    omega
  have h5 : f (36*t+25) = 108*t+76 := by
    rw [odd_step (y := 18*t+12) (by omega)]
    omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5]
  omega

private theorem signed_powers (j : ℕ) :
    (∃ k : ℕ, f^[k] ((2:ℤ)^j) = 1) ∧ (∃ k : ℕ, f^[k] (-(2:ℤ)^j) = 1) := by
  induction j with
  | zero =>
    exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
  | succ j ih =>
    obtain ⟨⟨kp, hp⟩, ⟨kn, hn⟩⟩ := ih
    have hpos : f ((2:ℤ)^(j+1)) = -(2:ℤ)^j := by
      apply even_step
      rw [pow_succ, mul_comm]
    have hneg : f (-(2:ℤ)^(j+1)) = (2:ℤ)^j := by
      rw [even_step (y := -(2:ℤ)^j) (by rw [pow_succ]; ring), neg_neg]
    refine ⟨⟨kn+1, ?_⟩, ⟨kp+1, ?_⟩⟩
    · simpa only [Function.iterate_succ_apply, hpos] using hn
    · simpa only [Function.iterate_succ_apply, hneg] using hp

private theorem reaches (n : ℤ) (hr : n % 16 = 11) (h : signedPowerInput n) :
    ∃ k : ℕ, f^[k] n = 1 := by
  obtain ⟨j, hj⟩ := h
  have hf := five_steps n hr
  rcases hj with hj | hj
  · have hh : f^[5] n = (2:ℤ)^j := by omega
    obtain ⟨k, hk⟩ := (signed_powers j).1
    exact ⟨k+5, by simpa only [Function.iterate_add_apply, hh] using hk⟩
  · have hh : f^[5] n = -(2:ℤ)^j := by omega
    obtain ⟨k, hk⟩ := (signed_powers j).2
    exact ⟨k+5, by simpa only [Function.iterate_add_apply, hh] using hk⟩

private theorem period (j : ℕ) : (2:ℤ)^(18*j) ≡ 1 [ZMOD 27] := by
  rw [pow_mul]
  simpa using (show (2:ℤ)^18 ≡ 1 [ZMOD 27] by decide).pow j

private theorem quotient_family (w : ℤ) (h27 : w ≡ 7 [ZMOD 27])
    (h16 : 16 ∣ w)
    (hp : ∃ e : ℕ, w = 4*(2:ℤ)^e ∨ w = -(4*(2:ℤ)^e)) :
    ((w-7)/27) % 16 = 11 ∧ ∃ k : ℕ, f^[k] ((w-7)/27) = 1 := by
  change w % 27 = 7 % 27 at h27
  let x := (w-7)/27
  have hx : 27*x + 7 = w := by dsimp [x]; omega
  obtain ⟨c, hc⟩ := h16
  have hr : x % 16 = 11 := by omega
  have hpow : signedPowerInput x := by simpa only [signedPowerInput, hx] using hp
  exact ⟨hr, reaches x hr hpow⟩

private theorem positive_family (j : ℕ) :
    let x := ((2:ℤ)^(18*j+16)-7)/27
    x % 16 = 11 ∧ ∃ k : ℕ, f^[k] x = 1 := by
  apply quotient_family
  · rw [pow_add]
    simpa using (period j).mul (show (2:ℤ)^16 ≡ 7 [ZMOD 27] by decide)
  · rw [show 18*j+16 = 4+(18*j+12) by omega, pow_add]
    exact ⟨(2:ℤ)^(18*j+12), rfl⟩
  · refine ⟨18*j+14, Or.inl ?_⟩
    rw [show 18*j+16 = 2+(18*j+14) by omega, pow_add]
    rfl

private theorem negative_family (j : ℕ) :
    let x := (-(2:ℤ)^(18*j+7)-7)/27
    x % 16 = 11 ∧ ∃ k : ℕ, f^[k] x = 1 := by
  apply quotient_family
  · rw [pow_add, ← mul_neg]
    simpa using (period j).mul (show -(2:ℤ)^7 ≡ 7 [ZMOD 27] by decide)
  · rw [show 18*j+7 = 4+(18*j+3) by omega, pow_add]
    exact ⟨-(2:ℤ)^(18*j+3), by rw [← mul_neg]; rfl⟩
  · refine ⟨18*j+5, Or.inr ?_⟩
    rw [show 18*j+7 = 2+(18*j+5) by omega, pow_add]
    rfl

theorem solution : H1 :=
  ⟨reaches, fun j => ⟨positive_family j, negative_family j⟩⟩

end A383131SignedRange

theorem OMA.solution : OMA.R_oeis_a383131_R1_H2_R1_H2_R1.H1 :=
  A383131SignedRange.solution
