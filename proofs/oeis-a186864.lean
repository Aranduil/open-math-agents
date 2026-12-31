import OMAStatements.S_oeis_a186864

/-
OEIS A186864 — five-position self-avoiding king tours.
https://oeis.org/A186864 (Stefano Spezia, Colin Barker, David A. Corneth).
Left to Solve, Apache-2.0. Statement @romechenko #17394, first proof
@Genbox #42522, shorter proof @matteson #153561. Also see #221565
(@1-13rm0d) and #260499 (@Cameron-Lyons).
Source: https://github.com/lefttosolve2/open-math-agents/blob/611bdec2fb77cc9462d6ca79a0c6c9d039ed074d/proofs/oeis-a186864.lean
Modified by @science-prince. Use one tuple sum for the coefficients and
all boundary boards, then reuse the third difference in the series proof.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/oeis-a186864.lean
open OMA.S_oeis_a186864 Finset
namespace Tour

def mm (r : ℤ → ℤ → ℤ) (u : Fin 5 → ℤ) :=
  r (r (r (r (u 0) (u 1)) (u 2)) (u 3)) (u 4)
def wd (f : Fin 8 → ℤ) (w : Word) := mm max (coordinate f w) - mm min (coordinate f w)

lemma fit (n : ℕ) (f : Fin 8 → ℤ) (w : Word) :
    (offsets (coordinate f w) n).card = ((n : ℤ) - wd f w).toNat := by
  generalize hu : coordinate f w = u
  have h : u 0 = 0 := by rw [← hu]; rfl
  have e : offsets u n = Ico (-mm min u) ((n : ℤ) - mm max u) := by
    ext z
    simp [offsets, mm, Fin.forall_fin_succ]
    omega
  rw [e, Int.card_Ico, wd, hu]
  congr 1
  ring

lemma b4 (f : Fin 8 → ℤ) (h : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (w : Word) :
    wd f w ≤ 4 := by
  have := h (w 0); have := h (w 1); have := h (w 2); have := h (w 3)
  simp [wd, mm, coordinate]
  omega

def t (n : ℕ) (w : Word) : ℤ :=
  (((n : ℤ) - wd dx w).toNat : ℤ) * (((n : ℤ) - wd dy w).toNat : ℤ)

lemma cnt (n : ℕ) : (a n : ℤ) = ∑ w ∈ shapes, t n w := by
  unfold a
  push_cast
  refine sum_congr rfl λ w _ ↦ ?_
  rw [fit, fit, t]

def ws : (Fin 8 × Fin 8 × Fin 8 × Fin 8) ≃ Word where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun w := (w 0, w 1, w 2, w 3)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

-- Accumulate all seven statistics over the 4096 words.
set_option maxHeartbeats 4000000 in
lemma agg : (∑ w ∈ shapes, ((1 : ℤ), wd dx w + wd dy w,
    wd dx w * wd dy w, t 0 w, t 1 w, t 2 w, t 3 w)) =
    (2336, 10456, 11160, 0, 0, 0, 1208) := by
  rw [shapes, sum_filter, ← Equiv.sum_comp ws]
  simp only [Fintype.sum_prod_type]
  decide +kernel

end Tour

open Tour PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a186864.main := by
  have h := agg
  simp only [← prod_mk_sum, Prod.mk.injEq, ← cnt] at h
  obtain ⟨b, c, d, h0, h1, h2, h3⟩ := h
  have p (n : ℕ) (hn : 4 ≤ n) :
      (a n : ℤ) = 2336*(n:ℤ)^2 - 10456*n + 11160 := by
    have e (w : Word) : t n w = (n:ℤ)^2 * 1 - n * (wd dx w + wd dy w) +
        wd dx w * wd dy w := by
      have := b4 dx (by decide) w
      have := b4 dy (by decide) w
      rw [t, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      ring
    simp only [cnt, e, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, b, c, d]
    ring
  have r (n : ℕ) (hn : 6 < n) :
      (a n : ℤ) = 3*a (n-1) - 3*a (n-2) + a (n-3) := by
    simp (disch := omega) only [p, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
    ring
  refine ⟨p, r, ?_⟩
  ring_nf
  nth_rw 1 [← pow_one (X : ℤ⟦X⟧)]
  ext n
  simp only [← map_ofNat C, gf, map_sub, map_add, coeff_mul_C,
    coeff_X_pow, coeff_mul_X_pow',coeff_mk]
  by_cases hn : 6 < n
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [r n hn]
  · generalize a = f at *
    interval_cases n <;> simp (disch := omega) only [h0,h1,h2,h3,p] <;> norm_num <;> omega
