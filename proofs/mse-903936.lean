import OMAStatements.S_mse_903936
import Mathlib

open OMA.S_mse_903936

theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, by decide⟩
  intro V prec dur dl v lo hi hlo hhi hb delay
  constructor
  · rintro ⟨s, hs, hsv⟩
    have := hb s hs
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h0, h1⟩
    have hd : 0 ≤ hi v - lo v := by linarith
    set t := delay / (hi v - lo v) with ht
    have t0 : 0 ≤ t := div_nonneg h0 hd
    have t1 : t ≤ 1 := div_le_one_of_le₀ h1 hd
    have t1' : 0 ≤ 1 - t := by linarith
    refine ⟨fun w => (1 - t) * lo w + t * hi w, ⟨?_, ?_⟩, ?_⟩
    · intro w
      have a := hlo.1 w; have b := hhi.1 w
      constructor
      · have := mul_nonneg t1' a.1; have := mul_nonneg t0 b.1; linarith
      · have := mul_le_mul_of_nonneg_left a.2 t1'
        have := mul_le_mul_of_nonneg_left b.2 t0
        nlinarith
    · intro u w hp
      have a := hlo.2 u w hp; have b := hhi.2 u w hp
      have := mul_le_mul_of_nonneg_left a t1'
      have := mul_le_mul_of_nonneg_left b t0
      nlinarith
    · show (1 - t) * lo v + t * hi v = lo v + delay
      rcases eq_or_lt_of_le hd with h | h
      · have : delay = 0 := by linarith
        rw [← h, div_zero] at ht
        rw [ht, this]; ring
      · have : t * (hi v - lo v) = delay := by rw [ht]; field_simp
        linarith
