import OMAReductions.R_mo_334162_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

-- Credit: @mikkolaaks0
-- MO 334162, finite sampling step. Swap out one coordinate to bound the second
-- moment, then sum a translated square on the exceptional set.

open scoped Classical
open Finset

/-- Swap the i-th entry with a fresh symbol in the product sample space. -/
private lemma resample {ι : Type} [Fintype ι] {d : ℕ} (i : Fin d)
    (g : (Fin d → ι) → ℝ) :
    (Fintype.card ι : ℝ) * (∑ w, g w) = ∑ w, ∑ a, g (Function.update w i a) := by
  let swap : ((Fin d → ι) × ι) → ((Fin d → ι) × ι) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨w,a⟩
    simp [swap, Function.update_idem, Function.update_eq_self]
  let e : ((Fin d → ι) × ι) ≃ ((Fin d → ι) × ι) := ⟨swap, swap, inv, inv⟩
  have h := e.sum_comp (fun p => g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  rw [mul_sum]
  exact h.symm

/-- A purely finite one-sided second-moment bound. -/
private lemma cantelli {W : Type} [Fintype W] (X : W → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (h₁ : ∑ w, X w = (Fintype.card W : ℝ) * μ)
    (h₂ : ∑ w, (X w)^2 ≤ 2 * Fintype.card W * μ^2) :
    9 * Fintype.card W ≤ 25 * (univ.filter fun w => μ/4 < X w).card := by
  let I w := if μ/4 < X w then (1:ℝ) else 0
  have point (w : W) :
      625*μ^2 ≤ 144 * (X w)^2 - (672*μ)*X w + 784*μ^2 + (625*μ^2)*I w := by
    unfold I
    split
    · nlinarith only [sq_nonneg (12*X w - 28*μ)]
    · next hn =>
        nlinarith only [mul_self_le_mul_self (show 0 ≤ 25*μ by positivity)
          (show 25*μ ≤ 28*μ - 12*X w by linarith)]
  have hs := sum_le_sum (s := univ) (fun w _ => point w)
  have hi : ∑ w, I w = ((univ.filter fun w => μ/4 < X w).card : ℝ) := by
    simp [I, sum_boole]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ (144:ℝ), ← mul_sum _ _ (672*μ), ← mul_sum _ _ (625*μ^2),
      hi, h₁, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at hs
  have hh : 9 * (Fintype.card W : ℝ) ≤
      25 * ((univ.filter fun w => μ/4 < X w).card : ℝ) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hμ)).mp
    nlinarith only [hs,h₂]
  exact_mod_cast hh

set_option maxHeartbeats 1500000 in
/-- At least 36% of tuples beat a quarter of the mean. -/
private lemma sampling (ι : Type) [Fintype ι] [Nonempty ι] (d : ℕ) (T : Finset ι)
    (hd : Fintype.card ι < d * T.card) :
    9 * Fintype.card (Fin d → ι) ≤ 25 * (univ.filter fun w : Fin d → ι ↦
      (d:ℝ) * T.card / (4 * Fintype.card ι) <
        ((univ.filter fun i ↦ w i ∈ T).card : ℝ)).card := by
  let f (a : ι) : ℝ := if a ∈ T then 1 else 0
  let X (w : Fin d → ι) : ℝ := ∑ i, f (w i)
  let N := (Fintype.card ι : ℝ)
  let M := (Fintype.card (Fin d → ι) : ℝ)
  let μ := (d:ℝ) * T.card / N
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have hμ : 1 < μ := by
    apply (lt_div_iff₀ hn).mpr
    rw [one_mul]
    unfold N
    exact_mod_cast hd
  have fs : ∑ a, f a = (T.card : ℝ) := by simp [f]
  have moment (Y : (Fin d → ι) → ℝ) :
      N * (∑ w, X w * Y w) = ∑ i, ∑ w, ∑ a, f a * Y (Function.update w i a) := by
    simp only [X, sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := resample i (fun w => f (w i) * Y w)
    simpa only [Function.update_self] using h
  have mean : N * (∑ w, X w) = (d:ℝ) * (M * T.card) := by
    simpa only [mul_one, fs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      using moment (fun _ => 1)
  have first : ∑ w, X w = M * μ := by
    apply mul_left_cancel₀ hn.ne'
    rw [mean]
    unfold μ
    field_simp
  have update (w : Fin d → ι) (i : Fin d) (a : ι) :
      X (Function.update w i a) ≤ X w + 1 := by
    calc
      _ ≤ ∑ j, (f (w j) + if j = i then 1 else 0) := by
        apply sum_le_sum
        intro j _
        by_cases hj : j = i
        · subst j
          simp only [Function.update_self, if_true, f]
          split_ifs <;> norm_num
        · simp [hj]
      _ = _ := by simp [sum_add_distrib, X]
  have bound : ∑ w, (X w)^2 ≤ 2 * M * μ^2 := by
    apply (mul_le_mul_iff_right₀ hn).mp
    simp only [sq]
    rw [moment X]
    calc
      _ ≤ ∑ _i : Fin d, ∑ w, ∑ a, f a * (X w + 1) := by
        refine sum_le_sum fun i _ => sum_le_sum fun w _ => sum_le_sum fun a _ => ?_
        apply mul_le_mul_of_nonneg_left (update w i a)
        unfold f
        split <;> norm_num
      _ = (d:ℝ) * (T.card * (M*μ + M)) := by
        simp only [← sum_mul, fs, ← mul_sum, sum_add_distrib, first, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, M]
        ring
      _ = N * (M * μ * (μ+1)) := by
        unfold μ
        field_simp
      _ ≤ _ := by
        have hmp : 0 ≤ M := by unfold M; positivity
        have hmu : 0 < μ := by linarith
        apply mul_le_mul_of_nonneg_left _ hn.le
        nlinarith only [mul_le_mul_of_nonneg_left hμ.le (mul_nonneg hmp hmu.le)]
  have cx (w) : X w = ((univ.filter fun i ↦ w i ∈ T).card : ℝ) := by
    simp [X, f, sum_boole]
  have q : μ/4 = (d:ℝ) * T.card / (4 * Fintype.card ι) := by
    unfold μ N
    rw [div_div, mul_comm _ (4 : ℝ)]
  simpa only [q, cx] using cantelli X μ (by linarith) first bound

theorem OMA.solution : OMA.R_mo_334162_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ι _ _ d T hd
  have h := sampling ι d T hd
  omega
