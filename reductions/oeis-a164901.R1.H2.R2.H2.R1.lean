import OMAReductions.R_oeis_a164901_R1_H2_R2
import Mathlib

-- Reduction oeis-a164901.R1.H2.R2.H2.R1 of step oeis-a164901.R1.H2.R2.H2
-- Credit: @GearoidDC
/- The classes modulo 15 are from @Zihanbubu (PR #327215). The earlier
   contributions are acknowledged in #403447. Split the argument at the
   smoothed explicit formula. H1 bounds a single zero's contribution by its
   positive logarithmic derivative weight at 2. H2 turns that bound into a
   uniform approximation. The odd character count and the numerical margin
   below finish the moment estimate. -/

namespace OMA.R_oeis_a164901_R1_H2_R2_H2_R1
open scoped Classical

/-- A bound on the smoothing kernel at the critical zeros of the product twists.
The critical line would suffice. The inequality only asks for these moduli
and permits departures from the line when the denominator compensates. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 102400 ≤ p →
    ∀ (χ : DirichletCharacter ℂ p) (η : DirichletCharacter ℂ 15),
    let ξ : DirichletCharacter ℂ (15*p) :=
      DirichletCharacter.changeLevel (dvd_mul_left p 15) χ *
      DirichletCharacter.changeLevel (dvd_mul_right 15 p) η
    ∀ z : ℂ, 0 < z.re → z.re < 1 → ξ.LFunction z = 0 →
      ‖((p:ℂ)^2 : ℂ)^z / ((z+1)*(z+2))‖ ≤
        (2 * (p:ℝ) / 3) * ((2-z.re) / ((2-z.re)^2 + z.im^2))

/-- A uniform error bound for the complex smoothed sum at every prime
modulus at least 102400, including the principal character. -/
def H2 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime], 102400 ≤ p →
    ∀ (χ : DirichletCharacter ℂ p) (η : DirichletCharacter ℂ 15),
    let ξ : DirichletCharacter ℂ (15*p) :=
      DirichletCharacter.changeLevel (dvd_mul_left p 15) χ *
      DirichletCharacter.changeLevel (dvd_mul_right 15 p) η
    ∀ z : ℂ, 0 < z.re → z.re < 1 → ξ.LFunction z = 0 →
      ‖((p:ℂ)^2 : ℂ)^z / ((z+1)*(z+2))‖ ≤
        (2 * (p:ℝ) / 3) * ((2-z.re) / ((2-z.re)^2 + z.im^2))) →
  ∀ (p : ℕ) [Fact p.Prime], 102400 ≤ p →
  let S := (Finset.range (p^2)).filter fun x =>
    x.Prime ∧ (x%15 = 7 ∨ x%15 = 14) ∧ ¬ p ∣ x
  let f := fun x : ℕ =>
    let y := (x : ℝ) / (p : ℝ)^2
    ((Real.log x * y * (1-y) : ℝ) : ℂ)
  let B := fun χ : DirichletCharacter ℂ p => ∑ x ∈ S, f x * χ (x : ZMod p)
  ∀ χ : DirichletCharacter ℂ p,
    ‖B χ - (if χ = 1 then (p:ℂ)^2 / 6 else 0) / 4‖ ≤ ((6/5 : ℝ) * p * Real.log (15 * p))

lemma log_estimate {t : ℝ} (ht : 320 ≤ t) :
    Real.log (15 * t^2) ≤ 15 * t / 320 := by
  have ht0 : 0 < t := by linarith
  have e : (1536000 : ℝ) ≤ Real.exp 15 := by
    rw [show (15 : ℝ) = (15 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (1536000 : ℝ) ≤ 2.7^15).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have he := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1536000)).mpr e
  have h := Real.log_le_sub_one_of_pos (show 0 < t / 320 by positivity)
  rw [show (15:ℝ) * t^2 = 1536000 * (t/320)^2 by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith

theorem numerical {p : ℕ} (h : 102400 ≤ p) {s m : ℝ}
    (hs : 0 ≤ s) (hse : s ≤ ((6/5 : ℝ) * p * Real.log (15 * p))) (hm : (p : ℝ)^2 / 24 - ((6/5 : ℝ) * p * Real.log (15 * p)) ≤ m) :
    (p - 1 : ℝ) * s^2 < 2 * m^2 := by
  let t := Real.sqrt (p : ℝ)
  have hp : (102400:ℝ) ≤ p := by exact_mod_cast h
  have hpt : t^2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have ht : 320 ≤ t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have hl := log_estimate ht
  rw [hpt] at hl
  have hu : ((6/5 : ℝ) * p * Real.log (15 * p)) ≤ 9/160 * (p : ℝ) * t := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have he : ((6/5 : ℝ) * p * Real.log (15 * p)) ≤ (p : ℝ)^2 / 5000 := by
    have hu' : 320 * t ≤ (p : ℝ) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have hm' : (p : ℝ)^2 / 25 ≤ m := by linarith [sq_nonneg (p:ℝ)]
  calc
    (p - 1 : ℝ) * s^2 ≤ (p:ℝ) * s^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ (p:ℝ) * (9/160 * (p:ℝ) * t)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (hse.trans hu) _) (Nat.cast_nonneg _)
    _ = (9/160:ℝ)^2 * (p:ℝ)^4 := by rw [mul_pow, hpt]; ring
    _ < 2 * ((p:ℝ)^2 / 25)^2 := by
      have hp0 : 0 < (p:ℝ) := by linarith
      linarith [show 0 < (p:ℝ)^4 by positivity]
    _ ≤ 2 * m^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hm' _) (by norm_num)

section
variable {p : ℕ} [Fact p.Prime]

lemma sign_sum (h7 : 7 ≤ p) :
    ∑ χ : DirichletCharacter ℂ p, (χ (-1)).re = 0 := by
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro e
    have d : p ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat, ← one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mp e
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) d
  simpa using congrArg Complex.re (DirichletCharacter.sum_characters_eq_zero ℂ hn)

lemma signed_energy (F : DirichletCharacter ℂ p → ℝ) :
    (∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ p => ¬χ.Odd), F χ) - (∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd), F χ) =
      ∑ χ : DirichletCharacter ℂ p, (χ (-1)).re * F χ := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun χ _ => ?_
  by_cases ho : χ.Odd
  · simp [ho, show χ (-1) = -1 from ho]
  · have he : χ (-1) = 1 := χ.even_or_odd.resolve_right ho
    simp [ho, he]

lemma card_odds (h7 : 7 ≤ p) : (((Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd)).card : ℝ) = (p - 1 : ℝ) / 2 := by
  have hc : (Fintype.card (DirichletCharacter ℂ p) : ℝ) = p-1 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_prime (Fact.out : p.Prime), Nat.cast_sub (by omega), Nat.cast_one]
  have hs := signed_energy (p := p) (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, sign_sum h7] at hs
  have hsum : ((Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd)).card + ((Finset.univ.filter fun χ : DirichletCharacter ℂ p => ¬χ.Odd)).card = Fintype.card (DirichletCharacter ℂ p) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hsum' : (((Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd)).card : ℝ) + ((Finset.univ.filter fun χ : DirichletCharacter ℂ p => ¬χ.Odd)).card = Fintype.card (DirichletCharacter ℂ p) :=
    by exact_mod_cast hsum
  linarith

lemma odd_energy (hp : 102400 ≤ p) (B : DirichletCharacter ℂ p → ℂ)
    (bound : ∀ χ : DirichletCharacter ℂ p,
      ‖B χ - (if χ = 1 then (p:ℂ)^2 / 6 else 0) / 4‖ ≤ ((6/5 : ℝ) * p * Real.log (15 * p))) :
    (∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd), ‖B χ‖^2) < ‖B 1‖^2 := by
  have hm : (p : ℝ)^2 / 24 - ((6/5 : ℝ) * p * Real.log (15 * p)) ≤ ‖B 1‖ := by
    have a := bound 1
    rw [norm_sub_rev] at a
    have b := (norm_sub_norm_le _ _).trans a
    rw [if_pos rfl,norm_div,norm_div,norm_pow] at b
    norm_num at b
    linarith
  have hu : (∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd), ‖B χ‖^2) ≤ ∑ _χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ p => χ.Odd), ((6/5 : ℝ) * p * Real.log (15 * p))^2 := by
    refine Finset.sum_le_sum fun χ hχ => ?_
    have ho : χ.Odd := (Finset.mem_filter.mp hχ).2
    have hn : χ ≠ 1 := by
      intro e
      have ee : χ (-1) = -1 := ho
      rw [e, MulChar.one_apply isUnit_one.neg] at ee
      norm_num at ee
    have hb : ‖B χ‖ ≤ ((6/5 : ℝ) * p * Real.log (15 * p)) := by simpa [hn] using bound χ
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  have hpos : 0 ≤ ((6/5 : ℝ) * p * Real.log (15 * p)) := (norm_nonneg _).trans (bound 1)
  have ht := numerical hp hpos le_rfl hm
  rw [Finset.sum_const, nsmul_eq_mul, card_odds (by omega : 7 ≤ p)] at hu
  linarith
end

theorem main : H1 → H2 → OMA.R_oeis_a164901_R1_H2_R2.H2 := by
  intro hk approx p inst hlarge _ _
  let S := (Finset.range (p^2)).filter fun x =>
    x.Prime ∧ (x%15 = 7 ∨ x%15 = 14) ∧ ¬ p ∣ x
  let f := fun x : ℕ =>
    let y := (x : ℝ) / (p : ℝ)^2
    ((Real.log x * y * (1-y) : ℝ) : ℂ)
  let B := fun χ : DirichletCharacter ℂ p => ∑ x ∈ S, f x * χ (x : ZMod p)
  exact odd_energy hlarge B (approx hk p hlarge)

end OMA.R_oeis_a164901_R1_H2_R2_H2_R1
