import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4.R2.H2.R1.H1.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4.R2.H2.R1.H1
-- Credit: @KoukiHama

/-
# Transferring an explicit logarithmic bound to the folded seventh power

H1 is the degree-seven, t = 1 specialization of Theorems.roth_effective
in the separate project at
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Roth.lean#L81-L90
Credit for the external effective result and formalization is given in
that repository. Its proof is not imported. The exponent in H1 is
9 * 2^64 * 2^4 * (floor(log2(14)) + 2)^3.

H2 is an algebraic criterion for binomials with small positive coefficients.
The reduction proves the coefficient height estimate, bounds the distance
by D/q^7 with D = b^2*q^7 - a^2*p^7, and squares the estimate. No real root
approximation, numerical continued fractions, or admitted result is used.
The smaller denominator interval of PR 418165 is a separate problem.
-/
open Polynomial
namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (f : ℤ[X]), f.natDegree = 7 → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, aeval α f = 0 →
    ∀ (y : ℝ), 2 ^ (332041393326771929088000 : ℕ) *
       (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y →
    ∀ r : ℚ, (r.den : ℝ) ≤ y → 1 / y ^ (2 + 1 / ((1:ℝ) + 1) : ℝ) < |α - r|

def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 1 < b → b ≤ 3600 → b ≠ 128 → b ≠ 2187 →
    Nat.Coprime b a → Irreducible ((C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)).map (Int.castRingHom ℚ))

theorem degree {a b : ℕ} (ha : 0 < a) : (C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)).natDegree = 7 := by
  rw [natDegree_sub_C, natDegree_C_mul_X_pow _ _ (by positivity)]

theorem coeff_sum {a b : ℕ} (ha : 0 < a) (hb : 1 < b) :
    ∑ i ∈ (C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)).support, |((C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)).coeff i : ℝ)| = (a:ℝ)+b := by
  have sup : (C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)).support = ({0,7} : Finset ℕ) := by
    ext n
    rw [mem_support_iff]
    by_cases h : n = 0
    · subst n; simp [show b ≠ 0 by omega]
    by_cases h' : n = 7
    · subst n; simp [ha.ne']
    simp [coeff_X_pow,h,h',Ne.symm h]
  rw [sup,Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [add_comm]

theorem log_limit {a b q E J : ℕ} (ha : 0 < a) (hb : 1 < b) (total : a+b ≤ 3601)
    (hE : 14*(2:ℝ)^J ≤ E) (big : 2^E ≤ q) :
    (2:ℝ)^J * (1+Real.log (∑ i ∈ (C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)).support,
      |((C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)).coeff i : ℝ)|)) ≤ Real.log q := by
  have lh : 1 ≤ 2 * Real.log 2 := by
    have e := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at e
    linarith
  have hlog : 0 ≤ Real.log 2 := by linarith
  have s : ((a:ℝ)+b) ≤ 2^12 := by exact_mod_cast (show a+b ≤ 2^12 by omega)
  have t := Real.log_le_log (by positivity) s
  rw [Real.log_pow] at t
  norm_num at t
  have r : (2:ℝ)^E ≤ q := by exact_mod_cast big
  have l := Real.log_le_log (by positivity) r
  rw [Real.log_pow] at l
  rw [coeff_sum ha hb]
  calc
    _ ≤ (2:ℝ)^J * (14*Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 14*(2:ℝ)^J * Real.log 2 := by rw [←mul_assoc, mul_comm _ 14]
    _ ≤ (E:ℝ)*Real.log 2 := mul_le_mul_of_nonneg_right hE hlog
    _ ≤ _ := l

theorem close {a b p q D : ℕ} {α : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hpq : q < p)
    (root : α^7 = (b:ℝ)/a) (hα : 0 ≤ α)
    (hd : 0 < D) (e : b*q^7 = a*p^7+D) :
    |α - (p:ℝ)/q| ≤ (D:ℝ)/q^7 := by
  let u := (p:ℝ)/q
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have hu : 1 ≤ u := (one_le_div hr).mpr (by exact_mod_cast (Nat.le_of_lt hpq))
  have pos : (0:ℝ) < D/q^7 := by positivity
  have ee : (b:ℝ)*q^7 = (a:ℝ)*p^7+D := by exact_mod_cast e
  have et : (a:ℝ)*u^7+(D:ℝ)/q^7 = b := by
    unfold u
    rw [div_pow,←mul_div_assoc, ←add_div, ←ee, mul_div_cancel_right₀ _ (by positivity)]
  have v : (a:ℝ)*α^7 = b := by rw [root, mul_div_cancel₀ _ (by positivity)]
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have lt : u < α := by
    by_contra! h
    have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα h 7) (show 0 ≤ (a:ℝ) by positivity)
    linarith
  have hu' : 0 ≤ u := by linarith
  have p₁ : 1 ≤ u^6 := one_le_pow₀ hu
  have p₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu' lt.le 6) hα
  have diff : α-u ≤ α^7-u^7 := by
    have s := mul_le_mul_of_nonneg_left p₁ (sub_nonneg.mpr lt.le)
    nlinarith
  have n := mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr (pow_le_pow_left₀ hu' lt.le 7))
  change |α-u| ≤ _
  rw [abs_of_pos (sub_pos.mpr lt)]
  linarith

theorem too_close {q D : ℕ} (hq : 0 < q) (rare : D^2 < q^9)
    (lo : 1 / (q:ℝ) ^ (2 + 1 / ((1:ℝ) + 1) : ℝ) < (D:ℝ)/q^7) : False := by
  have u : (0:ℝ) < q := by exact_mod_cast hq
  have t := pow_lt_pow_left₀ lo (by positivity) (by decide : 2 ≠ 0)
  have e : ((q:ℝ) ^ (2 + 1 / ((1:ℝ) + 1) : ℝ))^2 = (q:ℝ)^5 := by
    rw [←Real.rpow_mul_natCast u.le, ←Real.rpow_natCast (q:ℝ) 5]
    norm_num
  rw [div_pow,one_pow,e,div_pow, ←pow_mul] at t
  have bound : (D:ℝ)^2 < (q:ℝ)^9 := by exact_mod_cast rare
  have z := (div_lt_div_iff₀ (by positivity : 0 < (q:ℝ)^5)
    (by positivity : 0 < (q:ℝ)^(7*2))).mp t
  rw [one_mul,show 7*2 = (9:ℕ)+5 by decide, pow_add] at z
  exact (not_le_of_gt z) (mul_le_mul_of_nonneg_right bound.le (by positivity))

theorem ceiling (roth : H1) (alg : H2) {a b p q D E : ℕ} (ha : 0 < a) (hb : 1 < b)
    (hab : a+b ≤ 3601) (h₂₀ : b ≠ 128) (h₃₀ : b ≠ 2187) (cop : Nat.Coprime b a)
    (hq : 0 < q) (hpq : q < p) (cp : Nat.gcd q p = 1)
    (hd : 0 < D) (e : b*q^7 = a*p^7+D) (rare : D^2 < q^9)
    (hE : 14*(2:ℝ)^332041393326771929088000 ≤ E) :
    q < 2^E := by
  let α := ((b:ℝ)/a)^((7:ℝ)⁻¹)
  have hα : 0 ≤ α := by unfold α; positivity
  have root : α^7 = (b:ℝ)/a :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide : (7:ℕ) ≠ 0)
  have ff : aeval α (C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)) = 0 := by
    simp [root,mul_div_cancel₀ _ (by positivity : (a:ℝ) ≠ 0)]
  have hc : Nat.Coprime p q := Nat.Coprime.symm (show Nat.Coprime q p from cp)
  have den := Rat.den_div_eq_of_coprime (a:=(p:ℤ)) (b:=(q:ℤ))
    (by exact_mod_cast hq) (by simpa using hc)
  push_cast at den
  have d : ((((p:ℚ)/q).den : ℕ) : ℝ) ≤ (q:ℝ) := by exact_mod_cast (le_of_eq den)
  apply Nat.lt_of_not_ge
  intro big
  have low := roth _ (degree ha (b:=b)) (alg a b ha hb (by omega) h₂₀ h₃₀ cop)
    α ff (q:ℝ) (log_limit ha hb hab hE big) ((p:ℚ)/q) d
  push_cast at low
  exact too_close hq rare (lt_of_lt_of_le low (close ha hq hpq root hα hd e))

theorem range_check :
    ∀ t ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (ℕ × ℕ)),
      0 < t.1^2 ∧ 1 < t.2^2 ∧ t.1^2+t.2^2 ≤ 3601 ∧ t.2^2 ≠ 128 ∧
      t.2^2 ≠ 2187 ∧ Nat.Coprime (t.2^2) (t.1^2) := by decide +kernel

theorem scale_cast (J : ℕ) : 14*(2:ℝ)^J ≤ ((14*2^J : ℕ):ℝ) := by
  push_cast
  exact le_rfl

theorem bridge {L : ℕ} (hE : 14*(2:ℝ)^332041393326771929088000 ≤ L) : H1 → H2 →
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  ∀ a b, (a,b) ∈ ratios → ∀ p q : Nat, Nat.gcd q p = 1 → q < p →
    2^L ≤ q → a^2*p^7 < b^2*q^7 → q^9 ≤ (b^2*q^7-a^2*p^7)^2 := by
  intro analytic algebraic ratios a b row p q gcd lt big below
  obtain ⟨ha,hb,hab,two,three,cop⟩ := range_check (a,b) row
  have pos : 0 < q := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) big
  apply Nat.le_of_not_lt
  intro rare
  exact Nat.not_le_of_lt (ceiling analytic algebraic ha hb hab two three cop pos lt gcd
    (Nat.sub_pos_of_lt below) (Nat.add_sub_of_le below.le).symm rare
    hE) big

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1.H1 :=
  bridge (scale_cast 332041393326771929088000)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1_H1_R1
