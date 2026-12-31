import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1

-- Credit: @sashaMSU
-- The rounding and augmentation strategy is suggested by @eetswa7 in the parent reduction.

namespace Rounding68
open Finset

private noncomputable def phi (q s x : ℝ) :=
  x^4 + 8*s*x^2*q^2 + 4*(s+1)^2*q^4

private theorem taylor (q s x h : ℝ) (hh : |h| ≤ q) :
    phi q s (x+h) ≤ phi q s x + (4*x^3 + 16*s*x*q^2)*h +
      (8*x^2 + (3+8*s)*q^2)*h^2 := by
  have h2 : h^2 ≤ q^2 := by simpa using pow_le_pow_left₀ (abs_nonneg h) hh 2
  unfold phi
  linarith only [mul_nonneg (sq_nonneg h) (sq_nonneg (x-h)),
    mul_nonneg (sq_nonneg h) (sub_nonneg.mpr h2)]

private theorem avg (q s x a w : ℝ) (hs : 0 ≤ s) (ha : |a| ≤ q)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (1-w)*phi q s (x-w*a) + w*phi q s (x+(1-w)*a) ≤ phi q (w+s) x := by
  have hq := (abs_nonneg a).trans ha
  have h1 : 0 ≤ 1-w := by linarith
  have A := taylor q s x (-(w*a)) (by
    rw [abs_neg, abs_mul, abs_of_nonneg hw]
    exact (mul_le_of_le_one_left (abs_nonneg a) hw').trans ha)
  have B := taylor q s x ((1-w)*a) (by
    rw [abs_mul, abs_of_nonneg h1]
    exact (mul_le_of_le_one_left (abs_nonneg a) (by linarith : 1-w ≤ 1)).trans ha)
  rw [← sub_eq_add_neg] at A
  have v : (1-w)*a^2 ≤ q^2 := by
    refine (mul_le_of_le_one_left (sq_nonneg a) (by linarith : 1-w ≤ 1)).trans ?_
    simpa using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have E := mul_le_mul_of_nonneg_left v (show 0 ≤ w*(8*x^2+(3+8*s)*q^2) by positivity)
  have S : 0 ≤ w*(5+4*w)*q^4 := by positivity
  unfold phi at *
  linarith only [mul_le_mul_of_nonneg_left A h1,mul_le_mul_of_nonneg_left B hw,E,S]

-- Conditional expectation: choose the better of the two decisions for each row.
private theorem roundRows {α β : Type} (R : Finset α) (A : Finset β)
    (w : α → ℝ) (c : α → β → ℝ) (q : ℝ)
    (hw : ∀ i ∈ R, 0 ≤ w i ∧ w i ≤ 1) (hc : ∀ i ∈ R, ∀ x ∈ A, |c i x| ≤ q)
    (z : β → ℝ) :
    ∃ B ⊆ R, (∑ x ∈ A, (z x + (∑ i ∈ B, c i x) - ∑ i ∈ R, w i * c i x)^4) ≤
      ∑ x ∈ A, phi q (∑ i ∈ R, w i) (z x) := by
  classical
  induction R using Finset.induction_on generalizing z with
  | empty =>
    refine ⟨∅, Subset.rfl, sum_le_sum fun x _ => ?_⟩
    simp [phi]
    positivity
  | @insert i R hi ih =>
    have hwR : ∀ j ∈ R, 0 ≤ w j ∧ w j ≤ 1 :=
      fun j hj => hw j (mem_insert_of_mem hj)
    have hcR : ∀ j ∈ R, ∀ x ∈ A, |c j x| ≤ q :=
      fun j hj => hc j (mem_insert_of_mem hj)
    obtain ⟨h0,h1⟩ := hw i (mem_insert_self ..)
    let s := ∑ j ∈ R, w j
    let U := fun x => z x - w i * c i x
    let V := fun x => z x + (1-w i)*c i x
    let cost := fun f : β → ℝ => ∑ x ∈ A, phi q s (f x)
    let limit := ∑ x ∈ A, phi q (w i+s) (z x)
    have hav : (1-w i)*cost U + w i*cost V ≤ limit := by
      unfold cost limit
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun x hx => avg q s (z x) (c i x) (w i)
        (sum_nonneg fun j hj => (hwR j hj).1) (hc i (mem_insert_self ..) x hx) h0 h1
    have split : cost U ≤ limit ∨ cost V ≤ limit := by
      by_cases h : cost U ≤ cost V
      · exact Or.inl (by linarith only [hav, mul_le_mul_of_nonneg_left h h0])
      · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr h1)
        exact Or.inr (by linarith only [hav, hh])
    simp only [sum_insert hi]
    rcases split with good | good
    · obtain ⟨B,hB,h⟩ := ih hwR hcR U
      refine ⟨B, hB.trans (subset_insert ..), le_trans ?_ (h.trans good)⟩
      exact sum_le_sum fun x _ => le_of_eq (by unfold U; ring)
    · obtain ⟨B,hB,h⟩ := ih hwR hcR V
      refine ⟨insert i B, insert_subset_insert i hB, le_trans ?_ (h.trans good)⟩
      refine sum_le_sum fun x _ => le_of_eq ?_
      rw [sum_insert (show i ∉ B from fun h => hi (hB h))]
      unfold V
      ring

private theorem fourth (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith [sq_nonneg (x-y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (x^2-y^2)]

private theorem boundFourth (q a b d e : ℝ) (hq : 0 ≤ q) (hb : b ≤ a + d + |e| + q) :
    (max 0 b)^4 ≤ 64*((max 0 a)^4 + (d^4 + e^4) + q^4) := by
  have h : max 0 b ≤ (max 0 a + |d|) + (|e| + q) := by
    refine max_le (by positivity) ?_
    linarith only [hb, le_max_right (0:ℝ) a, le_abs_self d]
  have h₁ := fourth (max 0 a) |d|
  have h₂ := fourth |e| q
  rw [Even.pow_abs (by decide : Even 4)] at h₁ h₂
  linarith only [pow_le_pow_left₀ (le_max_left _ _) h 4,
    fourth (max 0 a + |d|) (|e| + q), h₁,h₂]

end Rounding68
open Rounding68 Finset

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1.H2 := by
  classical
  refine ⟨576, by decide, ?_⟩
  intro α β R A w c q hq hw hc μ
  have hq0 : 0 ≤ q := by linarith
  have hm : 0 ≤ μ := sum_nonneg fun i hi => (hw i hi).1
  have hu : μ ≤ (R.card : ℝ) := by
    calc
      μ ≤ ∑ _i ∈ R, (1:ℝ) := sum_le_sum fun i hi => (hw i hi).2
      _ = _ := by simp
  -- Adding a constant coordinate for every column charges the cardinality
  -- error with precisely the multiplicity needed when padding the subset.
  let f (i : α) (y : β × Bool) := if y.2 then c i y.1 else q
  have hf : ∀ i ∈ R, ∀ y ∈ A ×ˢ (univ : Finset Bool), |f i y| ≤ q := by
    intro i hi y hy
    unfold f
    split
    · exact hc i hi y.1 (mem_product.mp hy).1
    · exact (abs_of_nonneg hq0).le
  obtain ⟨B,hB,hcost⟩ := roundRows R (A ×ˢ univ) w f q hw hf (fun _ => 0)
  let a := fun x => ∑ i ∈ R, w i * c i x
  let d := fun x => (∑ i ∈ B, c i x) - a x
  let e := (B.card : ℝ)*q - μ*q
  have hcost' : (∑ x ∈ A, (d x ^ 4 + e^4)) ≤
      (A.card : ℝ) * (8*(μ+1)^2*q^4) := by
    rw [sum_product, sum_product] at hcost
    simp only [Fintype.sum_bool, f, Bool.false_eq_true, if_false, if_true, zero_add,
      sum_const, nsmul_eq_mul, ← sum_mul] at hcost
    unfold d e a
    unfold phi at hcost
    refine hcost.trans ?_
    unfold μ
    rw [card_univ, Fintype.card_bool, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  obtain ⟨C,hBC,hCR,hC⟩ := exists_subsuperset_card_eq hB (le_max_left B.card ⌈μ⌉₊)
    (max_le (card_le_card hB) (Nat.ceil_le.mpr hu))
  refine ⟨C,hCR,(Nat.le_ceil μ).trans (by exact_mod_cast hC.symm ▸ le_max_right B.card ⌈μ⌉₊),?_⟩
  have hp : ((C \ B).card : ℝ)*q ≤ |e|+q := by
    rw [card_sdiff_of_subset hBC, Nat.cast_sub (card_le_card hBC)]
    rcases max_choice B.card ⌈μ⌉₊ with he|he
    · rw [hC,he,sub_self,zero_mul]
      positivity
    · rw [hC,he]
      have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hm).le hq0
      unfold e
      linarith only [h, neg_le_abs ((B.card:ℝ)*q-μ*q)]
  have heach (x : β) (hx : x ∈ A) :
      (max 0 (∑ i ∈ C, c i x))^4 ≤ 64*((max 0 (a x))^4 + (d x^4+e^4)+q^4) := by
    apply boundFourth q _ _ _ _ hq0
    have hh : (∑ i ∈ C \ B, c i x) ≤ ((C \ B).card : ℝ)*q := by
      simpa using sum_le_sum (s := C \ B) (fun i hi =>
        (le_abs_self (c i x)).trans (hc i (hCR (mem_sdiff.mp hi).1) x hx))
    rw [← sum_sdiff hBC]
    unfold d
    linarith
  have hsum := sum_le_sum heach
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hA : 0 ≤ ∑ x ∈ A, (max 0 (a x))^4 := sum_nonneg fun _ _ => by positivity
  have hpad := mul_le_mul_of_nonneg_left (show 1 ≤ (μ+1)^2 by nlinarith)
    (show 0 ≤ (A.card:ℝ)*q^4 by positivity)
  change _ ≤ (↑(576:ℕ) : ℝ) * ((∑ x ∈ A, (max 0 (a x))^4) + _)
  push_cast
  linarith only [hsum,hcost',hA,hpad]
