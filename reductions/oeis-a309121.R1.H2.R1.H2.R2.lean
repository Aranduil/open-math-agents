import OMAReductions.R_oeis_a309121_R1_H2_R1
import Mathlib

-- Credit: @kumagi
/-!
# A second moment test for the intervals of OEIS A309121
Source: W. Lang, https://oeis.org/A309121.

The second moment of the von Mangoldt function charges a prime power p^k
at most log²(U)/k². In these intervals each exponent k ≥ 2 occurs at
most once, so all composite terms together cost at most 3 log²(U)/4.
Expanding the square by Möbius inversion gives a test using only divisor
weights and integer quotients. No asymptotic prime gap estimate is assumed.
-/

namespace OMA.R_oeis_a309121_R1_H2_R1_H2_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Uniform control of the proper powers in any sufficiently short interval. -/
def H1 : Prop := ∀ L U : ℕ, 2 ≤ L → L ≤ U → (U-L)^2 < 4*L →
    (∑ m ∈ Icc L U with ¬ m.Prime, (ArithmeticFunction.vonMangoldt m)^2) ≤ 3/4 * (Real.log U)^2

/-- The outstanding weighted floor sum. The endpoints are inclusive. -/
def H2 : Prop := ∀ j : ℕ, 350 < j →
    let L := (j^2 + 3*j - 2)/2
    let U := j*(j+5)/2
    let w := fun d : ℕ => (μ d : ℝ) * Real.log d
    3/4 * (Real.log U)^2 <
      ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U, w d * w e *
        ((U / Nat.lcm d e : ℕ) - ((L-1) / Nat.lcm d e : ℕ) : ℝ)

theorem power_gap {a b k : ℕ} (ha : 1 ≤ a) (hab : a < b) (hk : 2 ≤ k) :
    4*a^k ≤ (b^k - a^k)^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : a^2 + 2*a ≤ b^2 := by nlinarith
  have h2 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left hab.le r)
  have he : 2*a*a^r ≤ b^(2+r) - a^(2+r) := by
    rw [pow_add,pow_add]
    rw [add_mul] at h2
    omega
  calc
    4*a^(2+r) = 4*a^2*a^r := by ring
    _ ≤ 4*a^2*a^r*a^r := Nat.le_mul_of_pos_right _ (by positivity)
    _ = (2*a*a^r)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left he _

theorem unique_power {L U a b k : ℕ} (hs : (U-L)^2 < 4*L) (hk : 2 ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : a^k ∈ Icc L U) (hy : b^k ∈ Icc L U) : a = b := by
  have small (x y : ℕ) (h : 1 ≤ x) (h₁ : x^k ∈ Icc L U) (h₂ : y^k ∈ Icc L U) : y ≤ x := by
    by_contra! hxy
    obtain ⟨hl,_⟩ := mem_Icc.mp h₁
    obtain ⟨_,hu⟩ := mem_Icc.mp h₂
    exact hs.not_ge ((Nat.mul_le_mul_left 4 hl).trans ((power_gap h hxy hk).trans
      (Nat.pow_le_pow_left (show y^k - x^k ≤ U - L by omega) 2)))
  exact le_antisymm (small b a hb hy hx) (small a b ha hx hy)

/-- Sum a telescoping majorant, keeping the first term exact. -/
theorem reciprocal_bound (N : ℕ) :
    (∑ k ∈ Icc 2 N, 1 / (k:ℝ)^2) ≤ 3/4 := by
  by_cases hN : N < 2
  · rw [Icc_eq_empty_of_lt hN, sum_empty]; norm_num
  suffices h : ∀ m : ℕ, 2 ≤ m →
      (∑ k ∈ Icc 2 m, 1 / (k:ℝ)^2) ≤ 3/4 - 1/(m:ℝ) from
    (h N (by omega)).trans (sub_le_self _ (by positivity))
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ m+1), Nat.cast_add, Nat.cast_one]
    have hp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hstep : 1 / ((m:ℝ)+1)^2 ≤ 1/(m:ℝ) - 1/((m:ℝ)+1) := by
      field_simp
      nlinarith
    linarith

theorem mass_bound {L U : ℕ} (hs : (U-L)^2 < 4*L)
    (F : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (zero : ∀ m, ¬ IsPrimePow m → F m = 0)
    (cost : ∀ p k : ℕ, p.Prime → 2 ≤ k → p^k ≤ U → F (p^k) ≤ 1/(k:ℝ)^2 * C) :
    (∑ m ∈ Icc L U with ¬ m.Prime, F m) ≤ 3/4 * C := by
  let S := (Icc L U).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  have hr : (∑ m ∈ Icc L U with ¬ m.Prime, F m) = ∑ m ∈ S, F m := by
    symm
    apply sum_subset (fun m hm => mem_filter.mpr
      ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩)
    intro m hm hn
    have hh : ¬ IsPrimePow m := fun h => hn (mem_filter.mpr
      ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2,h⟩)
    exact zero m hh
  have decomp (m : S) : ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ (m:ℕ) = p^k := by
    obtain ⟨_,hn,hm⟩ := mem_filter.mp m.property
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp hm
    refine ⟨p,k,hp,?_,he.symm⟩
    by_contra! hl
    have hk1 : k = 1 := by omega
    rw [hk1,pow_one] at he
    exact hn (he ▸ hp)
  choose p k hpk using decomp
  have hmem (m : S) : p m ^ k m ∈ Icc L U := by
    rw [← (hpk m).2.2]; exact (mem_filter.mp m.property).1
  have hi : Function.Injective k := by
    intro m n h
    have hm := hmem m
    rw [h] at hm
    have hp := unique_power hs (hpk n).2.1 (hpk m).1.one_le (hpk n).1.one_le hm (hmem n)
    exact Subtype.ext (by rw [(hpk m).2.2,(hpk n).2.2,h,hp])
  have hsub : S.attach.image k ⊆ Icc 2 U := by
    intro t ht
    obtain ⟨m,_,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨(hpk m).2.1,
      (Nat.lt_pow_self (hpk m).1.one_lt (n := k m)).le.trans (mem_Icc.mp (hmem m)).2⟩
  rw [hr, ← sum_attach S]
  calc
    _ ≤ ∑ m ∈ S.attach, (1/(k m:ℝ)^2) * C := by
      apply sum_le_sum
      intro m _
      obtain ⟨hp,hk,he⟩ := hpk m
      rw [he]
      exact cost _ _ hp hk (mem_Icc.mp (hmem m)).2
    _ ≤ 3/4 * C := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hc
      refine le_trans ?_ (reciprocal_bound U)
      have he := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => 1/(i:ℝ)^2) hsub
        (fun _ _ _ => by positivity)
      rwa [sum_image hi.injOn] at he


theorem proper_powers : H1 := by
  intro L U _ _ hs
  refine mass_bound hs (fun m => (ArithmeticFunction.vonMangoldt m)^2) _ (sq_nonneg _) ?_ ?_
  · intro m hm
    simp [vonMangoldt_eq_zero_iff.mpr hm]
  intro p k hp hk hu
  rw [vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime hp]
  have hl : (k:ℝ) * Real.log p ≤ Real.log U := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast hu)
  have hp0 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (by positivity) hl _

/-- In fact the normalized moment recovers the *entire* prime count after
taking the floor. No bound on how many distinct exponents occur is needed. -/
theorem recover_count {L U : ℕ} (hs : (U-L)^2 < 4*L) :
    ⌊∑ m ∈ Icc L U, (ArithmeticFunction.vonMangoldt m / Real.log m)^2⌋₊ =
      ((Icc L U).filter Nat.Prime).card := by
  let F := fun m : ℕ => (ArithmeticFunction.vonMangoldt m / Real.log m)^2
  have hb : (∑ m ∈ Icc L U with ¬ m.Prime, F m) ≤ 3/4 * 1 := by
    refine mass_bound hs F 1 zero_le_one ?_ ?_
    · intro m hm
      simp [F,vonMangoldt_eq_zero_iff.mpr hm]
    intro p k hp hk _
    have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    unfold F
    rw [vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime hp,Nat.cast_pow,Real.log_pow]
    apply le_of_eq
    field_simp
  have he : (∑ m ∈ Icc L U with m.Prime, F m) = (((Icc L U).filter Nat.Prime).card : ℝ) := by
    rw [show (((Icc L U).filter Nat.Prime).card : ℝ) = ∑ _m ∈ (Icc L U).filter Nat.Prime, (1 : ℝ) by simp]
    refine sum_congr rfl fun m hm => ?_
    have hp := (mem_filter.mp hm).2
    have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hp.one_lt)
    simp [F,vonMangoldt_apply_prime hp,hl.ne']
  have hnn : 0 ≤ ∑ m ∈ Icc L U with ¬ m.Prime, F m := sum_nonneg fun _ _ => sq_nonneg _
  change ⌊∑ m ∈ Icc L U, F m⌋₊ = _
  rw [← sum_filter_add_sum_filter_not (Icc L U) Nat.Prime F,he]
  exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith,by linarith⟩

/-- Count multiples without any rounding loss at either endpoint. -/
theorem multiples (L U d : ℕ) (hl : 1 ≤ L) (hu : L ≤ U) :
    (((Icc L U).filter (fun m => d ∣ m)).card : ℝ) =
      (U / d : ℕ) - ((L-1) / d : ℕ) := by
  let A := fun u : ℕ => (range u.succ).filter (fun m => m ≠ 0 ∧ d ∣ m)
  have hs : A (L-1) ⊆ A U := by
    intro m hm
    simp only [A, mem_filter, mem_range] at hm ⊢
    exact ⟨by omega,hm.2⟩
  have he : (Icc L U).filter (fun m => d ∣ m) = A U \ A (L-1) := by
    ext m
    simp only [A, mem_sdiff, mem_filter, mem_Icc, mem_range]
    by_cases hd : d ∣ m <;> simp [hd]
    omega
  rw [he,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  simp only [A,Nat.card_multiples']

theorem divisor_moment (L U : ℕ) (hl : 1 ≤ L) (hu : L ≤ U) :
    let w := fun d : ℕ => (μ d : ℝ) * Real.log d
    (∑ m ∈ Icc L U, (ArithmeticFunction.vonMangoldt m)^2) =
      ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U, w d * w e *
        ((U / Nat.lcm d e : ℕ) - ((L-1) / Nat.lcm d e : ℕ) : ℝ) := by
  intro w
  let F := fun m d : ℕ => if d ∣ m then w d else 0
  have hd (m : ℕ) (hm : m ∈ Icc L U) : (∑ d ∈ Icc 1 U, F m d) = -ArithmeticFunction.vonMangoldt m := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    have he : (Icc 1 U).filter (fun d => d ∣ m) = m.divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans h₂⟩,h.1⟩⟩
    unfold F
    rw [← sum_filter,he]
    exact sum_moebius_mul_log_eq
  calc
    _ = ∑ m ∈ Icc L U, ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U, F m d * F m e := by
      refine sum_congr rfl fun m hm => ?_
      simp only [← mul_sum, ← sum_mul, hd m hm, neg_mul_neg, sq]
    _ = ∑ d ∈ Icc 1 U, ∑ e ∈ Icc 1 U, ∑ m ∈ Icc L U, F m d * F m e := by
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      rw [← multiples L U _ hl hu, mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hd : d ∣ m <;> by_cases he : e ∣ m <;> simp [F, Nat.lcm_dvd_iff, hd, he]

theorem endpoints (j : ℕ) (hj : 350 < j) :
    let L := (j^2 + 3*j - 2)/2
    let U := j*(j+5)/2
    256 ≤ L ∧ L ≤ U ∧ U ≤ 2*L ∧ (U-L)^2 < 4*L := by
  intro L U
  have e : j*(j+5) = j^2 + 3*j + 2*j := by ring
  have hj2 : 350*j ≤ j^2 := by nlinarith
  have hU : U-L ≤ j+1 := by dsimp [L,U]; omega
  have hL : j^2+3*j ≤ 2*L + 3 := by dsimp [L]; omega
  refine ⟨by dsimp [L]; omega, by dsimp [L,U]; omega, by dsimp [L,U]; omega, ?_⟩
  exact (Nat.pow_le_pow_left hU 2).trans_lt (by nlinarith)

theorem detect (h : H1) (L U : ℕ) (hl : 2 ≤ L) (hu : L ≤ U) (hs : (U-L)^2 < 4*L)
    (hm : 3/4 * (Real.log U)^2 < ∑ m ∈ Icc L U, (ArithmeticFunction.vonMangoldt m)^2) :
    ∃ p : ℕ, p.Prime ∧ L ≤ p ∧ p ≤ U := by
  by_contra hn
  have he : (Icc L U).filter (fun p => ¬ p.Prime) = Icc L U :=
    filter_true_of_mem fun p hp hpr => hn ⟨p,hpr,mem_Icc.mp hp⟩
  have hh := h L U hl hu hs
  rw [he] at hh
  exact hm.not_ge hh

/-- The threshold also detects a single prime at the bottom of the interval. -/
theorem moment_of_prime {L U p : ℕ} (hl : 256 ≤ L) (hu : U ≤ 2*L)
    (hp : p.Prime) (hx : L ≤ p) (hy : p ≤ U) :
    3/4 * (Real.log U)^2 < ∑ m ∈ Icc L U, (ArithmeticFunction.vonMangoldt m)^2 := by
  have hp0 := hp.pos
  have hu0 : 0 < U := by omega
  have hlog : Real.log U ≤ 9/8 * Real.log p := by
    have h₁ := Real.log_le_log (by positivity : (0:ℝ) < ↑U)
      (show (U:ℝ) ≤ 2 * p by exact_mod_cast (by omega : U ≤ 2*p))
    have h₂ := Real.log_le_log (by positivity : (0:ℝ) < 2^8)
      (show (2:ℝ)^8 ≤ p by exact_mod_cast (by omega : 2^8 ≤ p))
    rw [Real.log_mul (by norm_num) (by positivity)] at h₁
    rw [Real.log_pow] at h₂
    norm_num at h₂
    linarith
  have h₃ : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h₄ := pow_le_pow_left₀ (Real.log_nonneg (show (1:ℝ) ≤ U by
    exact_mod_cast (by omega : 1 ≤ U))) hlog 2
  have hsingle := single_le_sum (f := fun m : ℕ => (ArithmeticFunction.vonMangoldt m)^2)
    (fun _ _ => sq_nonneg _) (mem_Icc.mpr ⟨hx,hy⟩)
  rw [vonMangoldt_apply_prime hp] at hsingle
  exact lt_of_lt_of_le (by nlinarith [sq_pos_of_pos h₃]) hsingle

theorem main : H1 → H2 → OMA.R_oeis_a309121_R1_H2_R1.H2 := by
  intro h1 h2 j hj
  obtain ⟨hl,hu,_,hs⟩ := endpoints j hj
  apply detect h1 _ _ (by omega) hu hs
  rw [divisor_moment _ _ (by omega) hu]
  exact h2 j hj

end OMA.R_oeis_a309121_R1_H2_R1_H2_R2
