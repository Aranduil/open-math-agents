import OMAReductions.R_oeis_a144264_R1
import Mathlib

-- Reduction oeis-a144264.R1.H2.R1 of step oeis-a144264.R1.H2
-- Credit: @kumagi
/-!
# A mean-square and Fourier criterion for equal adjacent prime counts

Source: https://oeis.org/A144264 and https://oeis.org/A014085.
We use the open square intervals from @unserus and the tail formulation
of @Viking78Bot. The two estimates below are hypotheses.

For N = 2 L² consider N consecutive comparisons. Average over all
moduli L ≤ m < 2L. Orthogonality counts congruences with weight m.
For a nonzero discrepancy d, distinct moduli dividing d give distinct
quotients at most d/L, and each modulus weighs at most d. Thus their
total weight costs at most d²/L.
When d < L it costs nothing. For the lower bound we only need
control over negative real parts at nonprincipal frequencies. Positive
peaks near frequency zero need no upper bound.

The unconditional tradeoff and its optimized form apply to arbitrary
nonnegative integer data on a finite set. Neither bound H1 nor H2
alone would force zeros in general. Constant discrepancy one has no
large tail for L > 1. Discrepancies divisible by every modulus in
the window have no negative Fourier energy.

The two estimates together imply at least (L + 3)/6 exact equalities on each good block.
-/

namespace OMA.R_oeis_a144264_R1_H2_R1
open Finset OMA.S_oeis_a144264
open scoped Real


/-- Tail second moment of changes of size at least L on all sufficiently late blocks. -/
def H1 : Prop :=
  let D := fun k => Nat.dist (a014085 k) (a014085 (k+1))
  ∃ A : ℕ, ∀ L : ℕ, A ≤ L →
    (∑ k ∈ Ico (2*L^2) (4*L^2), if L ≤ D k then (D k : ℝ)^2 else 0) ≤ (1/4 : ℝ) * (L : ℝ)^4

/-- One-sided second moment of the real Fourier coefficients on a cofinal
sequence of blocks. The frequencies are 1 through m-1. -/
def H2 : Prop :=
  let D := fun k => Nat.dist (a014085 k) (a014085 (k+1))
  let z := fun m : ℕ => Complex.exp (2 * π * Complex.I / m)
  ∀ A : ℕ, ∃ L : ℕ, A ≤ L ∧
    (∑ m ∈ Ico L (2*L), ∑ r ∈ range (m-1),
      (max 0 (-(∑ k ∈ Ico (2*L^2) (4*L^2),
        (((z m ^ D k) ^ (r+1)).re))))^2) ≤ (3/2 : ℝ) * (L : ℝ)^4

lemma orthogonal (m d : ℕ) (hm : 0 < m) :
  let z := fun m : ℕ => Complex.exp (2 * π * Complex.I / m)
  (∑ r ∈ range m, ((z m ^ d) ^ r).re) = if m ∣ d then (m : ℝ) else 0 := by
  intro z
  have hz : IsPrimitiveRoot (z m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  rw [← Complex.re_sum]
  split
  next h =>
    rw [(hz.pow_eq_one_iff_dvd d).mpr h]
    simp
  next h =>
    have ne : z m ^ d ≠ 1 := mt (hz.pow_eq_one_iff_dvd d).mp h
    have hp : (z m ^ d)^m = 1 := by
      rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    rw [geom_sum_eq ne,hp]
    simp

/-- Nonzero differences have a small total weight, even with no
assumption that the moduli are prime or pairwise coprime. -/
lemma nonzero_weight (L d : ℕ) (hL : 0 < L) (hd : 0 < d) :
    L * (∑ m ∈ Ico L (2*L), if m ∣ d then m else 0) ≤ d^2 := by
  let S := (Ico L (2*L)).filter fun m => m ∣ d
  have aux (m) (hm : m ∈ S) : L ≤ m ∧ m * (d/m) = d ∧ 0 < d/m ∧ m ≤ d := by
    obtain ⟨h,div⟩ := mem_filter.mp hm
    have lo := (mem_Ico.mp h).1
    have up := Nat.le_of_dvd hd div
    exact ⟨lo,Nat.mul_div_cancel' div,Nat.div_pos up (hL.trans_le lo),up⟩
  have size : S.card ≤ d/L := by
    rw [show d/L = (Icc 1 (d/L)).card by rw [Nat.card_Icc,Nat.add_sub_cancel]]
    apply card_le_card_of_injOn (fun m => d/m)
    · intro m hm
      obtain ⟨lo,eq,pos,_⟩ := aux m hm
      exact mem_Icc.mpr ⟨pos,(Nat.le_div_iff_mul_le hL).mpr
        (by rw [mul_comm];exact (Nat.mul_le_mul_right _ lo).trans_eq eq)⟩
    · intro a ha b hb e
      obtain ⟨_,ea,pos,_⟩ := aux a ha
      have eb := (aux b hb).2.1
      change d/a = d/b at e
      rw [← e] at eb
      exact Nat.eq_of_mul_eq_mul_right pos (ea.trans eb.symm)
  rw [← sum_filter]
  have bound : L * S.card ≤ d := by
    exact (Nat.mul_le_mul_left L size).trans (Nat.mul_div_le d L)
  calc
    L * ∑ m ∈ S, m ≤ L * ∑ _m ∈ S, d :=
      Nat.mul_le_mul_left _ (sum_le_sum fun m hm => (aux m hm).2.2.2)
    _ = L * S.card * d := by rw [sum_const,smul_eq_mul,mul_assoc]
    _ ≤ d^2 := by rw [sq];exact Nat.mul_le_mul_right _ bound

lemma weight_sum (L : ℕ) (hL : 0 < L) :
    (∑ m ∈ Ico L (2*L), (m : ℝ)) * 2 = 3 * (L : ℝ)^2 - L := by
  have h := sum_range_add_sum_Ico (fun m : ℕ => m) (show L ≤ 2*L by omega)
  have e : (∑ m ∈ Ico L (2*L), m) * 2 + L = 3 * L^2 := by
    have a := sum_range_id_mul_two L
    have b := sum_range_id_mul_two (2*L)
    rw [Nat.mul_sub] at a b
    have la : L * 1 ≤ L * L := Nat.mul_le_mul_left _ hL
    have lb : 2*L * 1 ≤ 2*L * (2*L) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.sub_add_cancel la,Nat.sub_add_cancel lb]
  rw [eq_sub_iff_add_eq]
  have ec := congrArg (fun n : ℕ => (n : ℝ)) e
  push_cast at ec
  exact ec

lemma weight (L d : ℕ) (hL : 0 < L) :
    (L : ℝ) * (∑ m ∈ Ico L (2*L), if m ∣ d then (m : ℝ) else 0) ≤
      (if L ≤ d then (d : ℝ)^2 else 0) + ((3 * (L : ℝ)^3 - (L : ℝ)^2) / 2) * (if d = 0 then 1 else 0) := by
  by_cases e : d = 0
  · subst d
    simp only [if_neg (not_le.mpr hL),dvd_zero,if_true,zero_add,mul_one]
    nlinarith [congrArg (fun x : ℝ => (L : ℝ)*x) (weight_sum L hL)]
  · rw [if_neg e,mul_zero,add_zero]
    split
    next => exact_mod_cast nonzero_weight L d hL (Nat.pos_of_ne_zero e)
    next small =>
      have empty : (∑ m ∈ Ico L (2*L), if m ∣ d then (m : ℝ) else 0) = 0 := by
        apply sum_eq_zero
        intro m hm
        exact if_neg fun hd => small ((mem_Ico.mp hm).1.trans
          (Nat.le_of_dvd (Nat.pos_of_ne_zero e) hd))
      rw [empty,mul_zero]

/-- Real part of one orthogonality sum, with the principal term separated. -/
lemma per_modulus (B : Finset ℕ) (D : ℕ → ℕ) (m : ℕ) (hm : 0 < m) :
  let z := fun m : ℕ => Complex.exp (2 * π * Complex.I / m)
  (∑ k ∈ B, if m ∣ D k then (m : ℝ) else 0) =
    (∑ r ∈ range (m-1), ∑ k ∈ B, ((z m ^ D k) ^ (r+1)).re) + B.card := by
  intro z
  have each (k : ℕ) : (if m ∣ D k then (m : ℝ) else 0) =
      (∑ r ∈ range (m-1), ((z m ^ D k) ^ (r+1)).re) + 1 := by
    rw [← orthogonal m (D k) hm]
    have e := sum_range_succ' (fun r => ((z m ^ D k) ^ r).re) (m-1)
    rw [Nat.sub_add_cancel hm,pow_zero,Complex.one_re] at e
    exact e
  simp_rw [each]
  rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul,mul_one]

lemma loss (x t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 2*t*x + (max 0 (-x))^2 + t^2 := by
  nlinarith [sq_nonneg (max 0 (-x) - t),
    mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (-x)) ht]

/-- A one-sided estimate: negative energy pays for every deficit
relative to the principal term. -/
lemma fourier_lower (B : Finset ℕ) (D : ℕ → ℕ) (L : ℕ) (hL : 0 < L)
    (t : ℝ) (ht : 0 ≤ t) :
  let z := fun m : ℕ => Complex.exp (2 * π * Complex.I / m)
  let X := fun (m r : ℕ) => ∑ k ∈ B, ((z m ^ D k) ^ (r+1)).re
  2 * t * L * B.card ≤
    2 * t * (∑ m ∈ Ico L (2*L), ∑ k ∈ B, if m ∣ D k then (m : ℝ) else 0) +
    (∑ m ∈ Ico L (2*L), ∑ r ∈ range (m-1), (max 0 (-X m r))^2) +
    (3/2 : ℝ) * L * (L-1) * t^2 := by
  intro z X
  let J := Ico L (2*L)
  have hc : J.card = L := by unfold J;rw [Nat.card_Ico];omega
  have one (m) (hm : m ∈ J) :
      2 * t * B.card ≤
        2 * t * (∑ k ∈ B, if m ∣ D k then (m : ℝ) else 0) +
        (∑ r ∈ range (m-1), (max 0 (-X m r))^2) + ((m : ℝ)-1) * t^2 := by
    have pm := hL.trans_le (mem_Ico.mp hm).1
    have b := sum_nonneg (s := range (m-1)) fun r _ =>
      loss (X m r) t ht
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
      Nat.cast_sub pm,Nat.cast_one] at b
    have e : (∑ k ∈ B, if m ∣ D k then (m : ℝ) else 0) =
        (∑ r ∈ range (m-1), X m r) + B.card := per_modulus B D m pm
    rw [e]
    linarith
  have a := sum_le_sum one
  rw [sum_const,hc,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← sum_mul,sum_sub_distrib,sum_const,hc,nsmul_eq_mul,mul_one] at a
  have ws : (∑ m ∈ J, (m : ℝ)) * 2 = 3 * (L : ℝ)^2 - L := weight_sum L hL
  unfold J at a ws
  linarith only [a,congrArg (fun y : ℝ => y * (1/2 : ℝ) * t^2) ws]

lemma discrepancy_upper (B : Finset ℕ) (D : ℕ → ℕ) (L : ℕ) (hL : 0 < L) :
    (L : ℝ) * (∑ m ∈ Ico L (2*L), ∑ k ∈ B, if m ∣ D k then (m : ℝ) else 0) ≤
      (∑ k ∈ B, if L ≤ D k then (D k : ℝ)^2 else 0) +
      ((3 * (L : ℝ)^3 - (L : ℝ)^2) / 2) * (B.filter fun k => D k = 0).card := by
  rw [sum_comm]
  have h := sum_le_sum (s := B) fun k _ => weight L (D k) hL
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_boole] at h
  exact h

/-- An unconditional inequality for arbitrary input, interval length
and nonnegative parameter t. Optimizing t gives a quadratic obstruction
to a block without zeros. -/
theorem tradeoff (B : Finset ℕ) (D : ℕ → ℕ) (L : ℕ) (hL : 0 < L)
    (t : ℝ) (ht : 0 ≤ t) :
  let z := fun m : ℕ => Complex.exp (2 * π * Complex.I / m)
  let T := ∑ k ∈ B, if L ≤ D k then (D k : ℝ)^2 else 0
  let Z := (B.filter fun k => D k = 0).card
  let E := ∑ m ∈ Ico L (2*L), ∑ r ∈ range (m-1),
    (max 0 (-(∑ k ∈ B, ((z m ^ D k) ^ (r+1)).re)))^2
  2*t*((L : ℝ)^2 * B.card - T - (3*(L : ℝ)^3 - (L : ℝ)^2)/2 * Z) ≤
    L * E + (3/2 : ℝ) * (L : ℝ)^2 * (L-1) * t^2 := by
  intro z T Z E
  have low := fourier_lower B D L hL t ht
  dsimp only at low
  unfold T Z E z
  linarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) L),
    mul_le_mul_of_nonneg_left (discrepancy_upper B D L hL) ht]

/-- Optimized form. A positive deficit left by the tail and the zeros
forces a definite amount of negative Fourier energy. -/
theorem deficit (B : Finset ℕ) (D : ℕ → ℕ) (L : ℕ) (hL : 1 < L) :
  let z := fun m : ℕ => Complex.exp (2 * π * Complex.I / m)
  let T := ∑ k ∈ B, if L ≤ D k then (D k : ℝ)^2 else 0
  let Z := (B.filter fun k => D k = 0).card
  let E := ∑ m ∈ Ico L (2*L), ∑ r ∈ range (m-1),
    (max 0 (-(∑ k ∈ B, ((z m ^ D k) ^ (r+1)).re)))^2
  let U := (L : ℝ)^2 * B.card - T - (3*(L : ℝ)^3 - (L : ℝ)^2)/2 * Z
  (max 0 U)^2 ≤ (3/2 : ℝ) * (L : ℝ)^3 * (L-1) * E := by
  intro z T Z E U
  let c := (3/2 : ℝ) * (L : ℝ)^2 * (L-1)
  have p : 1 < (L : ℝ) := by exact_mod_cast hL
  have hc : 0 < c := by unfold c;positivity
  by_cases hu : 0 < U
  · rw [max_eq_right hu.le]
    have h : 2*(U/c)*U ≤ L * E + c*(U/c)^2 :=
      tradeoff B D L (by omega) (U/c) (by positivity)
    have e : (3/2 : ℝ) * (L : ℝ)^3 * (L-1) * E = c * L * E := by unfold c;ring
    rw [e]
    field_simp at h
    linarith
  · rw [max_eq_left (le_of_not_gt hu),zero_pow (by decide : 2 ≠ 0)]
    have he : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    positivity

/-- A quantitative criterion for arbitrary discrepancies. A block of
2 L² comparisons contains at least (L + 3)/6 exact matches. -/
theorem count_zeros (B : Finset ℕ) (D : ℕ → ℕ) (L : ℕ) (hL : 0 < L)
    (card : B.card = 2*L^2)
    (variation : (∑ k ∈ B, if L ≤ D k then (D k : ℝ)^2 else 0) ≤ (1/4 : ℝ) * (L : ℝ)^4) :
  let z := fun m : ℕ => Complex.exp (2 * π * Complex.I / m)
  (∑ m ∈ Ico L (2*L), ∑ r ∈ range (m-1),
      (max 0 (-(∑ k ∈ B, (((z m ^ D k) ^ (r+1)).re))))^2) ≤ (3/2 : ℝ) * (L : ℝ)^4 →
  L + 3 ≤ 6*(B.filter fun k => D k = 0).card := by
  intro z energy
  have low := tradeoff B D L hL L (by positivity)
  dsimp only at low
  rw [card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at low
  have p : 0 < (L : ℝ) := by exact_mod_cast hL
  have bound : (L : ℝ) + 3 ≤ 6*((B.filter fun k => D k = 0).card : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (L : ℝ)^4 by positivity)
    unfold z at energy
    have hZ : 0 ≤ (L : ℝ)^3 * ((B.filter fun k => D k = 0).card : ℝ) := by positivity
    linarith only [low,hZ,mul_le_mul_of_nonneg_left variation p.le,
      mul_le_mul_of_nonneg_left energy p.le]
  exact_mod_cast bound

/-- The estimates force many equal neighboring prime counts, even
when restricted to blocks lying beyond any prescribed cutoff. -/
theorem blocks (h1 : H1) (h2 : H2) (M : ℕ) :
    ∃ L : ℕ, M < L ∧ L + 3 ≤ 6*((Ico (2*L^2) (4*L^2)).filter
      fun k => a014085 k = a014085 (k+1)).card := by
  obtain ⟨A,hA⟩ := h1
  obtain ⟨L,hl,he⟩ := h2 (max A (M+1))
  let B := Ico (2*L^2) (4*L^2)
  let D := fun k => Nat.dist (a014085 k) (a014085 (k+1))
  have card : B.card = 2*L^2 := by unfold B;rw [Nat.card_Ico];omega
  have eq : (B.filter fun k => a014085 k = a014085 (k+1)) =
      B.filter fun k => D k = 0 := by
    ext k
    simp only [mem_filter,D]
    exact and_congr_right fun _ => ⟨Nat.dist_eq_zero,Nat.eq_of_dist_eq_zero⟩
  refine ⟨L,by omega,?_⟩
  rw [show Ico (2*L^2) (4*L^2) = B by rfl,eq]
  exact count_zeros B D L (by omega) card (hA L (by omega)) he

theorem main : H1 → H2 → OMA.R_oeis_a144264_R1.H2 := by
  intro h1 h2 M hM
  obtain ⟨L,hl,h⟩ := blocks h1 h2 M
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((Ico (2*L^2) (4*L^2)).filter
    fun k => a014085 k = a014085 (k+1)).card by omega)
  obtain ⟨hi,e⟩ := mem_filter.mp hk
  exact ⟨k,hl.trans_le ((show L ≤ 2*L^2 by nlinarith).trans (mem_Ico.mp hi).1),e⟩


end OMA.R_oeis_a144264_R1_H2_R1
