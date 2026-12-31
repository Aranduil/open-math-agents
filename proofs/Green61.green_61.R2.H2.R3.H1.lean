import OMAReductions.R_Green61_green_61_R2_H2_R3
import Mathlib

/-!
Translate the represented squares by all negatives of elements of P.
Unique representations fit in (P-P)+R. For a repeated representation
with shifts p and q, the two roots solve i^2-j^2=p-q. This bounds the
number of repetitions using only the divisor estimate.
-/
namespace MixedSquares

open Finset Filter
open scoped Pointwise Classical

-- Divisor estimates from @kumagi in Green61 R2.H2.R3.
private theorem eventual_pow (b : ℕ) : ∃ L : ℕ, ∀ n ≥ L, n^b ≤ 2^n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) b
    (show (1:ℝ) < 2 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  obtain ⟨L,hL⟩ := eventually_atTop.1 h
  refine ⟨L, fun n hn => ?_⟩
  have hh := hL n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^b),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n), one_mul] at hh
  exact_mod_cast hh

/-- Small primes cost one constant each, independent of the integer. -/
private theorem divisor_power (b : ℕ) : ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 →
    n.divisors.card ^ b ≤ C * n := by
  obtain ⟨L,hL⟩ := eventual_pow (b+1)
  let c := (L+2)^b
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c^(2^b), fun n hn => ?_⟩
  have localBound (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1)^b ≤ (if p < 2^b then c else 1) * p ^ n.factorization p := by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    generalize n.factorization p = e
    split_ifs with h
    · by_cases he : L+1 ≤ e
      · have aux := hL (e+1) (by omega)
        rw [pow_succ, pow_succ] at aux
        have small : (e+1)^b ≤ 2^e :=
          Nat.le_of_mul_le_mul_right (le_trans
            (Nat.mul_le_mul_left _ (show 2 ≤ e+1 by omega)) aux) (by decide)
        exact small.trans ((Nat.pow_le_pow_left h2 _).trans (Nat.le_mul_of_pos_left _ hc))
      · exact (Nat.pow_le_pow_left (by omega : e+1 ≤ L+2) b).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
    · rw [one_mul]
      apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := e)) b).trans
      rw [← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt h) _
  rw [Nat.card_divisors hn, ← prod_pow]
  apply (prod_le_prod (fun _ _ => Nat.zero_le _) localBound).trans
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn, ← prod_filter, prod_const]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right hc
  exact (card_le_card (show {p ∈ n.primeFactors | p < 2^b} ⊆ range (2^b) from
    fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)

private theorem divisor_budget (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∀ d : ℕ,
    d ≠ 0 → d ≤ (k^B)^2 → d.divisors.card ≤ k := by
  obtain ⟨C,hC⟩ := divisor_power (B*2+1)
  refine ⟨C, fun k hk d hd h => ?_⟩
  apply (Nat.pow_le_pow_iff_left (show B*2+1 ≠ 0 by omega)).mp
  apply (hC d hd).trans
  rw [pow_succ, pow_mul, mul_comm _ k]
  exact Nat.mul_le_mul hk h


-- The fibre argument below is adapted from @kumagi's structured estimate in R2.H2.R3.
private theorem pairs {k N : ℕ}
    (tau : ∀ d : ℕ, d ≠ 0 → d ≤ N^2 → d.divisors.card ≤ k)
    (P R : Finset ℕ) (d : ℤ) :
    let S := {i ∈ Icc 1 N | i^2 ∈ P+R};
    #{z ∈ S.offDiag | (z.1 : ℤ)^2 - (z.2 : ℤ)^2 = d} ≤ k := by
  let S := {i ∈ Icc 1 N | i^2 ∈ P+R}
  let F := {z ∈ S.offDiag | (z.1 : ℤ)^2 - (z.2 : ℤ)^2 = d}
  change #F ≤ k
  have eq (z) (hz : z ∈ F) :
      d = ((z.1 : ℤ) - z.2) * (z.1 + (z.2 : ℤ)) := by
    rw [← (mem_filter.mp hz).2]
    ring
  have basic (z) (hz : z ∈ F) : (z.1:ℤ) - z.2 ≠ 0 ∧ 0 < (z.1:ℤ) + z.2 ∧
      d.natAbs ≤ N^2 := by
    obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp (mem_filter.mp hz).1
    obtain ⟨il,ih⟩ := mem_Icc.mp (mem_filter.mp hi).1
    obtain ⟨jl,jh⟩ := mem_Icc.mp (mem_filter.mp hj).1
    have e : d = (z.1:ℤ)^2 - (z.2:ℤ)^2 := by rw [eq z hz]; ring
    have i2 := Nat.pow_le_pow_left ih 2
    have j2 := Nat.pow_le_pow_left jh 2
    rw [e, ← Nat.cast_pow, ← Nat.cast_pow]
    omega
  by_cases ne : F.Nonempty
  · obtain ⟨z,hz⟩ := ne
    have hd : d.natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero,eq z hz]
      exact mul_ne_zero (basic z hz).1 (basic z hz).2.1.ne'
    refine le_trans ?_ (tau _ hd (basic z hz).2.2)
    apply card_le_card_of_injOn (fun w => ((w.1:ℤ)-w.2).natAbs)
    · intro w hw
      exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨_,eq w hw⟩,hd⟩
    · intro v hv w hw h
      have e := (eq v hv).symm.trans (eq w hw)
      obtain ⟨hn,hv',_⟩ := basic v hv
      have hw' := (basic w hw).2.1
      rcases Int.natAbs_eq_natAbs_iff.mp h with he | he
      · rw [← he] at e
        have := mul_left_cancel₀ hn e
        exact Prod.ext (by omega) (by omega)
      · rw [he,neg_mul,← mul_neg] at e
        have := mul_left_cancel₀ (basic w hw).1 e
        omega
  · change #F ≤ k
    rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
    exact Nat.zero_le _


private theorem mixed {k N : ℕ}
    (tau : ∀ d : ℕ, d ≠ 0 → d ≤ N^2 → d.divisors.card ≤ k)
    (P R : Finset ℕ)
    (hP : #(P.image (Nat.cast : ℕ → ℤ) - P.image (Nat.cast : ℕ → ℤ)) ≤ k*#P) :
    #{i ∈ Icc 1 N | i^2 ∈ P+R} ≤ k*(#P+#R) := by
  by_cases h : P.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp
  let S := {i ∈ Icc 1 N | i^2 ∈ P+R}
  let A := S ×ˢ P
  let f := fun x : ℕ × ℕ => (x.1:ℤ)^2 - x.2
  let bad := fun x => ∃ y ∈ A, f x = f y ∧ x ≠ y
  let D := P.image (Nat.cast : ℕ → ℤ) - P.image (Nat.cast : ℕ → ℤ)
  have single : #{x ∈ A | ¬ bad x} ≤ (k*#P)*#R := by
    have upper : #(D + R.image (Nat.cast : ℕ → ℤ)) ≤ (k*#P)*#R :=
      card_add_le.trans (Nat.mul_le_mul hP card_image_le)
    refine le_trans ?_ upper
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hi,hp⟩ := mem_product.mp (mem_filter.mp hx).1
      obtain ⟨a,ha,b,hb,hab⟩ := mem_add.mp (mem_filter.mp hi).2
      have eq : (a:ℤ)+b = (x.1:ℤ)^2 := by exact_mod_cast hab
      exact mem_add.mpr ⟨_,mem_sub.mpr ⟨_,mem_image_of_mem _ ha,
        _,mem_image_of_mem _ hp,rfl⟩,_,mem_image_of_mem _ hb,by unfold f; omega⟩
    · intro x hx y hy he
      by_contra hn
      exact (mem_filter.mp hx).2 ⟨y,(mem_filter.mp hy).1,he,hn⟩
  let C := {x ∈ A | bad x}
  have more (x) (hx : x ∈ C) : ∃ y ∈ A, f x = f y ∧ x ≠ y := (mem_filter.mp hx).2
  choose! y hy using more
  let g := fun x : ℕ × ℕ => (x.2,(y x).2)
  have maps : ∀ x ∈ C, g x ∈ P ×ˢ P := by
    intro x hx
    exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hx).1).2,
      (mem_product.mp (hy x hx).1).2⟩
  have fibres : ∀ u ∈ P ×ˢ P, #{x ∈ C | g x = u} ≤ k := by
    intro u _
    refine le_trans ?_ (pairs tau P R ((u.1:ℤ)-u.2))
    apply card_le_card_of_injOn (fun x => (x.1,(y x).1))
    · intro x hx
      obtain ⟨hc,hu⟩ := mem_filter.mp hx
      obtain ⟨ha,he,hn⟩ := hy x hc
      unfold f at he
      have ne : x.1 ≠ (y x).1 := by
        intro hxy
        rw [hxy] at he
        exact hn (Prod.ext hxy (by omega))
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp hc).1).1,
        (mem_product.mp ha).1, ne⟩, ?_⟩
      rw [← hu]
      dsimp [g]
      omega
    · intro x hx w hw he
      have e₁ := congrArg Prod.fst he
      have e₂ := congrArg Prod.fst ((mem_filter.mp hx).2.trans (mem_filter.mp hw).2.symm)
      exact Prod.ext e₁ e₂
  have repeated := card_le_mul_card_image_of_maps_to maps k fibres
  rw [card_product] at repeated
  have bound : #C + #{x ∈ A | ¬ bad x} ≤ k*(#P*#P) + (k*#P)*#R :=
    Nat.add_le_add repeated single
  unfold C at bound
  rw [card_filter_add_card_filter_not] at bound
  change #S ≤ _
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr h)
  calc
    #S * #P = #A := (card_product S P).symm
    _ ≤ _ := bound
    _ = k*(#P+#R)*#P := by ring

end MixedSquares

theorem OMA.solution : OMA.R_Green61_green_61_R2_H2_R3.H1 := by
  intro B
  obtain ⟨K,hK⟩ := MixedSquares.divisor_budget B
  refine ⟨K+1, fun k hk P R _ _ hP _ => ?_⟩
  exact (MixedSquares.mixed (hK k (by omega)) P R hP).trans
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) k))
