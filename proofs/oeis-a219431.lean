import OMAStatements.S_oeis_a219431
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A219431 (Paul D. Hanna), https://oeis.org/A219430, https://oeis.org/A015128
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/31472 (@Volkopat)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/275796 (@kernl)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/320932 (@scsa007316)
-- Retain the reduction to rectangular partitions. Pair them by
-- transposition directly in ZMod 4, then induct on the convolution.

namespace Rectangular
open PowerSeries Finset OMA.S_oeis_a219431
abbrev R := ZMod 4

theorem rectangles (N : ℕ) (hN : 0<N) :
    (overpartitionCount N : R) = ∑ _d ∈ N.divisors, (2:R) := by
  classical
  let S := univ.filter (fun p : Nat.Partition N => p.parts.toFinset.card=1)
  have red : (overpartitionCount N:R) = ∑ _p ∈ S, (2:R) := by
    rw [overpartitionCount,Nat.cast_sum]
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    have nz : p.parts ≠ 0 := fun t => by have := p.parts_sum; simp [t] at this; omega
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero nz
    have pos := card_pos.mpr ⟨x,Multiset.mem_toFinset.mpr hx⟩
    rw [Nat.cast_pow,Nat.cast_ofNat]
    split
    · rename_i h; rw [h,pow_one]
    · have b : p.parts.toFinset.card = 2+(p.parts.toFinset.card-2) := by omega
      rw [b,pow_add,show (2:R)^2=0 by decide,zero_mul]
  rw [red]
  symm
  let row (d : ℕ) (hd : d ∈ N.divisors) : Nat.Partition N :=
    { parts := Multiset.replicate (N/d) d
      parts_pos := fun h => by
        have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hN
        rw [Multiset.mem_replicate] at h
        omega
      parts_sum := by
        rw [Multiset.sum_replicate,smul_eq_mul,Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1] }
  have shape (d : ℕ) (hd : d ∈ N.divisors) : (row d hd).parts.toFinset = {d} := by
    have h := (Nat.mem_divisors.mp hd).1
    have v := Nat.div_pos (Nat.le_of_dvd hN h) (Nat.pos_of_dvd_of_pos h hN)
    ext x
    simp [row,v.ne']
  refine sum_bij row ?_ ?_ ?_ (by intros; rfl)
  · intro d hd; simp [S,shape]
  · intro a ha b hb e
    apply singleton_injective
    rw [←shape a ha,←shape b hb,e]
  · intro p hp
    obtain ⟨d,hd⟩ := card_eq_one.mp (mem_filter.mp hp).2
    have eq : p.parts = Multiset.replicate p.parts.card d := by
      apply Multiset.eq_replicate_card.mpr
      intro x hx
      exact mem_singleton.mp (hd ▸ Multiset.mem_toFinset.mpr hx)
    have t := p.parts_sum
    rw [eq,Multiset.sum_replicate,smul_eq_mul] at t
    have dv : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨⟨_,by rw [mul_comm];exact t.symm⟩,hN.ne'⟩
    have ds := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp dv).1 hN
    refine ⟨d,dv,?_⟩
    have card : N/d = p.parts.card := by
      conv_lhs => rw [← t]
      exact Nat.mul_div_cancel _ ds
    ext x
    change Multiset.count x (Multiset.replicate (N/d) d) = _
    rw [card,←eq]

theorem square (n : ℕ) (h : 0<n) : (overpartitionCount (n^2) : R) = 2 := by
  let D := (n^2).divisors
  have z : 0<n^2 := Nat.pow_pos h
  have mem : n ∈ D := Nat.mem_divisors.mpr ⟨dvd_pow_self _ (by decide),z.ne'⟩
  have swap (d : ℕ) (hd : d ∈ D.erase n) : n^2/d ∈ D.erase n := by
    obtain ⟨ne,dv⟩ := mem_erase.mp hd
    have dd := (Nat.mem_divisors.mp dv).1
    refine mem_erase.mpr ⟨?_,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dd,z.ne'⟩⟩
    intro e
    have w := Nat.mul_div_cancel' dd
    rw [e,pow_two] at w
    exact ne (Nat.eq_of_mul_eq_mul_right h w)
  rw [rectangles _ z,← add_sum_erase _ _ mem]
  refine add_eq_left.mpr ?_
  apply sum_involution (fun d _ => n^2/d)
  · exact fun _ _ => by decide
  · intro d hd _ e
    obtain ⟨ne,dv⟩ := mem_erase.mp hd
    have w := Nat.mul_div_cancel' (Nat.mem_divisors.mp dv).1
    rw [e,pow_two] at w
    exact ne (by nlinarith)
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp (mem_erase.mp hd).2).1 z.ne'
  · exact swap

lemma base : coeff 0 Fseries = 1 := by simp [Fseries,overpartitionCount]
lemma positive (n : ℕ) (h : 0<n) : ((coeff n Fseries : ℤ) : R) = 2 := by
  simp [Fseries,square n h]

theorem logCoefficient (A : PowerSeries ℤ) (h : Fseries*A=X*derivative ℤ Fseries)
    (n : ℕ) : ((coeff n A : ℤ) : R) = 2*(n:R) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff n) h
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff,map_mul,←coeff_zero_eq_constantCoeff_apply,base,one_mul,map_mul,constantCoeff_X,zero_mul] at e
      simp [e]
    | succ m =>
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ',base,one_mul,Nat.sub_zero,coeff_succ_X_mul,coeff_derivative] at e
      have t := congrArg (Int.castRingHom R) e
      simp only [map_add,map_mul,map_one,map_natCast,map_sum,Int.coe_castRingHom] at t
      have zz : ∑ i ∈ range (m+1), ((coeff (i+1) Fseries:ℤ):R)*((coeff (m+1-(i+1)) A:ℤ):R) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        rw [positive _ (by omega),ih _ (by omega),← mul_assoc,show (2:R)*2=0 by decide,zero_mul]
      rw [zz,zero_add,positive _ (by omega)] at t
      simpa using t

end Rectangular

open OMA.S_oeis_a219431 Rectangular PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a219431.main := by
  intro A h n
  have odd := logCoefficient A h (2*n+1)
  have even := logCoefficient A h (2*n)
  have a := ZMod.val_intCast (n:=4) (coeff (2*n+1) A)
  have b := ZMod.val_intCast (n:=4) (coeff (2*n) A)
  rw [odd] at a
  rw [even] at b
  push_cast at a b
  have e : ∀ x:R, 2*(2*x+1)=2 ∧ 2*(2*x)=0 := by decide
  rw [(e _).1] at a
  rw [(e _).2] at b
  exact ⟨a.symm.trans (by decide),b.symm.trans (by decide)⟩
