import OMAStatements.S_oeis_a375452
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open PowerSeries

-- Problem: A375452: Expansion of g.f. A(x) satisfying [x^n] x*A'(x) / (1 - n*A(x)) = n^n for n >= 1.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/- The parity pattern is shared with proofs/oeis-a375449.lean on main.
For this diagonal n^n, first cancel n in ℤ. At even n the quotient reduces to
D(A) modulo two. At odd n compare the quotient with X/(1-X) one degree at a time. -/

namespace OeisA375452Proof

open OMA.S_oeis_a375452
open Classical

noncomputable section

abbrev R := PowerSeries (ZMod 2)
abbrev red := PowerSeries.map (Int.castRingHom (ZMod 2))

def D {K : Type} [CommRing K] (A : PowerSeries K) :=
  mk fun i => (i : K) * coeff i A

lemma mapD (A) : red (xDeriv A) = D (red A) := by ext; simp [red,xDeriv,D]

-- Multiplying the quotient by A gains one degree of agreement.
-- This works over the integers as well as modulo two.
lemma strict {K : Type} [CommRing K] {A B Q S : PowerSeries K} {u : K} {n : ℕ}
    (a : constantCoeff A = 0) (b : constantCoeff B = 0)
    (q : Q * (1-C u*A) = D A) (s : S * (1-C u*B) = D B)
    (h : X^n ∣ A-B) : X^(n+1) ∣ A*Q-B*S := by
  have d : X^n ∣ D A-D B := by
    rw [X_pow_dvd_iff] at h ⊢
    intro i hi
    rw [map_sub,D,D,coeff_mk,coeff_mk,← mul_sub,← map_sub,h i hi,mul_zero]
  have e : X^n ∣ Q-S := by
    have unit : IsUnit (1-C u*A) := isUnit_iff_constantCoeff.mpr (by simp [a])
    rw [← unit.dvd_mul_right]
    convert dvd_add d (dvd_mul_of_dvd_right h (C u*S)) using 1
    linear_combination q - s
  have z : X ∣ S := by
    rw [X_dvd_iff]
    simpa [D,b] using congrArg constantCoeff s
  rw [pow_succ']
  convert dvd_add (mul_dvd_mul (X_dvd_iff.mpr a) e) (mul_dvd_mul z h) using 1
  ring

lemma diagonal {A Q : PowerSeries ℤ} {n : ℕ}
    (q : Q * (1-C (n:ℤ)*A) = xDeriv A) :
    coeff n Q = n * (coeff n A + coeff n (A*Q)) := by
  have eq : Q = xDeriv A + C (n:ℤ)*(A*Q) := by linear_combination q
  simpa only [map_add,coeff_C_mul,xDeriv,coeff_mk,mul_add] using congrArg (coeff n) eq

-- Writing k = j+2 avoids the truncated subtractions in the digit test.
def hit (n : ℕ) := n = 1 ∨ ∃ j : ℕ, n+2 = 4*2^j ∨ n+1 = 4*2^j

lemma not_zero : ¬hit 0 := by rintro (h|⟨j,h⟩) <;> omega

lemma double (m : ℕ) : hit (2*m) ↔ Odd m ∧ hit m := by
  unfold hit
  rw [Nat.odd_iff]
  constructor
  · rintro (h|⟨_|j,h⟩)
    · omega
    · simp at h; omega
    · rw [pow_succ'] at h
      exact ⟨by omega,Or.inr ⟨j,by omega⟩⟩
  · rintro ⟨o,h|⟨j,h⟩⟩
    · exact Or.inr ⟨0,by simp [h]⟩
    · exact Or.inr ⟨j+1,by rw [pow_succ']; omega⟩

lemma paired (m : ℕ) (p : 0 < m) : hit (2*m) ↔ hit (2*m+1) := by
  constructor <;> rintro (h|⟨j,h⟩)
  · omega
  · exact Or.inr ⟨j,by omega⟩
  · omega
  · exact Or.inr ⟨j,by omega⟩

-- B encodes the conjectured odd coefficients. S is its logarithmic quotient.
def B : R := mk fun n => if hit n then 1 else 0
def S : R := mk fun n => if n=0 then 0 else 1

lemma model : S * (1-B) = D B := by
  have h : (1-X) * S = X := by ext (_|_|i) <;> simp [S,sub_mul,coeff_X]
  apply mul_left_cancel₀ (show (1-X:R) ≠ 0 by
    intro he
    have := congrArg constantCoeff he
    simp at this)
  rw [← mul_assoc,h]
  ext (_|_|i)
  · simp [D,sub_mul]
  · simp [D,B,sub_mul,not_zero,show hit 1 from Or.inl rfl]
  rw [sub_mul,one_mul,map_sub,coeff_succ_X_mul,coeff_succ_X_mul,map_sub,coeff_one,
    if_neg (by omega)]
  simp only [D,coeff_mk,Nat.cast_succ (i+1)]
  rcases Nat.even_or_odd (i+1) with e|o
  · rw [e.natCast_zmod_two]
    obtain ⟨m,hm⟩ := e
    rw [show i+2 = 2*m+1 by omega, show i+1 = 2*m by omega]
    simp [B,paired m (by omega),show ∀ z : ZMod 2, -z=z by decide]
  · rw [o.natCast_zmod_two,show (1:ZMod 2)+1=0 by decide]
    simp

-- The product rule yields 2 A D(A) = D(A²) over ℤ. Cancel 2 before
-- reducing modulo 2, where the Frobenius map doubles all degrees.
lemma even_conv (A : PowerSeries ℤ) (m : ℕ) :
    coeff (2*m) (red (A*xDeriv A)) = m * coeff m (red A) := by
  have d (F) : xDeriv F = X * derivative ℤ F := by
    ext (_|i) <;> simp [xDeriv,coeff_derivative,mul_comm]
  have h : 2*(A*xDeriv A) = xDeriv (A^2) := by
    rw [d,d,derivative_pow]
    norm_num
    ring
  have t := congrArg (coeff (2*m)) h
  rw [show (2:PowerSeries ℤ)=C 2 from rfl,coeff_C_mul] at t
  conv_rhs at t => rw [xDeriv,coeff_mk,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  have g := mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) t
  have s : expand 2 two_ne_zero (red A) = (red A)^2 := by
    simpa [PowerSeries.expand] using MvPowerSeries.map_frobenius_expand (f:=red A) 2 (by decide)
  have y := congrArg (coeff (2*m)) s
  rw [coeff_expand_mul,← map_pow] at y
  rw [y]
  simp only [red,coeff_map,g,Int.coe_castRingHom,Int.cast_mul,Int.cast_natCast]

lemma identify {A : PowerSeries ℤ} (ha : IsA375452 A) : red A = B := by
  have a : constantCoeff (red A) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [red,coeff_map,ha.1,map_zero]
  have b : constantCoeff B = 0 := by simp [B,not_zero]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  cases n with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply,a,b]
  | succ j =>
    let n := j+1
    change coeff n (red A) = coeff n B
    obtain ⟨Q,q,v⟩ := ha.2 n (by omega)
    have qr := congrArg red q
    rw [map_mul,map_sub,map_mul,map_one,show red (C (n:ℤ)) = C (n:ZMod 2) by simp [red],mapD] at qr
    rcases Nat.even_or_odd n with e|o
    · have z := e.natCast_zmod_two
      obtain ⟨m,hm⟩ := e
      have nm : n = 2*m := by omega
      have r : (n:ℤ)^j = coeff n A + coeff n (A*Q) := by
        apply mul_left_cancel₀ (by positivity : (n:ℤ) ≠ 0)
        rw [← pow_succ']
        exact v.symm.trans (diagonal q)
      have w : red (A*Q) = red (A*xDeriv A) := by
        simp only [z,map_zero,zero_mul,sub_zero,mul_one] at qr
        rw [map_mul,map_mul,qr,mapD]
      have l : (n:ZMod 2)^j = coeff n (red A) + coeff n (red (A*Q)) := by
        simpa only [red,coeff_map,map_pow,map_add,Int.coe_castRingHom,Int.cast_natCast]
          using congrArg (Int.castRingHom (ZMod 2)) r
      rw [z,zero_pow (by omega : j ≠ 0),w,nm,even_conv,ih m (by omega)] at l
      rw [nm,eq_neg_of_add_eq_zero_left l.symm,show ∀ x : ZMod 2, -x=x by decide]
      simp only [B,coeff_mk,double]
      rcases Nat.even_or_odd m with p|p
      · simp [p.natCast_zmod_two,Nat.not_odd_iff_even.mpr p]
      · simp [p.natCast_zmod_two,p]
    · have h : X^n ∣ red A - B := by
        rw [X_pow_dvd_iff]
        intro i hi
        rw [map_sub,ih i hi,sub_self]
      have u := o.natCast_zmod_two
      rw [u] at qr
      have s : S*(1-C (1:ZMod 2)*B) = D B := by simpa using model
      have t := X_pow_dvd_iff.mp (strict a b qr s h) n (by omega)
      have d : D (red A)-D B = red Q-S-C (1:ZMod 2)*(red A*red Q-B*S) := by
        rw [← qr,← s]
        ring
      have z : coeff n (red Q) = coeff n S := by
        simp [red,v,u,S,show n ≠ 0 by omega]
      have l := congrArg (coeff n) d
      rw [map_sub,D,D,coeff_mk,coeff_mk,u,one_mul,one_mul,map_sub,map_sub,z,sub_self,
        coeff_C_mul,t,mul_zero,sub_zero] at l
      exact sub_eq_zero.mp l

end
end OeisA375452Proof

open OeisA375452Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a375452.main := by
  intro A hA n hn
  have h : ((coeff n A : ℤ) : ZMod 2) = coeff n B :=
    congrArg (coeff n) (identify hA)
  rw [← ZMod.intCast_eq_one_iff_odd,h,B,coeff_mk]
  have t : hit n ↔ ∃ k : ℕ, 1 < k ∧ (n=2^k-2 ∨ n=2^k-1) := by
    constructor
    · rintro (e|⟨j,e⟩)
      · omega
      · exact ⟨j+2,by omega,by rw [pow_add]; omega⟩
    · rintro ⟨_|_|j,p,e⟩
      · omega
      · omega
      · rw [pow_add] at e
        exact Or.inr ⟨j,by omega⟩
  by_cases p : hit n <;> simp [p,← t]
