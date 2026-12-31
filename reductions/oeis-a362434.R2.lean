import OMAStatements.S_oeis_a362434
import Mathlib

-- Reduction oeis-a362434.R2
-- Credit: @huynd2210
-- Enumeration, four exhibited pairs and telescoping series adapted from
-- OMA R1 by @RoaringRagnar. The mod-144 sieve is due to @Rexarrior.

/-!
At a proposed term, remove the entire index classes 7, 17 and 20 mod 24,
apart from the first term. Fixed congruences alone cannot do this.
The key is a moving Lucas modulus whose index depends on the common
power of two in two displacements. At the first unmatched bit one
or both Fibonacci multipliers change sign. The Jacobi symbols rule
out all three sign patterns. A second family of multipliers, by 5
and 25, is needed when comparing to the reflected index -4.

H1 and H2 treat the remaining candidate indices. To recover the
converse, order the four indices and subtract the square belonging
to the largest index. H3 concerns two distinct differences when the
first two Fibonacci numbers are both one. H4 concerns three distinct
differences when all four Fibonacci numbers differ.
-/

namespace OMA.R_oeis_a362434_R2

open Filter Topology Finset
open OMA.S_oeis_a362434

def H1 : Prop := ∀ n i j : ℕ, 1 < n →
  Nat.fib i + j^2 = 1 + (Nat.fib (6*n)/2)^2 →
  i%24 = 1 ∨ i%24 = 2 ∨ i%24 = 23 → i=1 ∨ i=2

def H2 : Prop := ∀ n i j : ℕ, 1 < n →
  Nat.fib i + j^2 = 1 + (Nat.fib (6*n)/2)^2 →
  6 ∣ i → i=6*n ∨ i=12*n-6

def H3 : Prop := ∀ i j z t u : ℕ, 3 ≤ i → i < j → 0 < t → t < u →
  Nat.fib j = Nat.fib i + t*(2*z+t) →
  Nat.fib j = 1 + u*(2*z+u) →
  ∃ n : ℕ, Nat.fib (6*(n+1)) = 2*(z+u)

def H4 : Prop := ∀ a b c d z t u v : ℕ, a < b → 3 ≤ b → b < c → c < d →
  0 < t → t < u → u < v →
  Nat.fib d = Nat.fib c + t*(2*z+t) →
  Nat.fib d = Nat.fib b + u*(2*z+u) →
  Nat.fib d = Nat.fib a + v*(2*z+v) → False


namespace OffsetFive


lemma recF (i : ℕ) : (Nat.fib (i+2) : ℤ)=(Nat.fib i : ℤ)+(Nat.fib (i+1) : ℤ) := by simp [Nat.fib_add_two]

/-- At powers of two the Lucas multiplier is in a short explicit cycle
modulo the constants needed in the Jacobi-symbol tests. -/
lemma traces (k : ℕ) :
    ∃ T : ℤ, 3 ≤ T ∧ (T%380=47 ∨ T%380=307 ∨ T%380=7) ∧
      ((k=0 ∧ T=47) ∨ (T%124080=2207 ∨ T%124080=31727 ∨ T%124080=65567)) ∧
      ∀ i, (Nat.fib (i+2*(2*2^(k+2))) : ℤ)+(Nat.fib i : ℤ)=T*(Nat.fib (i+2*2^(k+2)) : ℤ) := by
  induction k with
  | zero =>
    refine ⟨47, by decide, by decide, by decide, ?_⟩
    intro i
    change (Nat.fib (i+16) : ℤ)+(Nat.fib i : ℤ)=47*(Nat.fib (i+8) : ℤ)
    induction i using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more i a b => linarith only [a,b,recF i,recF (i+16),recF (i+8)]
  | succ k ih =>
    obtain ⟨T,ht,hm,hl,ih⟩ := ih
    refine ⟨T^2-2,by nlinarith,?_,Or.inr ?_,?_⟩
    · rw [Int.sub_emod,pow_two,Int.mul_emod]
      rcases hm with h|h|h <;> rw [h] <;> decide
    · rcases hl with ⟨_,rfl⟩|hl
      · decide
      rw [Int.sub_emod,pow_two,Int.mul_emod]
      rcases hl with h|h|h <;> rw [h] <;> decide
    · intro i
      have A := ih i
      have B := ih (i+4*2^(k+2))
      have C := ih (i+2*2^(k+2))
      rw [show k.succ+2=k+2+1 by omega, pow_succ]
      ring_nf at A B C ⊢
      linear_combination A+B+T*C

lemma step3 (m : ℕ) (T : ℤ) (base : ∀ i, (Nat.fib (i+2*m) : ℤ)+(Nat.fib i : ℤ)=T*(Nat.fib (i+m) : ℤ)) (i : ℕ) :
    (Nat.fib (i+6*m) : ℤ)+(Nat.fib i : ℤ)=(T^3-3*T)*(Nat.fib (i+3*m) : ℤ) := by
  have A := base i
  have B := base (i+4*m)
  have C := base (i+m)
  have D := base (i+3*m)
  have E := base (i+2*m)
  ring_nf at A B C D E ⊢
  linear_combination A+B+T*C+T*D+(T^2-1)*E

lemma step5 (m : ℕ) (T : ℤ) (base : ∀ i, (Nat.fib (i+2*m) : ℤ)+(Nat.fib i : ℤ)=T*(Nat.fib (i+m) : ℤ)) (i : ℕ) :
    (Nat.fib (i+2*(5*m)) : ℤ)+(Nat.fib i : ℤ)=(T^5-5*T^3+5*T)*(Nat.fib (i+5*m) : ℤ) := by
  have A := base i
  have B := base (i+m)
  have C := base (i+2*m)
  have D := base (i+3*m)
  have E := base (i+4*m)
  have G := base (i+5*m)
  have H := base (i+6*m)
  have I := base (i+7*m)
  have J := base (i+8*m)
  ring_nf at A B C D E G H I J ⊢
  linear_combination A+J+T*B+T*I+(T^2-1)*C+(T^2-1)*H+
    (T^3-2*T)*D+(T^3-2*T)*G+(T^4-3*T^2+1)*E

lemma shift {A h : ℕ} (hh : ∀ i, (h:ℤ) ∣ (Nat.fib (i+A) : ℤ)+(Nat.fib i : ℤ)) (t i : ℕ) :
    (h:ℤ) ∣ (Nat.fib (i+A*t) : ℤ)-(-1)^t*(Nat.fib i : ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have E := dvd_sub (hh (i+A*t)) ih
    rw [pow_succ]
    ring_nf at E ⊢
    exact E

lemma origin {A h : ℕ} (hh : ∀ i, (h:ℤ) ∣ (Nat.fib (i+A) : ℤ)+(Nat.fib i : ℤ)) (t : ℕ) :
    (h:ℤ) ∣ (Nat.fib (A*t) : ℤ) ∧ (h:ℤ) ∣ (Nat.fib (A*t+1) : ℤ) - (-1)^t := by
  have E := shift hh t 0
  have D := shift hh t 1
  rw [zero_add,show (Nat.fib 0 : ℤ)=0 by decide,mul_zero,sub_zero] at E
  rw [Nat.add_comm 1,show (Nat.fib 1 : ℤ)=1 by decide,mul_one] at D
  exact ⟨E,D⟩

lemma after_odd {m : ℕ} {T : ℤ} (base : ∀ i, (Nat.fib (i+2*m) : ℤ)+(Nat.fib i : ℤ)=T*(Nat.fib (i+m) : ℤ))
    (ht : 3 ≤ T) (n s : ℕ) (hn : n=2*m*(2*s+1)) :
    ∀ i, (T.toNat:ℤ) ∣ (Nat.fib (i+n) : ℤ)+(Nat.fib i : ℤ) := by
  have h (i : ℕ) : (T.toNat:ℤ) ∣ (Nat.fib (i+2*m) : ℤ)+(Nat.fib i : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega),base]
    exact dvd_mul_right _ _
  intro i
  have E := shift h (2*s+1) i
  rwa [← hn,pow_succ,pow_mul,show (-1:ℤ)^2=1 by decide,one_pow,one_mul,
    neg_one_mul,sub_neg_eq_add] at E


lemma three (T : ℤ) (ht : 3 ≤ T) (hm : T%380=307) :
    T.toNat%4=3 ∧ T.toNat%5=2 ∧ jacobiSym 95 T.toNat = -1 := by
  have E : T.toNat%380=307 := by omega
  refine ⟨by omega,by omega,?_⟩
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega))]
  change jacobiSym 95 (T.toNat%380) = -1
  rw [E]
  norm_num

lemma qmod (T : ℤ) : (T^5-5*T^3+5*T)%380 =
    ((T%380)^5-5*(T%380)^3+5*(T%380))%380 := by
  have ht : T ≡ T%380 [ZMOD 380] := by simp [Int.ModEq]
  exact ((ht.pow 5).sub ((ht.pow 3).mul_left 5)).add (ht.mul_left 5)

lemma mod95 (k : ℕ) :
    ∃ h : ℕ, (∀ i, (h:ℤ) ∣ (Nat.fib (i+12*2^(k+2)*25) : ℤ)+(Nat.fib i : ℤ)) ∧ h%4=3 ∧ h%5=2 ∧
        jacobiSym 95 h = -1 := by
  obtain ⟨T,ht,hm,_,base⟩ := traces k
  let A := T^5-5*T^3+5*T
  let B := A^5-5*A^3+5*A
  have H (x : ℤ) (hx : 3 ≤ x) : 3 ≤ x^5-5*x^3+5*x := by
    have q : 0 ≤ x^2-5 := by nlinarith
    nlinarith only [hx,mul_nonneg (show 0 ≤ x^3 by positivity) q]
  have ha : 3 ≤ A := H T ht
  have hb : 3 ≤ B := H A ha
  have baseA := step5 _ _ base
  have baseB := step5 _ _ baseA
  rcases hm with he|he|he
  · have ea : A%380=7 := by unfold A;rw [qmod,he];decide
    have eb : B%380=307 := by unfold B;rw [qmod,ea];decide
    exact ⟨_,after_odd baseB hb _ 1 (by ring),three B hb eb⟩
  · exact ⟨_,after_odd base ht _ 37 (by ring),three T ht he⟩
  · have ea : A%380=307 := by unfold A;rw [qmod,he];decide
    exact ⟨_,after_odd baseA ha _ 7 (by ring),three A ha ea⟩

lemma mod7 (k : ℕ) :
    ∃ h : ℕ, (∀ i, (h:ℤ) ∣ (Nat.fib (i+12*2^(k+2)) : ℤ)+(Nat.fib i : ℤ)) ∧ h%4=3 ∧ h%5=3 ∧
        jacobiSym (-55) h = -1 ∧ jacobiSym (-2) h = -1 ∧ jacobiSym 30 h = -1 ∧
        (0<k → jacobiSym (-705) h = -1) := by
  obtain ⟨T,ht,_,hl,base⟩ := traces k
  let h := ((T^2-3)/2).toNat
  have hh : (h:ℤ) = (T^2-3)/2 := Int.toNat_of_nonneg (by
    have : 0 ≤ T^2-3 := by nlinarith
    omega)
  have he : T^2%124080 = 31729 ∨ T^2%124080 = 65569 ∨ (k=0 ∧ T^2=2209) := by
    rcases hl with ⟨hk,rfl⟩|hl
    · exact Or.inr (Or.inr ⟨hk,by decide⟩)
    rw [pow_two,Int.mul_emod]
    rcases hl with e|e|e <;> rw [e] <;> norm_num
  have h2 : (h:ℤ)*2 = T^2-3 := by omega
  have ho : Odd h := Nat.odd_iff.mpr (by omega)
  refine ⟨h,?_,by omega,by omega,?_,?_,?_,?_⟩
  · intro i
    rw [show 12*2^(k+2)=6*(2*2^(k+2)) by ring,step3 _ _ base]
    apply dvd_mul_of_dvd_left
    exact ⟨2*T,by linear_combination -T*h2⟩
  · rw [jacobiSym.mod_right _ ho]
    change jacobiSym (-55) (h%220) = -1
    rcases show h%220=3 ∨ h%220=23 by omega with hm|hm <;> rw [hm] <;> norm_num
  · rw [jacobiSym.mod_right _ ho]
    change jacobiSym (-2) (h%8) = -1
    rw [show h%8=7 by omega]
    norm_num
  · rw [jacobiSym.mod_right _ ho]
    change jacobiSym 30 (h%120) = -1
    rw [show h%120=23 by omega]
    norm_num
  · intro hk
    rw [jacobiSym.mod_right _ ho]
    change jacobiSym (-705) (h%2820) = -1
    rw [show h%2820=1763 by omega]
    norm_num
end OffsetFive
namespace OffsetFive

lemma cassini (n : ℕ) :
    (Nat.fib (n+1) : ℤ)^2 - (Nat.fib (n+1) : ℤ)*(Nat.fib n : ℤ) - (Nat.fib n : ℤ)^2 = (-1:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+1=n+2 by omega,recF,pow_succ]
    linear_combination -ih

lemma lucas (n : ℕ) :
    2*(Nat.fib (12*n+1) : ℤ)-(Nat.fib (12*n) : ℤ) = 5*(Nat.fib (6*n) : ℤ)^2+2 := by
  have e := cassini (6*n)
  rw [pow_mul,show (-1:ℤ)^6=1 by decide,one_pow] at e
  rw [show 12*n=2*(6*n) by ring]
  rw [Nat.fib_two_mul_add_one,Nat.fib_two_mul,
    Nat.cast_mul, Nat.cast_sub (show Nat.fib (6*n) ≤ 2*Nat.fib (6*n+1) by
      have h := Nat.fib_le_fib_succ (n:=6*n)
      omega)]
  push_cast
  linear_combination 2*e

lemma square_eq {n j i : ℕ} (he : Nat.fib i+j^2=1+(Nat.fib (6*n)/2)^2) :
    20*(j:ℤ)^2-18 = 2*(Nat.fib (12*n+1) : ℤ)-(Nat.fib (12*n) : ℤ)-20*(Nat.fib i : ℤ) := by
  have hd : 2 ∣ Nat.fib (6*n) := by
    rw [← (show Nat.fib 3=2 by decide)]
    exact Nat.fib_dvd 3 (6*n) (by omega)
  have he' : (Nat.fib i : ℤ)+(j:ℤ)^2=1+((Nat.fib (6*n)/2:ℕ):ℤ)^2 := by exact_mod_cast he
  have h2 : (Nat.fib (6*n) : ℤ)=2*((Nat.fib (6*n)/2:ℕ):ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [lucas,h2]
  linear_combination 20*he'

lemma neg7 (i : ℕ) : (Nat.fib i : ℤ)=13*(Nat.fib (i+7+1) : ℤ)-21*(Nat.fib (i+7) : ℤ) := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i a b =>
    rw [recF]
    linarith only [a,b,recF (i+7),recF (i+8)]

lemma neg12 (i : ℕ) : 2*(Nat.fib (i+1) : ℤ)-(Nat.fib i : ℤ)=322*(Nat.fib (i+12+1) : ℤ)-521*(Nat.fib (i+12) : ℤ) := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i a b =>
    linarith only [a,b,recF i,recF (i+1),recF (i+12),recF (i+13)]

lemma Lshift {k h t n : ℕ} (hh : ∀ i, (h:ℤ) ∣ (Nat.fib (i+12*2^k) : ℤ)+(Nat.fib i : ℤ))
    (ht : n=1+2^k*t ∨ n+1=2^k*t) :
    (h:ℤ) ∣ (2*(Nat.fib (12*n+1) : ℤ)-(Nat.fib (12*n) : ℤ)) - (-1)^t*322 := by
  rcases ht with ht|ht
  · have A := shift hh t 13
    have B := shift hh t 12
    rw [show 13+12*2^k*t=12*n+1 by rw [ht]; ring,show (Nat.fib 13 : ℤ)=233 by decide] at A
    rw [show 12+12*2^k*t=12*n by rw [ht];ring,show (Nat.fib 12 : ℤ)=144 by decide] at B
    rw [show 2*(Nat.fib (12*n+1) : ℤ)-(Nat.fib (12*n) : ℤ)-(-1)^t*322 =
      2*((Nat.fib (12*n+1) : ℤ)-(-1)^t*233)-((Nat.fib (12*n) : ℤ)-(-1)^t*144) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right A _) B
  · obtain ⟨A,B⟩ := origin hh t
    rw [neg12, show 12*n+12=12*2^k*t by rw [mul_assoc, ← ht];ring]
    rw [show 322*(Nat.fib (12*2^k*t+1) : ℤ)-521*(Nat.fib (12*2^k*t) : ℤ)-(-1)^t*322 =
      322*((Nat.fib (12*2^k*t+1) : ℤ)-(-1)^t)-521*(Nat.fib (12*2^k*t) : ℤ) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right B _) (dvd_mul_of_dvd_right A _)

lemma Fshift {k h t i : ℕ} (hh : ∀ i, (h:ℤ) ∣ (Nat.fib (i+12*2^k) : ℤ)+(Nat.fib i : ℤ))
    (ht : i=7+12*2^k*t ∨ i+7=12*2^k*t) : (h:ℤ) ∣ (Nat.fib i : ℤ)-(-1)^t*13 := by
  rcases ht with ht|ht
  · rw [ht,← show (Nat.fib 7 : ℤ)=13 by decide]
    exact shift hh t 7
  · obtain ⟨A,B⟩ := origin hh t
    rw [neg7 i,ht]
    rw [show 13*(Nat.fib (12*2^k*t+1) : ℤ)-21*(Nat.fib (12*2^k*t) : ℤ)-(-1)^t*13 =
      13*((Nat.fib (12*2^k*t+1) : ℤ)-(-1)^t)-21*(Nat.fib (12*2^k*t) : ℤ) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right B _) (dvd_mul_of_dvd_right A _)

end OffsetFive
namespace OffsetFive

lemma peel (a b : ℕ) (hav : a≠0 ∨ b≠0) :
    ∃ k t u : ℕ, a=2^k*t ∧ b=2^k*u ∧ (t%2=1 ∨ u%2=1) := by
  by_cases h : a%2=1 ∨ b%2=1
  · exact ⟨0,a,b,by simp,by simp,h⟩
  obtain ⟨k,t,u,ht,hu,ho⟩ := peel (a/2) (b/2) (by omega)
  refine ⟨k+1,t,u,?_,?_,ho⟩
  · rw [pow_succ',mul_assoc, ← ht]; omega
  · rw [pow_succ',mul_assoc, ← hu]; omega
termination_by a+b
decreasing_by omega

lemma reject {h : ℕ} (hm : h%4=3) (hm' : h%5=3 ∨ h%5=2)
    {z : ℤ} (hj : jacobiSym z h = -1) (r : ℤ)
    (hd : (h:ℤ) ∣ 20*(r^2-z)) : False := by
  obtain ⟨l,m,he⟩ : ∃ l m : ℤ, 20*m = l*(h:ℤ)-1 := by
    rcases hm' with h5|h5
    · exact ⟨7,(7*(h:ℤ)-1)/20,by omega⟩
    · exact ⟨3,(3*(h:ℤ)-1)/20,by omega⟩
  have hh : (h:ℤ) ∣ r^2-z := by
    rw [show r^2-z = (h:ℤ)*(l*(r^2-z))-m*(20*(r^2-z)) by linear_combination (r^2-z)*he]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
  have heq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ h).mpr hh
  push_cast at heq
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj ⟨(r:ZMod h),by rw [← sq];exact (sub_eq_zero.mp heq).symm⟩

lemma cases_sign (u v : ℕ) (ho : u%2=1 ∨ v%2=1) :
    ((-1:ℤ)^u= -1 ∧ (-1:ℤ)^v= -1) ∨
    ((-1:ℤ)^u= -1 ∧ (-1:ℤ)^v= 1) ∨
    ((-1:ℤ)^u= 1 ∧ (-1:ℤ)^v= -1) := by
  rcases (show (u%2=1 ∧ v%2=1) ∨ (u%2=1 ∧ v%2=0) ∨
      (u%2=0 ∧ v%2=1) by omega) with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨(Nat.odd_iff.mpr a).neg_one_pow,(Nat.odd_iff.mpr b).neg_one_pow⟩
  · exact Or.inr (Or.inl ⟨(Nat.odd_iff.mpr a).neg_one_pow,(Nat.even_iff.mpr b).neg_one_pow⟩)
  · exact Or.inr (Or.inr ⟨(Nat.even_iff.mpr a).neg_one_pow,(Nat.odd_iff.mpr b).neg_one_pow⟩)

lemma exclude7 {n i j : ℕ} (hn : 1 < n) (ha : n%8=1 ∨ n%8=7)
    (hb : i%96=7 ∨ i%96=89)
    (he : Nat.fib i+j^2=1+(Nat.fib (6*n)/2)^2) : False := by
  let a := (n+1)/8
  let b := (i+7)/96
  have ha' : n=1+8*a ∨ n+1=8*a := by unfold a;omega
  have hb' : i=7+96*b ∨ i+7=96*b := by unfold b;omega
  obtain ⟨k,t,u,ht,hu,ho⟩ := peel a b (by omega)
  rw [ht,show 8*(2^k*t) = 2^(k+3)*t by ring] at ha'
  rw [hu,show 96*(2^k*u) = 12*2^(k+3)*u by ring] at hb'
  obtain ⟨h,hh,hm,h5,hj1,_,hj3,hj2'⟩ := mod7 (k+1)
  have hj2 := hj2' (by omega)
  have D := dvd_sub (Lshift hh ha') (dvd_mul_of_dvd_right (Fshift hh hb') 20)
  obtain ⟨w,hw⟩ := D
  have E := square_eq he
  rcases cases_sign t u ho with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] at hw
  · apply reject hm (Or.inl h5) hj1 (5*(j:ℤ))
    exact ⟨25*w,by linear_combination 25*hw+25*E⟩
  · apply reject hm (Or.inl h5) hj2 (5*(j:ℤ))
    exact ⟨25*w,by linear_combination 25*hw+25*E⟩
  · apply reject hm (Or.inl h5) hj3 j
    exact ⟨w,by linear_combination hw+E⟩

end OffsetFive
namespace OffsetFive

lemma neg4 (i : ℕ) : (Nat.fib i : ℤ)=5*(Nat.fib (i+4) : ℤ)-3*(Nat.fib (i+4+1) : ℤ) := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i a b =>
    rw [recF]
    linarith only [a,b,recF (i+4),recF (i+5)]

lemma exclude20 {n i j : ℕ} (hn : 1 < n) (ha : n%100=0)
    (hb : i%1200=1196)
    (he : Nat.fib i+j^2=1+(Nat.fib (6*n)/2)^2) : False := by
  let a := n/100
  let b := (i+4)/1200
  have ha' : n=100*a := by unfold a;omega
  have hb' : i+4=1200*b := by unfold b;omega
  obtain ⟨k,t,u,ht,hu,ho⟩ := peel a b (by omega)
  rw [ht] at ha'
  rw [hu] at hb'
  let A := 12*2^(k+2)*25
  have hA : 12*n=A*t := by unfold A;rw [ha'];ring
  have hB : i+4=A*u := by unfold A;rw [hb'];ring
  have control (h : ℕ) (H : ∀ i, (h:ℤ) ∣ (Nat.fib (i+A) : ℤ)+(Nat.fib i : ℤ)) :
      (h:ℤ) ∣ 20*(j:ℤ)^2-18-2*(-1)^t-60*(-1)^u := by
    obtain ⟨_,⟨w,hw⟩⟩ := origin H u
    obtain ⟨⟨x,hx⟩,_⟩ := origin H u
    obtain ⟨⟨y,hy⟩,⟨z,hz⟩⟩ := origin H t
    have E := square_eq he
    rw [neg4 i,hB,hA] at E
    exact ⟨60*w-100*x-y+2*z,by linear_combination E+60*hw-100*hx-hy+2*hz⟩
  obtain ⟨h,hh,hm,h5,hj1,hj2,_,_⟩ := mod7 k
  have H (i : ℕ) : (h:ℤ) ∣ (Nat.fib (i+A) : ℤ)+(Nat.fib i : ℤ) := by
    have e := shift hh 25 i
    rwa [show (-1:ℤ)^25= -1 by decide,neg_one_mul,sub_neg_eq_add] at e
  rcases cases_sign t u ho with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · obtain ⟨w,hw⟩ := control h H
    rw [e,f] at hw
    apply reject hm (Or.inl h5) hj1 (5*(j:ℤ))
    exact ⟨25*w,by linear_combination 25*hw⟩
  · obtain ⟨H',H'',H4,H5,J⟩ := mod95 k
    obtain ⟨w,hw⟩ := control H' H''
    rw [e,f] at hw
    apply reject H4 (Or.inr H5) J (5*(j:ℤ))
    exact ⟨25*w,by linear_combination 25*hw⟩
  · obtain ⟨w,hw⟩ := control h H
    rw [e,f] at hw
    apply reject hm (Or.inl h5) hj2 j
    exact ⟨w,by linear_combination hw⟩

end OffsetFive
namespace OffsetFive

/- The next three lemmas are the mod-144 sieve by @Rexarrior
   from the A362434 desk note of 2026-12-12. -/
private theorem fib_period (m p : ℕ) (hp : 0 < p) (h0 : Nat.fib p % m = 0 % m)
    (h1 : Nat.fib (p+1) % m = 1 % m) (k : ℕ) :
    Nat.fib k % m = Nat.fib (k % p) % m := by
  have shift : ∀ t, Nat.fib (t+p) % m = Nat.fib t % m := by
    refine Nat.twoStepInduction (by simpa using h0) (by simpa [Nat.add_comm] using h1) ?_
    intro t ha hb
    rw [show t+2+p = (t+p)+2 by omega, Nat.fib_add_two, Nat.fib_add_two (n:=t),
      Nat.add_mod, ha, show t+p+1=t+1+p by omega, hb, ← Nat.add_mod]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < p
    · rw [Nat.mod_eq_of_lt h]
    · have he : k - p + p = k := by omega
      calc
        Nat.fib k % m = Nat.fib (k-p) % m := by simpa only [he] using shift (k-p)
        _ = Nat.fib ((k-p)%p) % m := ih _ (by omega)
        _ = _ := by rw [← Nat.mod_eq_sub_mod (by omega : p ≤ k)]

private theorem candidate_mod (n : ℕ) :
    (1+(Nat.fib (6*n)/2)^2)%144 = if n%2=0 then 1 else 17 := by
  have per := fib_period 288 48 (by decide) (by norm_num) (by norm_num) (6*n)
  have divmod : Nat.fib (6*n)/2%144 = (Nat.fib (6*n)%288)/2 := by omega
  rw [Nat.add_mod, Nat.pow_mod, divmod, per]
  have e : (6*n)%48 = 6*(n%8) := by omega
  rw [e]
  have hn : n%2=(n%8)%2 := by omega
  rw [hn]
  have hb : n%8 < 8 := Nat.mod_lt _ (by decide)
  generalize n%8 = r at *
  have hr : r < 8 := by omega
  interval_cases r <;> norm_num


/-- Every representation of a candidate belongs to one of seven Fibonacci-index classes. -/
theorem index_sieve (n i j : ℕ) (h : Nat.fib i + j^2 = 1 + (Nat.fib (6*n)/2)^2) :
    i % 24 ∈ (if n % 2 = 0 then [0,1,2,12,18,20,23] else [1,2,6,7,17,18,23]) := by
  have hm := congrArg (· % 144) h
  change (Nat.fib i+j^2)%144 = (1+(Nat.fib (6*n)/2)^2)%144 at hm
  rw [candidate_mod, Nat.add_mod, Nat.pow_mod, fib_period 144 24 (by decide) (by norm_num) (by norm_num) i] at hm
  let r : Fin 24 := ⟨i%24, Nat.mod_lt _ (by decide)⟩
  let s : Fin 144 := ⟨j%144, Nat.mod_lt _ (by decide)⟩
  have table : ∀ (e : Bool) (a : Fin 24) (b : Fin 144),
      ((Nat.fib a.val % 144 + b.val^2 % 144) % 144 = if e then 1 else 17) →
      a.val ∈ (if e then [0,1,2,12,18,20,23] else [1,2,6,7,17,18,23]) := by
    decide +kernel
  simpa only [decide_eq_true_eq] using table (decide (n%2=0)) r s (by simpa using hm)


private theorem local_residue {n i j P : ℕ} (he : Nat.fib i+j^2=1+(Nat.fib (6*n)/2)^2)
    (hP : 0 < P) (p : ℕ) (hp : 0 < p) (h0 : Nat.fib (12*P) % p = 0 % p)
    (h1 : Nat.fib (12*P+1) % p = 1 % p) :
    ∃ z : Fin p, ((z.val:ℤ)^2) % p =
      (10*(Nat.fib (12*(n%P)+1) : ℤ)-5*(Nat.fib (12*(n%P)) : ℤ)+90-100*(Nat.fib (i%(12*P)) : ℤ)) % p := by
  have E := square_eq he
  have T (a b : ℕ) (h : a%(12*P)=b%(12*P)) : (Nat.fib a : ℤ) ≡ (Nat.fib b : ℤ) [ZMOD (p:ℤ)] := by
    have H := fib_period p (12*P) (by omega) h0 h1
    have Q : Nat.fib a%p=Nat.fib b%p := by rw [H a,H b,h]
    unfold Int.ModEq
    exact_mod_cast Q
  have eq : n%P + P*(n/P)=n := Nat.mod_add_div n P
  have A := T (12*n+1) (12*(n%P)+1) (by
    rw [show 12*n+1=12*(n%P)+1+(12*P)*(n/P) by symm; linear_combination 12*eq]
    simp)
  have B := T (12*n) (12*(n%P)) (by
    rw [show 12*n=12*(n%P)+(12*P)*(n/P) by symm; linear_combination 12*eq]
    simp)
  have C := T i (i%(12*P)) (by simp)
  refine ⟨⟨(10*j)%p,Nat.mod_lt _ hp⟩,?_⟩
  have D : (((10*j)%p:ℕ):ℤ) ≡ 10*(j:ℤ) [ZMOD (p:ℤ)] := by
    unfold Int.ModEq
    push_cast
    simp
  have Q := (((A.mul_left 10).sub (B.mul_left 5)).add_right 90).sub (C.mul_left 100)
  rw [show 10*(Nat.fib (12*n+1) : ℤ)-5*(Nat.fib (12*n) : ℤ)+90-100*(Nat.fib i : ℤ)=(10*(j:ℤ))^2 by
    linear_combination -5*E] at Q
  exact (D.pow 2).trans Q

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 600000 in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma table40 {n i j : ℕ} (hi : i%24=7 ∨ i%24=17)
    (he : Nat.fib i+j^2=1+(Nat.fib (6*n)/2)^2) :
    (n%8=1 ∨ n%8=7) ∧ (i%96=7 ∨ i%96=89) := by
  have tab : ∀ a : Fin 40, ∀ b : Fin 480, (b.val%24=7 ∨ b.val%24=17) →
      let z := 10*(Nat.fib (12*(a.val)+1) : ℤ)-5*(Nat.fib (12*(a.val)) : ℤ)+90-100*(Nat.fib (b.val) : ℤ)
      (∀ p ∈ ([9,11,23,31,41,47,61,241,1601,2161] : List ℕ), ∃ r : Fin p, ((r.val:ℤ)^2) % p = z % p) →
      ((a.val)%8=1 ∨ (a.val)%8=7) ∧ ((b.val)%96=7 ∨ (b.val)%96=89) := by decide +kernel
  let a : Fin 40 := ⟨n%40/1,by omega⟩
  let b : Fin 480 := ⟨i%480/1,by omega⟩
  have ha : a.val=n%40 := by dsimp only [a]; omega
  have hb : b.val=i%480 := by dsimp only [b]; omega
  have h := tab a b (by omega)
  dsimp only at h
  rw [ha,hb] at h
  have T := local_residue (P:=40) he (by decide)
  have U := h (by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact T _ (by decide) (by decide +kernel) (by decide +kernel))
  omega

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 600000 in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma table60 {n i j : ℕ} (hn : n%2=0) (hi : i%24=20)
    (he : Nat.fib i+j^2=1+(Nat.fib (6*n)/2)^2) :
    n%60=0 ∧ i%720=716 := by
  have tab : ∀ a : Fin 30, ∀ b : Fin 30, 
      let z := 10*(Nat.fib (12*(2*a.val)+1) : ℤ)-5*(Nat.fib (12*(2*a.val)) : ℤ)+90-100*(Nat.fib (24*b.val+20) : ℤ)
      (∀ p ∈ ([7,11,17,19,23,31,41,61,107,181,241,541,2521,8641] : List ℕ), ∃ r : Fin p, ((r.val:ℤ)^2) % p = z % p) →
      (2*a.val)%60=0 ∧ (24*b.val+20)%720=716 := by decide +kernel
  let a : Fin 30 := ⟨n%60/2,by omega⟩
  let b : Fin 30 := ⟨i%720/24,by omega⟩
  have ha : 2*a.val=n%60 := by dsimp only [a]; omega
  have hb : 24*b.val+20=i%720 := by dsimp only [b]; omega
  have h := tab a b
  dsimp only at h
  rw [ha,hb] at h
  have T := local_residue (P:=60) he (by decide)
  have U := h (by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact T _ (by decide) (by decide +kernel) (by decide +kernel))
  omega

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 600000 in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma table100 {n i j : ℕ} (hn : n%20=0) (hi : i%240=236)
    (he : Nat.fib i+j^2=1+(Nat.fib (6*n)/2)^2) :
    n%100=0 ∧ i%1200=1196 := by
  have tab : ∀ a : Fin 5, ∀ b : Fin 5, 
      let z := 10*(Nat.fib (12*(20*a.val)+1) : ℤ)-5*(Nat.fib (12*(20*a.val)) : ℤ)+90-100*(Nat.fib (240*b.val+236) : ℤ)
      (∀ p ∈ ([101,151,241,401] : List ℕ), ∃ r : Fin p, ((r.val:ℤ)^2) % p = z % p) →
      (20*a.val)%100=0 ∧ (240*b.val+236)%1200=1196 := by decide +kernel
  let a : Fin 5 := ⟨n%100/20,by omega⟩
  let b : Fin 5 := ⟨i%1200/240,by omega⟩
  have ha : 20*a.val=n%100 := by dsimp only [a]; omega
  have hb : 240*b.val+236=i%1200 := by dsimp only [b]; omega
  have h := tab a b
  dsimp only at h
  rw [ha,hb] at h
  have T := local_residue (P:=100) he (by decide)
  have U := h (by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals exact T _ (by decide) (by decide +kernel) (by decide +kernel))
  omega

end OffsetFive
private theorem indices (x : ℕ) :
    ((Finset.range (x+2)).filter (fun i => ∃ j : Fin (x+1), Nat.fib i+j.val^2=x)).card =
    ways x := by
  let s := ((Finset.range (x + 2) ×ˢ Finset.range (x + 1)).filter fun p =>
    Nat.fib p.1 + p.2 ^ 2 = x)
  have he : (Finset.range (x+2)).filter (fun i => ∃ j : Fin (x+1), Nat.fib i+j.val^2=x) =
      s.image Prod.fst := by
    ext i
    simp only [s,mem_filter,mem_image,mem_product,mem_range]
    constructor
    · rintro ⟨hi,j,e⟩
      exact ⟨(i,j.val),⟨⟨hi,j.isLt⟩,e⟩,rfl⟩
    · rintro ⟨⟨j,k⟩,⟨⟨hj,hk⟩,e⟩,rfl⟩
      exact ⟨hj,⟨k,hk⟩,e⟩
  rw [he]
  apply Finset.card_image_of_injOn
  rintro ⟨i,j⟩ h1 ⟨k,l⟩ h2 hk
  change i=k at hk
  subst k
  have E : Nat.fib i+j^2=x := (Finset.mem_filter.mp h1).2
  have D : Nat.fib i+l^2=x := (Finset.mem_filter.mp h2).2
  have : j=l := by nlinarith
  rw [this]

private theorem diff_pair {a b x y z : ℕ} (hab : a < b) (_hb : 2 ≤ b)
    (hy : Nat.fib a+y^2=x) (hz : Nat.fib b+z^2=x)
    (hg : 2 < b ∨ 2 ≤ a) : z < y ∧ Nat.fib b=Nat.fib a+(y-z)*(2*z+(y-z)) := by
  have hn : Nat.fib a < Nat.fib b := by
    by_cases h : 2 ≤ a
    · exact (Nat.fib_lt_fib h).mpr hab
    have hg' : 2 < b := hg.resolve_right h
    exact lt_of_le_of_lt (Nat.fib_mono (by omega : a≤2)) ((Nat.fib_lt_fib (by decide : 2≤2)).mpr hg')
  have hl : z < y := by nlinarith
  exact ⟨hl,by rw [show (y-z)*(2*z+(y-z))=y^2-z^2 by
                    apply Nat.eq_sub_of_add_eq
                    have e : y-z+z=y := by omega
                    nlinarith [congrArg (fun w : ℕ => w^2) e]]
               omega⟩

private theorem covers (h3 : H3) (h4 : H4) (x : ℕ) (h : Has4Ways x) :
    ∃ n : ℕ, 1+(Nat.fib (6*(n+1))/2)^2=x := by
  let s := ((Finset.range (x+2)).filter (fun i => ∃ j : Fin (x+1), Nat.fib i+j.val^2=x))
  have hs : s.card = 4 := (indices x).trans h
  let I := s.orderEmbOfFin hs
  have get (k : Fin 4) : ∃ j : ℕ, Nat.fib (I k)+j^2=x := by
    have hm : I k ∈ s := Finset.orderEmbOfFin_mem s hs k
    obtain ⟨j,e⟩ := (Finset.mem_filter.mp hm).2
    exact ⟨j.val,e⟩
  have h01 : I 0 < I 1 := I.strictMono (by decide)
  have h12 : I 1 < I 2 := I.strictMono (by decide)
  have h23 : I 2 < I 3 := I.strictMono (by decide)
  obtain ⟨w,hw⟩ := get 0
  obtain ⟨y,hy⟩ := get 1
  obtain ⟨r,hr⟩ := get 2
  obtain ⟨z,hz⟩ := get 3
  have hg : 3 ≤ I 3 := by omega
  have h23' := diff_pair h23 (by omega) hr hz (by omega)
  have h13' := diff_pair (h12.trans h23) (by omega) hy hz (by omega)
  by_cases hb : 3 ≤ I 1
  · have h03' := diff_pair (h01.trans (h12.trans h23)) (by omega) hw hz (by omega)
    have h01' := diff_pair h01 (by omega) hw hy (by omega)
    have h12' := diff_pair h12 (by omega) hy hr (by omega)
    exact (h4 _ _ _ _ z (r-z) (y-z) (w-z) h01 hb h12 h23
      (by omega) (by omega) (by omega) h23'.2 h13'.2 h03'.2).elim
  have h1 : Nat.fib (I 1) = 1 := by
    rcases (show I 1=1 ∨ I 1=2 by omega) with he|he <;> rw [he] <;> decide
  have hb' : I 1=2 := by
    by_contra hb'
    rw [show I 0=0 by omega, Nat.fib_zero] at hw
    rw [h1] at hy
    have := h13'.1
    have wy : y < w := by nlinarith
    nlinarith [Nat.pow_le_pow_left (show y+1 ≤ w by omega) 2]
  have h12' := diff_pair h12 (by omega) hy hr (by omega)
  rw [h1] at h13'
  obtain ⟨n,hn⟩ := h3 _ _ z (r-z) (y-z) (by omega) h23 (by omega) (by omega)
    h23'.2 h13'.2
  rw [h1] at hy
  exact ⟨n,by rw [hn,show z+(y-z)=y by omega, Nat.mul_div_cancel_left _ (by decide)];exact hy⟩

namespace OffsetFive

lemma allowed {n i j : ℕ} (hn : 1 < n) (he : Nat.fib i+j^2=1+(Nat.fib (6*n)/2)^2) :
    (i%24=1 ∨ i%24=2 ∨ i%24=23) ∨ 6 ∣ i := by
  have E := index_sieve n i j he
  by_cases h : i%24=7 ∨ i%24=17
  · obtain ⟨ha,hb⟩ := table40 h he
    exact (exclude7 hn ha hb he).elim
  by_cases h20 : i%24=20
  · have ne : n%2=0 := by
      by_contra N
      simp [N,h20] at E
    obtain ⟨ha,hb⟩ := table60 ne h20 he
    obtain ⟨hc,hd⟩ := table100 (by omega : n%20=0) (by omega : i%240=236) he
    exact (exclude20 hn hc hd he).elim
  split at E <;> simp at E <;> omega

end OffsetFive

private theorem upper (h1 : H1) (h2 : H2) (n : ℕ) :
    ways (1+(Nat.fib (6*(n+1))/2)^2) ≤ 4 := by
  by_cases hn : n=0
  · subst n
    unfold ways
    decide +kernel
  rw [←indices]
  let S : Finset ℕ := {1,2,6*(n+1),12*(n+1)-6}
  have hc : S.card ≤ 4 := by
    unfold S
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    simp
  refine le_trans (Finset.card_le_card ?_) hc
  intro i hi
  obtain ⟨j,e⟩ := (Finset.mem_filter.mp hi).2
  have hn' : 1 < n+1 := by omega
  simp only [S,Finset.mem_insert,Finset.mem_singleton]
  rcases OffsetFive.allowed hn' e with ha|hb
  · rcases h1 _ _ _ hn' e ha with h|h <;> simp [h]
  · rcases h2 _ _ _ hn' e hb with h|h <;> simp [h]

/- Adapted from A362434.R1 by @RoaringRagnar. -/
section

private theorem half_fib {n : ℕ} (h : 3 ∣ n) :
    Nat.fib n / 2 * 2 = Nat.fib n := by
  apply Nat.div_mul_cancel
  rw [← (by decide : Nat.fib 3 = 2)]
  exact Nat.fib_dvd 3 n h

private theorem candidate_eq (n : ℕ) :
    (1 + (Nat.fib (6*(n+1))/2)^2 : ℕ) = 1 + (Nat.fib (6*(n+1)))^2/4 := by
  have hf := half_fib (n:=6*(n+1)) (by omega)
  congr 1
  have he : (Nat.fib (6*(n+1)))^2 = (Nat.fib (6*(n+1))/2)^2 * 4 := by
    conv_lhs => rw [← hf]
    ring
  rw [he]
  simp


private theorem recurrence (n : ℕ) : (Nat.fib (n+2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n+1) : ℝ) := by
  simp [Nat.fib_add_two]

private theorem fib_three_later (n : ℕ) : (Nat.fib (n+3) : ℝ) = (Nat.fib n : ℝ) + 2*(Nat.fib (n+1) : ℝ) := by
  have h := recurrence (n+1)
  rw [show n+1+2=n+3 by omega, show n+1+1=n+2 by omega, recurrence n] at h
  linarith

private theorem fib_six_later (n : ℕ) : (Nat.fib (n+6) : ℝ) = 5*(Nat.fib n : ℝ) + 8*(Nat.fib (n+1) : ℝ) := by
  have h3 := fib_three_later n
  have h4 := recurrence (n+2)
  have h5 := recurrence (n+3)
  have h6 := recurrence (n+4)
  have h2 := recurrence n
  linarith

private theorem alternating_square (n : ℕ) :
    ((Nat.fib n : ℝ))^2 + (Nat.fib n : ℝ) * (Nat.fib (n+1) : ℝ) - ((Nat.fib (n+1) : ℝ))^2 = -((-1 : ℝ)^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    change ((Nat.fib (n+1) : ℝ))^2 + (Nat.fib (n+1) : ℝ)*(Nat.fib (n+2) : ℝ) - ((Nat.fib (n+2) : ℝ))^2 = -((-1 : ℝ)^(n+1))
    rw [recurrence n, pow_succ (-1 : ℝ) n]
    nlinarith only [ih]

private theorem alternating_det (n : ℕ) :
    (Nat.fib (n+7) : ℝ) * (Nat.fib n : ℝ) - (Nat.fib (n+1) : ℝ) * (Nat.fib (n+6) : ℝ) = -8*((-1 : ℝ)^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h := recurrence (n+6)
    rw [show n+6+2=n+1+7 by omega, show n+6+1=n+1+6 by omega] at h
    rw [h, recurrence n, pow_succ]
    nlinarith only [ih]

private theorem ratio_step (n : ℕ) :
    1 / ((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ) : ℝ) =
      ((Nat.fib (6*(n+1)+4) : ℝ) / (Nat.fib (6*(n+1)+3) : ℝ) -
       (Nat.fib (6*n+4) : ℝ) / (Nat.fib (6*n+3) : ℝ)) / 2 := by
  let k := 6*n+3
  have hk : ((-1 : ℝ)^k) = -1 := by
    rw [show k = 2*(3*n+1)+1 by dsimp [k]; omega, pow_succ, pow_mul]
    norm_num
  have hs := alternating_square k
  have hd := alternating_det k
  rw [hk] at hs hd
  have hc : (Nat.fib k : ℝ) * (Nat.fib (k+6) : ℝ) = ((Nat.fib (k+3) : ℝ))^2 + 4 := by
    rw [fib_three_later k, fib_six_later k]
    nlinarith only [hs]
  have hf : ((Nat.fib (6*(n+1))/2 : ℕ) : ℝ) * 2 = (Nat.fib (k+3) : ℝ) := by
    rw [show k+3=6*(n+1) by dsimp [k]; omega]
    exact_mod_cast half_fib (n:=6*(n+1)) (by omega)
  have h := show ((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ) : ℝ) = (Nat.fib k : ℝ) * (Nat.fib (k+6) : ℝ) / 4 by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hc]
    nlinarith only [hf, congrArg (fun x : ℝ => x^2) hf]
  have hpos₁ : 0 < (Nat.fib k : ℝ) := by
    exact_mod_cast (Nat.fib_pos.2 (by dsimp [k]; omega : 0 < k))
  have hpos₂ : 0 < (Nat.fib (k+6) : ℝ) := by
    exact_mod_cast (Nat.fib_pos.2 (by omega : 0 < k+6))
  rw [h]
  change 1 / ((Nat.fib k : ℝ) * (Nat.fib (k+6) : ℝ) / 4) =
    ((Nat.fib (k+7) : ℝ) / (Nat.fib (k+6) : ℝ) - (Nat.fib (k+1) : ℝ) / (Nat.fib k : ℝ)) / 2
  field_simp [hpos₁.ne',hpos₂.ne']
  nlinarith only [hd]

private theorem candidate_sum :
    HasSum (fun n : ℕ => 1 / ((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ) : ℝ)) (Real.sqrt 5/4-1/2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).2
  let ratio (n : ℕ) : ℝ := (Nat.fib (6*n+4) : ℝ) / (Nat.fib (6*n+3) : ℝ)
  have hsum (m : ℕ) : ∑ n ∈ Finset.range m, 1 / ((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ) : ℝ) =
      (ratio m - ratio 0)/2 := by
    simp only [ratio_step]
    simp only [← Finset.sum_div]
    exact congrArg (fun z : ℝ => z/2) (Finset.sum_range_sub ratio m)
  have hlim : Tendsto ratio atTop (𝓝 Real.goldenRatio) := by
    have hi : Tendsto (fun n : ℕ => 6*n+3) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun m => ⟨m, fun n hn => by omega⟩)
    exact tendsto_fib_succ_div_fib_atTop.comp hi
  have h0 : ratio 0 = 3/2 := by norm_num [ratio]
  simp_rw [hsum, h0]
  convert (hlim.sub_const (3/2)).div_const 2 using 1
  simp [Real.goldenRatio]
  ring

private theorem representation_mem {x i j : ℕ} (h : Nat.fib i + j^2 = x) :
    (i,j) ∈ ((Finset.range (x+2) ×ˢ Finset.range (x+1)).filter fun p => Nat.fib p.1 + p.2^2 = x) := by
  have hi := Nat.le_fib_add_one i
  have hj : j ≤ j^2 := by
    cases j
    · simp
    · simp
      nlinarith
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩,h⟩

private theorem fourth_representation (n : ℕ) :
    Nat.fib (2*(6*n+3)) + (3*(Nat.fib (6*n+3)/2))^2 = (1 + (Nat.fib (6*(n+1))/2)^2 : ℕ) := by
  let j := 6*n+3
  let y := Nat.fib (j+3)/2
  let z := 3*(Nat.fib j/2)
  have hyr : (y : ℝ)*2 = (Nat.fib (j+3) : ℝ) := by
    unfold y
    exact_mod_cast half_fib (n:=j+3) (by dsimp [j]; omega)
  have hzr : (z : ℝ)*2 = 3*(Nat.fib j : ℝ) := by
    have h : ((Nat.fib j/2 : ℕ) : ℝ)*2 = (Nat.fib j : ℝ) := by
      exact_mod_cast half_fib (n:=j) (by dsimp [j]; omega)
    push_cast [z]
    linarith
  have hs := alternating_square j
  have hj : (-1 : ℝ)^j = -1 := by
    rw [show j = 2*(3*n+1)+1 by dsimp [j]; omega, pow_succ, pow_mul]
    norm_num
  rw [hj] at hs
  have hd : (Nat.fib (2*j) : ℝ) = (Nat.fib j : ℝ) * (2*(Nat.fib (j+1) : ℝ)-(Nat.fib j : ℝ)) := by
    rw [Nat.fib_two_mul, Nat.cast_mul, Nat.cast_sub]
    · push_cast
      rfl
    · have h := Nat.fib_le_fib_succ (n:=j)
      omega
  have hx : ((y : ℝ)*2)^2 - ((z : ℝ)*2)^2 = 4*((Nat.fib (2*j) : ℝ)-1) := by
    rw [hyr, hzr, hd, fib_three_later]
    nlinarith only [hs]
  have result : (Nat.fib (2*j) : ℝ) + (z : ℝ)^2 = 1 + (y : ℝ)^2 := by
    change (Nat.fib (2*j) : ℝ) + (z : ℝ)^2 = _
    nlinarith only [hx]
  change Nat.fib (2*j) + z^2 = 1 + (Nat.fib (6*(n+1))/2)^2
  rw [show 6*(n+1)=j+3 by dsimp [j]; omega]
  exact_mod_cast result

private theorem enough_ways (n : ℕ) : 4 ≤ ways ((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ)) := by
  by_cases hz : n=0
  · subst n
    change 4 ≤ (((Finset.range (((1 + (Nat.fib (6*(0+1))/2)^2 : ℕ))+2) ×ˢ Finset.range (((1 + (Nat.fib (6*(0+1))/2)^2 : ℕ))+1)).filter fun p => Nat.fib p.1 + p.2^2 = ((1 + (Nat.fib (6*(0+1))/2)^2 : ℕ)))).card
    let selected : Finset (ℕ × ℕ) := {(1,4),(2,4),(6,3),(7,2)}
    have hcard : selected.card = 4 := by decide
    rw [← hcard]
    apply Finset.card_le_card
    intro p hp
    simp only [selected, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact representation_mem (by decide)
  let j := 6*n+3
  let y := Nat.fib (6*(n+1))/2
  let z := 3*(Nat.fib j/2)
  let selected : Finset (ℕ × ℕ) := {(1,y),(2,y),(j+3,y-1),(2*j,z)}
  have h3 : j+3 ≠ 2*j := by dsimp [j]; omega
  have h4 : 1 ≠ 2*j := by dsimp [j]; omega
  have h5 : 2 ≠ 2*j := by dsimp [j]; omega
  have hcard : selected.card = 4 := by
    simp [selected, Finset.card_insert_of_notMem,h3,h4,h5]
  change 4 ≤ (((Finset.range (((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ))+2) ×ˢ Finset.range (((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ))+1)).filter fun p => Nat.fib p.1 + p.2^2 = ((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ)))).card
  rw [← hcard]
  apply Finset.card_le_card
  intro p hp
  simp only [selected, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact representation_mem (by simp [y])
  · exact representation_mem (by simp [y])
  · apply representation_mem
    have hf : y*2 = Nat.fib (6*(n+1)) := half_fib (by omega)
    have hp₀ : 0 < y := by
      have hl : 0 < Nat.fib (6*(n+1)) := Nat.fib_pos.mpr (by omega)
      omega
    have ht : y-1+1=y := by omega
    conv_lhs => rw [show j+3=6*(n+1) by dsimp [j]; omega, ← hf]
    change y*2 + (y-1)^2 = 1+y^2
    nlinarith only [ht,congrArg (fun k : ℕ => k^2) ht]
  · exact representation_mem (fourth_representation n)

private theorem candidate_strict : StrictMono (fun n : ℕ => (1 + (Nat.fib (6*(n+1))/2)^2 : ℕ)) := by
  intro n m hnm
  have hn : 2 ≤ 6*(n+1) := by omega
  have hf := (Nat.fib_lt_fib hn).2 (by omega : 6*(n+1) < 6*(m+1))
  have hd₁ := half_fib (n:=6*(n+1)) (by omega)
  have hd₂ := half_fib (n:=6*(m+1)) (by omega)
  have hsmall : Nat.fib (6*(n+1))/2 < Nat.fib (6*(m+1))/2 := by omega
  exact Nat.add_lt_add_left (Nat.pow_lt_pow_left hsmall (by decide)) _

private theorem enumeration (h1 : ∀ n : ℕ, ways ((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ)) ≤ 4)
    (h2 : ∀ x : ℕ, Has4Ways x → ∃ n : ℕ, (1 + (Nat.fib (6*(n+1))/2)^2 : ℕ)=x) (n : ℕ) : a (n+1) = (1 + (Nat.fib (6*(n+1))/2)^2 : ℕ) := by
  have hmem (n : ℕ) : Has4Ways ((1 + (Nat.fib (6*(n+1))/2)^2 : ℕ)) :=
    le_antisymm (h1 n) (enough_ways n)
  have hi : (Set.ofPred Has4Ways).Infinite :=
    (Set.infinite_range_of_injective candidate_strict.injective).mono
      (by rintro _ ⟨k,rfl⟩; exact hmem k)
  have hr : ∀ k : ℕ, Has4Ways k → k ∈ Set.range (fun n : ℕ => (1 + (Nat.fib (6*(n+1))/2)^2 : ℕ)) := by
    intro k hk
    exact h2 k hk
  have ht : (fun k => Has4Ways ((1 + (Nat.fib (6*(k+1))/2)^2 : ℕ))) = (fun _ => True) := by
    funext k
    exact propext (iff_true_intro (hmem k))
  change Nat.nth Has4Ways n = (1 + (Nat.fib (6*(n+1))/2)^2 : ℕ)
  symm
  simpa [ht] using
    (Nat.nth_comp_of_strictMono (n:=n) candidate_strict hr (fun h => (hi h).elim))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a362434.main := by
  intro hA hB hC hD
  have h1 := upper hA hB
  have h2 := covers hC hD
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa using (enumeration h1 h2 k).trans (candidate_eq k)
  · simpa only [enumeration h1 h2] using candidate_sum

end

end OMA.R_oeis_a362434_R2
