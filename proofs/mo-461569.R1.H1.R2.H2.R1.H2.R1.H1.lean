import OMAReductions.R_mo_461569_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-
# Raising the necessary exponent modulus from 840 to 148414762696200

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569
The initial reduction, reduce_power and euler_test are by @PythonProgrammer77.
The primality cutoff in pcheck is enlarged.
Source: https://github.com/lefttosolve2/open-math-agents/pull/403629

For a=r+C*t, test s=t mod l against the odd classes x=r mod (d*l).
Each group has a modulus m=d*l*z dividing C*l. Thus one only lifts r,
using z possibilities. The exponent of the other term is then forced
modulo m. The choices of z and of the prime may vary with the case.
After eliminating every nonzero s we multiply C by l and repeat.
-/
namespace DecimalSieve
private theorem reduce_power (p m : ℕ) (hp : 1 < p) (hm : 10^m % p = 1) (a : ℕ) :
    10^a ≡ 10^(a%m) [MOD p] := by
  have h : 10^m ≡ 1 [MOD p] := by
    unfold Nat.ModEq
    rw [hm,Nat.mod_eq_of_lt hp]
  have e := (h.pow (a/m)).mul_left (10^(a%m))
  rwa [← pow_mul, ← pow_add,Nat.mod_add_div,one_pow,mul_one] at e

private theorem euler_test (a r k p m : ℕ) (eq : k*(k+1)=10^a+10^(2*r))
    (pr : p.Prime) (big : 2 < p) (per : 10^m%p=1) :
    let v := (1+4*(10^(a%m)+(10^(r%m))^2))%p
    ¬(v ≠ 0 ∧ v^((p-1)/2)%p ≠ 1) := by
  have h := ((reduce_power p m (by omega) per a).add
    ((reduce_power p m (by omega) per r).pow 2)).mul_left 4
  have h' := h.add_left 1
  rw [← pow_mul, Nat.mul_comm r 2, ← eq,
    show 1+4*(k*(k+1)) = (2*k+1)^2 by ring] at h'
  intro v bad
  have hv : (2*k+1)^2%p = v := h'
  by_cases div : p ∣ 2*k+1
  · exact bad.1 (hv.symm.trans (Nat.mod_eq_zero_of_dvd (dvd_pow div (by decide : 2 ≠ 0))))
  have cop := (pr.coprime_iff_not_dvd.mpr div).symm
  have hh := Nat.ModEq.pow_card_sub_one_eq_one pr cop
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  apply bad.2
  rw [← hv,← Nat.pow_mod,← pow_mul,show 2*((p-1)/2)=p-1 by omega]
  exact (show (2*k+1)^(p-1)%p = 1%p from hh).trans (Nat.mod_eq_of_lt (by omega))

private theorem pcheck (p : ℕ) (h : (p < 256 ∧ p.Prime) ∨
    (255 < p ∧ p < 256^2 ∧ p.Coprime (Nat.factorial 255))) : p.Prime := by
  rcases h with h|⟨lo,hi,hc⟩
  · exact h.2
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm hu hd
  have hs : p.sqrt < 256 := Nat.sqrt_lt.mpr (by rw [← pow_two]; exact hi)
  have g := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 255))
  rw [show p.gcd (Nat.factorial 255) = 1 from hc] at g
  have := Nat.eq_one_of_dvd_one g
  omega


/-- A lift group z extends the r-residue by z possibilities. The tested
modulus divides C*l, so t mod l fixes the difference in every lift. -/
def primes (C d l : ℕ) (F : List (ℕ × List ℕ)) : Bool :=
  F.all fun z => decide (0 < z.1 ∧ d*l*z.1 ∣ C*l) && z.2.all fun p =>
    decide (((p < 256 ∧ p.Prime) ∨ (255 < p ∧ p < 256^2 ∧ p.Coprime (Nat.factorial 255))) ∧
      2 < p ∧ 10^(d*l*z.1)%p=1)

def cert (C d l : ℕ) (F : List (ℕ × List ℕ)) : Bool :=
  Nat.allLTTR (d*l) fun x _ =>
    if x%2=1 then Nat.allLTTR l (fun s _ =>
      if s=0 then true else
      F.any fun z => Nat.allLTTR z.1 fun i _ =>
        let u := x+d*l*i
        let m := d*l*z.1
        z.2.any fun p =>
          let v := (1+4*(10^((u+C*s)%m)+(10^u)^2))%p
          decide (v ≠ 0 ∧ v^((p-1)/2)%p ≠ 1)) else true

theorem amplify (k r t C l d : ℕ) (eq : k*(k+1)=10^(r+C*t)+10^(2*r))
    (odd : r%2=1) (hd : 0 < d) (even : d%2=0) (hl : 0 < l)
    (F : List (ℕ × List ℕ))
    (pr : primes C d l F = true) (cover : cert C d l F = true) :
    l ∣ t := by
  have hr : r%(d*l)%2 = 1 := by
    have dv : 2 ∣ d*l := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero even) _
    rwa [Nat.mod_mod_of_dvd _ dv]
  by_contra ne
  have nn : t%l ≠ 0 := fun h => ne (Nat.dvd_of_mod_eq_zero h)
  unfold cert at cover
  have hit := Nat.allLTTR_eq_true.mp cover (r%(d*l)) (Nat.mod_lt _ (by positivity))
  rw [if_pos hr] at hit
  have u := Nat.allLTTR_eq_true.mp hit (t%l) (Nat.mod_lt _ hl)
  rw [if_neg nn] at u
  obtain ⟨z,hz,ok⟩ := List.any_eq_true.mp u
  unfold primes at pr
  obtain ⟨good,prime⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pr z hz)
  obtain ⟨pos,dv⟩ := of_decide_eq_true good
  have a := Nat.allLTTR_eq_true.mp ok (r/(d*l)%z.1) (Nat.mod_lt _ pos)
  obtain ⟨p,hp,hb⟩ := List.any_eq_true.mp a
  have bad := of_decide_eq_true hb
  rw [← Nat.mod_mul] at bad
  have same : (r%(d*l*z.1)+C*(t%l))%(d*l*z.1) = (r+C*t)%(d*l*z.1) := by
    have mt := ((Nat.mod_modEq t l).mul_left' C).of_dvd dv
    exact (Nat.mod_modEq r (d*l*z.1)).add mt
  rw [same] at bad
  obtain ⟨w,big,per⟩ := of_decide_eq_true (List.all_eq_true.mp prime p hp)
  exact euler_test _ _ _ _ _ eq (pcheck p w) big per bad

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem valid5 : primes 840 10 5 [(1,[251,21401,25601]),
    (3,[151,4201]),
    (4,[401,1201,1601]),
    (12,[401,601,1201,32401])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem hit5 : cert 840 10 5 [(1,[251,21401,25601]),
    (3,[151,4201]),
    (4,[401,1201,1601]),
    (12,[401,601,1201,32401])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem valid11 : primes 4200 4 11 [(1,[23,89,4093,8779,21649]),
    (2,[617]),
    (3,[67]),
    (5,[331,661,1321,18041]),
    (6,[67,617,2377])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem hit11 : cert 4200 4 11 [(1,[23,89,4093,8779,21649]),
    (2,[617]),
    (3,[67]),
    (5,[331,661,1321,18041]),
    (6,[67,617,2377])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem valid13 : primes 46200 6 13 [(1,[53,79,157,859,6397]),
    (2,[521,3121]),
    (4,[313]),
    (5,[131,1951,15601]),
    (7,[547,17837]),
    (10,[131,15601,19501])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem hit13 : cert 46200 6 13 [(1,[53,79,157,859,6397]),
    (2,[521,3121]),
    (4,[313]),
    (5,[131,1951,15601]),
    (7,[547,17837]),
    (10,[131,15601,19501])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem valid17 : primes 600600 28 17 [(1,[103,2381,4013]),
    (2,[953]),
    (3,[409,613,1429,3061,4999,17851]),
    (5,[9521,10711,14281]),
    (6,[409,613,953,1429,2857]),
    (10,[1361,9521,14281]),
    (15,[409,613,1021,3571,8161,14281])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem hit17 : cert 600600 28 17 [(1,[103,2381,4013]),
    (2,[953]),
    (3,[409,613,1429,3061,4999,17851]),
    (5,[9521,10711,14281]),
    (6,[409,613,953,1429,2857]),
    (10,[1361,9521,14281]),
    (15,[409,613,1021,3571,8161,14281])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem valid19 : primes 10210200 60 19 [(1,[191,229,571,761,1901,2281,3041,4789,20521,21319]),
    (2,[457,4561]),
    (11,[419,6271,12541]),
    (13,[1483,7411,14821]),
    (17,[647,3877,19381]),
    (22,[419,457,6271,6689,12541])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem hit19 : cert 10210200 60 19 [(1,[191,229,571,761,1901,2281,3041,4789,20521,21319]),
    (2,[457,4561]),
    (11,[419,6271,12541]),
    (13,[1483,7411,14821]),
    (17,[647,3877,19381]),
    (22,[419,457,6271,6689,12541])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem valid23 : primes 193993800 20 23 [(1,[47,139,461,691,1289,2531]),
    (2,[2393]),
    (3,[277,829,1381,5521,9661]),
    (6,[277,829,1381,1657,2393,5521,9661]),
    (7,[967,3221,6763]),
    (21,[277,967,3221,20287])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem hit23 : cert 193993800 20 23 [(1,[47,139,461,691,1289,2531]),
    (2,[2393]),
    (3,[277,829,1381,5521,9661]),
    (6,[277,829,1381,1657,2393,5521,9661]),
    (7,[967,3221,6763]),
    (21,[277,967,3221,20287])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem valid29 : primes 4461857400 28 29 [(1,[59,349,3191,11369,16763,19489,38861,43037]),
    (2,[233]),
    (3,[2437,4003,41413]),
    (5,[1451,6091,34511]),
    (6,[233,2437,4003,13921]),
    (13,[5279,11311,30161]),
    (15,[1451,1741,2437,4003,6091,34511]),
    (22,[233,1277,8933,35729,53593])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem hit29 : cert 4461857400 28 29 [(1,[59,349,3191,11369,16763,19489,38861,43037]),
    (2,[233]),
    (3,[2437,4003,41413]),
    (5,[1451,6091,34511]),
    (6,[233,2437,4003,13921]),
    (13,[5279,11311,30161]),
    (15,[1451,1741,2437,4003,6091,34511]),
    (22,[233,1277,8933,35729,53593])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem valid31 : primes 129393864600 24 31 [(1,[373,1489,2791,5209,44641]),
    (5,[311,1861,11161,12401]),
    (7,[1303,8681,31249,52081]),
    (11,[683,2729,14323,43649]),
    (13,[1613,6449,24181]),
    (17,[3163,4217,23189,44269]),
    (19,[2357,7069,23561,42409,49477]),
    (25,[311,1861,4651,12401,23251,37201])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem hit31 : cert 129393864600 24 31 [(1,[373,1489,2791,5209,44641]),
    (5,[311,1861,11161,12401]),
    (7,[1303,8681,31249,52081]),
    (11,[683,2729,14323,43649]),
    (13,[1613,6449,24181]),
    (17,[3163,4217,23189,44269]),
    (19,[2357,7069,23561,42409,49477]),
    (25,[311,1861,4651,12401,23251,37201])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem valid37 : primes 4011209802600 24 37 [(1,[149,223,3109,4663,7253]),
    (5,[1481,2221,4441,14431,15541,35521]),
    (7,[2591,6217,29527]),
    (11,[3257,9769,24421,46399]),
    (13,[2887,17317,51949]),
    (17,[1259,7549,50321,52837,56611]),
    (23,[5107,17021,30637,40849]),
    (25,[1481,2221,3701,4441,27751])] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem hit37 : cert 4011209802600 24 37 [(1,[149,223,3109,4663,7253]),
    (5,[1481,2221,4441,14431,15541,35521]),
    (7,[2591,6217,29527]),
    (11,[3257,9769,24421,46399]),
    (13,[2887,17317,51949]),
    (17,[1259,7549,50321,52837,56611]),
    (23,[5107,17021,30637,40849]),
    (25,[1481,2221,3701,4441,27751])] = true := by decide +kernel

end DecimalSieve
open DecimalSieve

theorem OMA.solution : OMA.R_mo_461569_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro k r t0 odd eq0
  obtain ⟨t1,e0⟩ := amplify k r t0 840 5 10 eq0 odd (by decide) (by decide) (by decide) _ valid5 hit5
  have eq1 : k*(k+1) = 10^(r+4200*t1)+10^(2*r) := by
    rw [eq0,e0,← Nat.mul_assoc 840 5]
  obtain ⟨t2,e1⟩ := amplify k r t1 4200 11 4 eq1 odd (by decide) (by decide) (by decide) _ valid11 hit11
  have eq2 : k*(k+1) = 10^(r+46200*t2)+10^(2*r) := by
    rw [eq1,e1,← Nat.mul_assoc 4200 11]
  obtain ⟨t3,e2⟩ := amplify k r t2 46200 13 6 eq2 odd (by decide) (by decide) (by decide) _ valid13 hit13
  have eq3 : k*(k+1) = 10^(r+600600*t3)+10^(2*r) := by
    rw [eq2,e2,← Nat.mul_assoc 46200 13]
  obtain ⟨t4,e3⟩ := amplify k r t3 600600 17 28 eq3 odd (by decide) (by decide) (by decide) _ valid17 hit17
  have eq4 : k*(k+1) = 10^(r+10210200*t4)+10^(2*r) := by
    rw [eq3,e3,← Nat.mul_assoc 600600 17]
  obtain ⟨t5,e4⟩ := amplify k r t4 10210200 19 60 eq4 odd (by decide) (by decide) (by decide) _ valid19 hit19
  have eq5 : k*(k+1) = 10^(r+193993800*t5)+10^(2*r) := by
    rw [eq4,e4,← Nat.mul_assoc 10210200 19]
  obtain ⟨t6,e5⟩ := amplify k r t5 193993800 23 20 eq5 odd (by decide) (by decide) (by decide) _ valid23 hit23
  have eq6 : k*(k+1) = 10^(r+4461857400*t6)+10^(2*r) := by
    rw [eq5,e5,← Nat.mul_assoc 193993800 23]
  obtain ⟨t7,e6⟩ := amplify k r t6 4461857400 29 28 eq6 odd (by decide) (by decide) (by decide) _ valid29 hit29
  have eq7 : k*(k+1) = 10^(r+129393864600*t7)+10^(2*r) := by
    rw [eq6,e6,← Nat.mul_assoc 4461857400 29]
  obtain ⟨t8,e7⟩ := amplify k r t7 129393864600 31 24 eq7 odd (by decide) (by decide) (by decide) _ valid31 hit31
  have eq8 : k*(k+1) = 10^(r+4011209802600*t8)+10^(2*r) := by
    rw [eq7,e7,← Nat.mul_assoc 129393864600 31]
  obtain ⟨t9,e8⟩ := amplify k r t8 4011209802600 37 24 eq8 odd (by decide) (by decide) (by decide) _ valid37 hit37
  exact ⟨t9,by omega⟩
