import OMAReductions.R_oeis_a398551_R1_H2_R2_H2_R2_H2_R1
import Mathlib

open OMA.S_oeis_a398551

/-
# One of the two unfixed neighbors must lack small divisors
Credit: @retiredrats
Source: https://oeis.org/A398551

For an odd prime >11, one of its neighbors is a multiple of 3.
Call the other one h(p). In the 38 classes of @k-karthik-pai,
at least one of h(p), h(q) is free of the primes 5, 7 and 11.
This explains the minimum factor 13 on one side, in place of 5.
-/
namespace HardNeighbor

def h (p : ℕ) := if p%3=1 then p-2 else p+2

def holes : List ℕ := [2, 208, 212, 328, 332, 418, 460, 628, 632, 658, 768, 838, 842, 922, 926, 988, 992, 1048, 1052, 1258, 1262, 1318, 1322, 1384, 1388, 1468, 1472, 1542, 1652, 1678, 1682, 1850, 1892, 1978, 1982, 2098, 2102, 2308]

def flagged (r : ℕ) : Bool :=
  let x := if r%3=1 then r+2308 else r+2
  decide (r.gcd 2310=1 ∧ (x%5=0 ∨ x%7=0 ∨ x%11=0))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
theorem blocked : holes.all (fun t => (List.range 2310).all (fun r =>
    !(flagged r && flagged ((t+2310-r)%2310)))) = true := by
  decide +kernel

lemma cop {p : ℕ} (hp : p.Prime) (gt : 11 < p) : p.gcd 2310=1 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro d
  rw [show 2310 = 2*3*5*7*11 by decide] at d
  simp only [hp.dvd_mul] at d
  rcases d with (((u|u)|u)|u)|u <;>
    have v := Nat.le_of_dvd (by decide) u <;> omega

lemma third {p : ℕ} (hp : p.Prime) (gt : 11 < p) : p%3 = 1 ∨ p%3 = 2 := by
  have ne : ¬ 3 ∣ p := by
    intro d
    rcases hp.eq_one_or_self_of_dvd 3 d with h|h <;> omega
  omega

lemma side {p : ℕ} (hp : p.Prime) (gt : 11 < p) :
    IsIsolated p ↔ ¬(h p).Prime := by
  constructor
  · rintro ⟨_,l,r⟩
    unfold h
    split <;> assumption
  · intro bad
    refine ⟨hp,?_⟩
    rcases third hp gt with e|e
    · rw [h,if_pos e] at bad
      exact ⟨bad,Nat.not_prime_of_dvd_of_lt (by omega : 3 ∣ p+2) (by decide) (by omega)⟩
    · rw [h,if_neg (by omega)] at bad
      exact ⟨Nat.not_prime_of_dvd_of_lt (by omega : 3 ∣ p-2) (by decide) (by omega),bad⟩

lemma sieve {p : ℕ} (hp : p.Prime) (gt : 11 < p) (small : (h p).minFac < 13) :
    flagged (p%2310) = true := by
  have n : 1 < h p := by unfold h;split <;> omega
  have odd := hp.eq_two_or_odd
  have u := third hp gt
  have ell := Nat.minFac_prime n.ne'
  have v := Nat.minFac_dvd (h p)
  have poss : (h p).minFac = 2 ∨ (h p).minFac = 3 ∨ (h p).minFac = 5 ∨
      (h p).minFac = 7 ∨ (h p).minFac = 11 := by
    have e : ∀ r : Fin 13, r.val.Prime → r.val=2 ∨ r.val=3 ∨ r.val=5 ∨ r.val=7 ∨
      r.val=11 := by decide +kernel
    exact e ⟨_,small⟩ ell
  have g : Nat.gcd (p%2310) 2310=1 := by
    rw [← Nat.gcd_rec,Nat.gcd_comm]
    exact cop hp gt
  unfold flagged
  simp only [decide_eq_true_eq]
  refine ⟨g,?_⟩
  rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 2310)]
  rcases poss with k|k|k|k|k <;> rw [k] at v <;> unfold h at v <;>
    split_ifs at v ⊢ <;> omega

lemma oneLarge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (gp : 11 < p) (gq : 11 < q)
    (bad : (p+q)%2310 ∈ holes) : 13 ≤ (h p).minFac ∨ 13 ≤ (h q).minFac := by
  by_contra! lt
  have m := List.all_eq_true.mp blocked _ bad
  have e := List.all_eq_true.mp m (p%2310) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have key : ((p+q)%2310+2310-p%2310)%2310 = q%2310 := by
    rw [Nat.add_mod]
    omega
  rw [key,sieve hp gp lt.1,sieve hq gq lt.2] at e
  exact Bool.noConfusion (show false=true from e)

lemma factors {p : ℕ} (hp : p.Prime) (gt : 11 < p) (bad : ¬ (h p).Prime) :
    5 ≤ (h p).minFac ∧ (h p).minFac ≤ h p / (h p).minFac ∧
    h p = (h p).minFac*(h p / (h p).minFac) := by
  have n : 1 < h p := by unfold h;split <;> omega
  refine ⟨?_,Nat.minFac_le_div (by omega) bad,(Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm⟩
  have a := Nat.minFac_prime n.ne'
  have v := Nat.minFac_dvd (h p)
  have u := third hp gt
  have odd := hp.eq_two_or_odd
  by_contra! low
  have e : ∀ r : Fin 5, r.val.Prime → r.val=2 ∨ r.val=3 := by decide +kernel
  rcases e ⟨_,low⟩ a with t|t <;> change (h p).minFac = _ at t <;>
    rw [t] at v <;> unfold h at v <;> split at v <;> omega

lemma composite {x y z : ℕ} (a : 5 ≤ x) (b : x ≤ y) (e : z=x*y) : ¬ z.Prime := by
  rw [e]
  exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right x y) (by omega) (by nlinarith)

end HardNeighbor

open HardNeighbor

theorem OMA.solution : OMA.R_oeis_a398551_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro p q hp hq gp gq bad
  constructor
  · rintro ⟨ip,iq⟩
    obtain ⟨a,b,c⟩ := factors hp gp ((side hp gp).mp ip)
    obtain ⟨e,f,g⟩ := factors hq gq ((side hq gq).mp iq)
    exact ⟨_,_,_,_,a,b,e,f,oneLarge hp hq gp gq bad,c,g⟩
  · rintro ⟨x,y,u,v,a,b,c,d,_,e,f⟩
    exact ⟨(side hp gp).mpr (composite a b e),(side hq gq).mpr (composite c d f)⟩
