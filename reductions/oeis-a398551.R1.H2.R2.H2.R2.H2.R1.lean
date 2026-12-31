import OMAReductions.R_oeis_a398551_R1_H2_R2_H2_R2
import Mathlib

/-
# A398551: a small summand bound and a factor at least 13

Credit: @retiredrats
Source: https://oeis.org/A398551
Uses @k-karthik-pai's count_iff and list of 38 exceptional classes.
In these classes, for 400000 < n < 4730880 we can always take one
isolated prime ≤2909. For the unbounded part only one neighbor per
prime needs examination. At least one of those two numbers must have
least prime factor ≥13. The factor-pair formulation is exact.
-/

namespace OMA.R_oeis_a398551_R1_H2_R2_H2_R2_H2_R1
open OMA.S_oeis_a398551

def H1 : Prop :=
  ∀ r ∈ ([2, 208, 212, 328, 332, 418, 460, 628, 632, 658, 768, 838, 842, 922, 926, 988, 992, 1048, 1052, 1258, 1262, 1318, 1322, 1384, 1388, 1468, 1472, 1542, 1652, 1678, 1682, 1850, 1892, 1978, 1982, 2098, 2102, 2308] : List ℕ), ∀ k : ℕ, k < 2048 → 400000 < r+2310*k →
    ∃ p q : ℕ, p ≤ 2909 ∧ IsIsolated p ∧ IsIsolated q ∧ p+q=r+2310*k

def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 11 < p → 11 < q →
    (p+q)%2310 ∈ ([2, 208, 212, 328, 332, 418, 460, 628, 632, 658, 768, 838, 842, 922, 926, 988, 992, 1048, 1052, 1258, 1262, 1318, 1322, 1384, 1388, 1468, 1472, 1542, 1652, 1678, 1682, 1850, 1892, 1978, 1982, 2098, 2102, 2308] : List ℕ) →
    (IsIsolated p ∧ IsIsolated q ↔
      ∃ x y u v : ℕ, 5 ≤ x ∧ x ≤ y ∧ 5 ≤ u ∧ u ≤ v ∧ (13 ≤ x ∨ 13 ≤ u) ∧
        (if p%3=1 then p-2 else p+2) = x*y ∧
        (if q%3=1 then q-2 else q+2) = u*v)

def H3 : Prop :=
  ∀ n : ℕ, 4730880 ≤ n → Even n → n%2310 ∈ ([2, 208, 212, 328, 332, 418, 460, 628, 632, 658, 768, 838, 842, 922, 926, 988, 992, 1048, 1052, 1258, 1262, 1318, 1322, 1384, 1388, 1468, 1472, 1542, 1652, 1678, 1682, 1850, 1892, 1978, 1982, 2098, 2102, 2308] : List ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 < p ∧ 11 < q ∧ p+q=n ∧
      ∃ x y u v : ℕ, 5 ≤ x ∧ x ≤ y ∧ 5 ≤ u ∧ u ≤ v ∧ (13 ≤ x ∨ 13 ≤ u) ∧
        (if p%3=1 then p-2 else p+2) = x*y ∧
        (if q%3=1 then q-2 else q+2) = u*v


theorem main : H1 → H2 → H3 → OMA.R_oeis_a398551_R1_H2_R2_H2_R2.H2 := by
  intro cover paired tail n big even bad
  apply (OMA.R_oeis_a398551_R1_H2_R2_H2_R2.count_iff n).mpr
  by_cases small : n < 4730880
  · have e := Nat.mod_add_div n 2310
    obtain ⟨p,q,_,a,b,c⟩ := cover _ bad (n/2310) (by omega) (by omega)
    exact ⟨p,q,a,b,c.trans e⟩
  · obtain ⟨p,q,hp,hq,gp,gq,h,f⟩ := tail n (by omega) even bad
    have b := (paired p q hp hq gp gq (by rw [h];exact bad)).mpr f
    exact ⟨p,q,b.1,b.2,h⟩

end OMA.R_oeis_a398551_R1_H2_R2_H2_R2_H2_R1
