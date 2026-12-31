import OMAReductions.R_oeis_a377285_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @TheBeems (parent reduction and spacing argument)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405600
-- Credit: @eltociear (statement)
-- Credit: Chai Wah Wu (OEIS conjecture)
-- Source: https://oeis.org/A377285

namespace FourHitSpacing
open Finset

private lemma offset {a n k : ℕ} (hn : 0 < n) (hd : 2^a ∣ n) (ho : Odd (n.choose k)) :
    2^a ∣ k := by
  cases n with
  | zero => cases hn
  | succ n =>
    cases k with
    | zero => exact dvd_zero _
    | succ k =>
      apply (ho.coprime_two_left.pow_left a).dvd_of_dvd_mul_left
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hd _

private lemma residues {x v : ℕ} (h : x^2 = 24*v + 1) : x%2 = 1 ∧ (x%6 = 1 ∨ x%6 = 5) := by
  have aux (d : ℕ) (hd : d ∣ x) : d ∣ 24*v + 1 := by
    rw [← h, sq]
    exact dvd_mul_of_dvd_left hd _
  constructor
  · by_contra he
    have := aux 2 (by omega)
    omega
  · have h6 : (x%6)*(x%6)%6 = 1 := by
      rw [← Nat.mul_mod, ← sq, h]
      omega
    have check : ∀ r : Fin 6, r.val * r.val % 6 = 1 → r.val = 1 ∨ r.val = 5 := by decide
    exact check ⟨x%6, Nat.mod_lt _ (by decide)⟩ h6

private lemma separation {x y i j a s : ℕ} (hx : x^2 = 24*(s+i)+1)
    (hy : y^2 = 24*(s+j)+1) (hi : 2^a ∣ i) (hj : 2^a ∣ j)
    (hlt : x < y) (hs : (y+x)%4 = 2) : x + 4*2^a ≤ y := by
  have hprod : 8 * 2^a ∣ (y+x)*(y-x) := by
    rw [← Nat.sq_sub_sq, hx, hy, show 24*(s+j)+1-(24*(s+i)+1) = 24*(j-i) by omega]
    exact Nat.mul_dvd_mul (by decide : 8 ∣ 24) (Nat.dvd_sub hj hi)
  let q := (y+x)/2
  have hq : y+x = 2*q := by unfold q; omega
  have odd : Odd q := Nat.odd_iff.mpr (by omega)
  rw [hq, mul_assoc, show 8*2^a = 2*(2^(a+2)) by ring] at hprod
  have dv := (odd.coprime_two_left.pow_left (a+2)).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hprod)
  rw [show 2^(a+2) = 4*2^a by ring] at dv
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) dv
  omega

private lemma spanEight {x y z w : ℕ} (xy : x < y) (yz : y < z) (zw : z < w)
    (hx : x%2 = 1 ∧ (x%6 = 1 ∨ x%6 = 5)) (hy : y%2 = 1 ∧ (y%6 = 1 ∨ y%6 = 5))
    (hz : z%2 = 1 ∧ (z%6 = 1 ∨ z%6 = 5)) (hw : w%2 = 1 ∧ (w%6 = 1 ∨ w%6 = 5)) :
    x + 8 ≤ w := by
  have h : x + 6 ≤ z := by omega
  omega

private lemma spanPower {x y z i j k a s : ℕ} (hx : x^2 = 24*(s+i)+1)
    (hy : y^2 = 24*(s+j)+1) (hz : z^2 = 24*(s+k)+1)
    (hi : 2^a ∣ i) (hj : 2^a ∣ j) (hk : 2^a ∣ k)
    (xy : x < y) (yz : y < z) : x + 4*2^a ≤ z := by
  have hx' := (residues hx).1
  have hy' := (residues hy).1
  have hz' := (residues hz).1
  have h : (y+x)%4 = 2 ∨ (z+x)%4 = 2 ∨ (z+y)%4 = 2 := by omega
  rcases h with h|h|h
  · exact (separation hx hy hi hj xy h).trans yz.le
  · exact separation hx hz hi hk (xy.trans yz) h
  · exact le_trans (Nat.add_le_add_right xy.le _) (separation hy hz hj hk yz h)

end FourHitSpacing

open Finset FourHitSpacing in
theorem OMA.solution : OMA.R_oeis_a377285_R1_H2_R1_H2_R1.H1 := by
  intro n s hn hits hcard a ha
  let f : Fin 4 → ℕ := fun i => hits.orderEmbOfFin rfl ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩
  have fm : StrictMono f := by
    intro i j hij
    exact (hits.orderEmbOfFin rfl).strictMono (show
      (⟨i.val, lt_of_lt_of_le i.isLt hcard⟩ : Fin hits.card) <
      ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩ from hij)
  let X (i : Fin 4) := (24*(s+f i)+1).sqrt
  have mem (i : Fin 4) : f i ∈ hits := orderEmbOfFin_mem _ _ _
  have he (i : Fin 4) : X i ^ 2 = 24*(s+f i)+1 := (mem_filter.mp (mem i)).2.2
  have hd (i : Fin 4) : 2^a ∣ f i := offset hn ha (mem_filter.mp (mem i)).2.1
  have inc : StrictMono X := by
    intro i j hij
    have h := fm hij
    by_contra! e
    have he' := Nat.pow_le_pow_left e 2
    rw [he, he] at he'
    omega
  have xy := inc (show (0 : Fin 4) < 1 by decide)
  have yz := inc (show (1 : Fin 4) < 2 by decide)
  have zw := inc (show (2 : Fin 4) < 3 by decide)
  have h8 := spanEight xy yz zw (residues (he 0)) (residues (he 1))
    (residues (he 2)) (residues (he 3))
  have h4 := spanPower (he 0) (he 1) (he 2) (hd 0) (hd 1) (hd 2) xy yz
  have lo : (24*s+1).sqrt ≤ X 0 := Nat.sqrt_le_sqrt (by omega : 24*s+1 ≤ 24*(s+f 0)+1)
  have hi : f 3 ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem 3)).1)
  apply le_trans (Nat.pow_le_pow_left (show (24*s+1).sqrt + max 8 (4*2^a) ≤ X 3 by omega) 2)
  rw [he]
  omega
