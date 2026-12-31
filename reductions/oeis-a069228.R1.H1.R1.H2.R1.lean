import OMAReductions.R_oeis_a069228_R1_H1_R1
import Mathlib

/-!
# A moving window on the divisor itinerary
Credit: @Zihanbubu. Source: https://oeis.org/A069228.
Use the gate equivalence of the parent reduction. The small cycle forces
a prescribed product in every late window, regardless of the phase.
The proposed fluctuation of the products remains open.
-/

namespace OMA.R_oeis_a069228_R1_H1_R1_H2_R1
open OMA.S_oeis_a069228
open Finset

/-- A finite certificate, valid for every trajectory starting in this phase. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, x 0 = 44 → x 1 = 117 →
    (∀ k, x (k+2) = (x (k+1)+x k) / (x (k+1)+x k).gcd 4) →
    x 36 = 44 ∧ x 37 = 117 ∧
    (∏ j ∈ range 36, (x (j+1)+x j).gcd 4) = 2^38

/-- A local statistic of the word over {1, 2, 4}. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N,
    (∏ j ∈ range 36, (a (n+j+3)+a (n+j+2)).gcd 4) ≠ 2^38

theorem circuit : H1 := by
  intro x h0 h1 recu
  let step (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    let d := (p.2.1+p.1).gcd 4
    (p.2.1, (p.2.1+p.1) / d, p.2.2*d)
  have walk (k : ℕ) : step^[k] (44,117,1) =
      (x k,x (k+1),∏ j ∈ range k, (x (j+1)+x j).gcd 4) := by
    induction k with
    | zero => simp [h0,h1]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, prod_range_succ, recu k]
  have cert : step^[36] (44,117,1) = (44,117,2^38) := by
    unfold step
    decide +kernel
  rw [walk] at cert
  exact ⟨(Prod.mk.inj cert).1, Prod.mk.inj (Prod.mk.inj cert).2⟩


/-- Rigidity check. If the window product stabilizes at this value,
then the original states themselves have period 36 on the same tail. -/
theorem rigidity (N : ℕ) (const : ∀ n ≥ N,
    (∏ j ∈ range 36, (a (n+j+3)+a (n+j+2)).gcd 4) = 2^38) :
    ∀ n ≥ N, a (n+36+2) = a (n+2) := by
  let x (n : ℕ) := a (n+2)
  let d (n : ℕ) := (x (n+1)+x n).gcd 4
  have W (n : ℕ) (hn : N ≤ n) : (∏ j ∈ range 36, d (n+j)) = 2^38 := const n hn
  have periodic (n : ℕ) (hn : N ≤ n) : d (n+36) = d n := by
    have sh := prod_range_succ' (fun j => d (n+j)) 36
    rw [prod_range_succ, W n hn, Nat.add_zero] at sh
    have he : (∏ j ∈ range 36, d (n+(j+1))) = 2^38 := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using W (n+1) (by omega)
    rw [he] at sh
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2^38) sh
  let D (n : ℕ) := (x n:ℤ)*x (n+37) - (x (n+1):ℤ)*x (n+36)
  have recu (n : ℕ) : (d n:ℤ)*x (n+2) = x (n+1)+(x n:ℤ) := by
    exact_mod_cast (show d n * x (n+2) = x (n+1)+x n from
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
  have step (n : ℕ) (hn : N ≤ n) : (D n).natAbs = d n * (D (n+1)).natAbs := by
    have c := recu (n+36)
    rw [periodic n hn] at c
    have rel : D n = -((d n:ℤ)*D (n+1)) := by
      unfold D
      rw [show n+1+36=n+37 by omega, show n+1+37=n+36+2 by omega]
      linear_combination (x (n+1):ℤ)*c - (x (n+37):ℤ)*(recu n)
    rw [rel, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  have block (n : ℕ) (hn : N ≤ n) (k : ℕ) :
      (D n).natAbs = (∏ j ∈ range k, d (n+j)) * (D (n+k)).natAbs := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, mul_assoc, ← Nat.add_assoc n k 1, ← step (n+k) (by omega)]
      exact ih
  intro n hn
  have big (k : ℕ) : (2^38)^k ∣ (D n).natAbs := by
    suffices ∀ m ≥ N, (2^38)^k ∣ (D m).natAbs from this n hn
    clear hn n
    induction k with
    | zero => simp
    | succ k ih =>
      intro m hm
      rw [pow_succ', block m hm 36, W m hm]
      exact Nat.mul_dvd_mul_left _ (ih (m+36) (by omega))
  have dz : D n = 0 := by
    by_contra h
    exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) (big (D n).natAbs)))
      (Nat.lt_pow_self (by decide : 1 < 2^38))
  have cross : x n * x (n+36+1) = x (n+1) * x (n+36) := by
    exact_mod_cast sub_eq_zero.mp dz
  have cop (k : ℕ) : (x k).Coprime (x (k+1)) :=
    (OMA.R_oeis_a069228_R1.pair_bounds k).2.2
  apply Nat.dvd_antisymm
  · apply (cop (n+36)).dvd_of_dvd_mul_right
    rw [cross]
    exact dvd_mul_left _ _
  · apply (cop n).dvd_of_dvd_mul_left
    rw [← cross]
    exact dvd_mul_right _ _

theorem main : H1 → H2 → OMA.R_oeis_a069228_R1_H1_R1.H2 := by
  intro h word
  refine (OMA.R_oeis_a069228_R1_H1_R1.exact_reduction.mp ?_).2
  intro n hit
  let x (j : ℕ) := a (n+j+2)
  have ini : x 0 = 44 ∧ x 1 = 117 := Prod.mk.inj hit
  have rule (k : ℕ) : x (k+2) = (x (k+1)+x k) / (x (k+1)+x k).gcd 4 := rfl
  obtain ⟨hx,hy,prod⟩ := h x ini.1 ini.2 rule
  have cyc (j : ℕ) : x (j+36) = x j ∧ x (j+37) = x (j+1) := by
    induction j with
    | zero => exact ⟨hx.trans ini.1.symm,hy.trans ini.2.symm⟩
    | succ j ih =>
      refine ⟨by rw [show j+1+36=j+37 by omega, ih.2], ?_⟩
      rw [show j+1+37=j+36+2 by omega, rule (j+36), rule j, ih.1, ih.2]
  let d (j : ℕ) := (x (j+1)+x j).gcd 4
  have fixed (t : ℕ) : (∏ j ∈ range 36, d (t+j)) = 2^38 := by
    induction t with
    | zero => simpa [d] using prod
    | succ t ih =>
      have hd : d (t+36) = d t := by unfold d; rw [(cyc t).1,(cyc t).2]
      have sh := prod_range_succ' (fun j => d (t+j)) 36
      rw [prod_range_succ, hd, Nat.add_zero] at sh
      have hp : 0 < d t := Nat.gcd_pos_of_pos_right _ (by decide)
      rw [← ih]
      apply Nat.eq_of_mul_eq_mul_right hp
      simpa only [Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using sh.symm
  obtain ⟨m,hm,bad⟩ := word n
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  apply bad
  simpa only [d,x,Nat.add_assoc] using fixed t

end OMA.R_oeis_a069228_R1_H1_R1_H2_R1
