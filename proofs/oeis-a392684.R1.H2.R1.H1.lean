import OMAReductions.R_oeis_a392684_R1_H2_R1
import Mathlib

/-!
Use the consecutive block from 2 to k+1. Put N = (k+1)!.
Two divisors N/d and N/e for coprime d,e force the entire LCM.
The parent reduction's radix lemma fills any remainder from k-2 to N/6.
The pairs (k,k+1), ..., (3,4), (2,5), (2,3) give overlapping intervals.
-/

namespace FactorialPairs

open Finset OMA.R_oeis_a392684_R1_H2_R1

private theorem start_bound {k n : ℕ} (hk : 7 ≤ k)
    (hn : k.factorial + (∑ i ∈ range (k-1), k.descFactorial (i+1)) < n) :
    5 * k.factorial ≤ 2 * n := by
  have a := Nat.factorial_mul_descFactorial (n := k) (k := k-1) (by omega)
  have b := Nat.factorial_mul_descFactorial (n := k) (k := k-2) (by omega)
  rw [show k - (k-1) = 1 by omega, Nat.factorial_one, one_mul] at a
  rw [show k - (k-2) = 2 by omega, show Nat.factorial 2 = 2 by decide] at b
  rw [show k-1 = k-3+1+1 by omega, sum_range_succ, sum_range_succ,
    show k-3+1+1 = k-1 by omega, show k-3+1 = k-2 by omega] at hn
  omega

private theorem gap {N d : ℕ} (hd : 3 ≤ d) (h : d ∣ N) (h' : d+2 ∣ N) :
    15 * (N/d) ≤ 15 * (N/(d+2)) + 2*N := by
  have a := Nat.div_mul_cancel h
  have b := Nat.div_mul_cancel h'
  have hp : 15 ≤ d*(d+2) := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d*(d+2) by omega)
  nlinarith only [congrArg (fun x : ℕ => x*(d+2)) a, congrArg (fun x : ℕ => x*d) b,
    Nat.mul_le_mul_right N hp]

private theorem choose_pair {k N n : ℕ} (hk : 7 ≤ k) (hN : N = (k+1).factorial)
    (lo : 5 * k.factorial ≤ 2*n) (hi : n ≤ k*k.factorial) :
    ∃ d e : ℕ, d ∣ N ∧ e ∣ N ∧ d.Coprime e ∧
      N/d + N/e + (k-2) ≤ n ∧ 6*n ≤ 6*(N/d + N/e) + N := by
  have dv : ∀ i : ℕ, 0 < i → i ≤ k+1 → i ∣ N := by
    intro i h h'
    rw [hN]
    exact Nat.dvd_factorial h h'
  have lower : 30 * k ≤ k.factorial := by
    have h : 30 ≤ (k-1).factorial :=
      le_trans (by decide : 30 ≤ Nat.factorial 6) (Nat.factorial_le (by omega))
    calc
      _ ≤ (k-1).factorial * k := Nat.mul_le_mul_right _ h
      _ = k.factorial := by
        rw [mul_comm]
        conv_rhs => rw [show k = k-1+1 by omega, Nat.factorial_succ]
        rw [show k-1+1=k by omega]
  have eqN : N = (k+1)*k.factorial := hN.trans (Nat.factorial_succ _)
  have nle : n ≤ N := by rw [eqN, Nat.succ_mul]; omega
  have big : 30*k ≤ N := by omega
  have q₁ : N/(k+1) = k.factorial := by rw [eqN, Nat.mul_div_cancel_left _ (by omega)]
  have q₂ : 7 * (N/k) ≤ 8 * k.factorial := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    nlinarith only [Nat.div_mul_cancel (dv k (by omega) (by omega)), eqN,
      Nat.mul_le_mul_right k.factorial hk]
  let P := fun d : ℕ => 3 ≤ d ∧ N/d + N/(d+1) + (k-2) ≤ n
  have hp : ∃ d, P d := ⟨k, by unfold P; omega⟩
  let d := Nat.find hp
  have hdk : d ≤ k := Nat.find_min' hp (show P k by unfold P; omega)
  obtain ⟨hd, hlow⟩ : 3 ≤ d ∧ N/d + N/(d+1) + (k-2) ≤ n := Nat.find_spec hp
  by_cases mid : 6*n ≤ 6*(N/d + N/(d+1)) + N
  · exact ⟨d,d+1,dv _ (by omega) (by omega),dv _ (by omega) (by omega),
      by simp, hlow, mid⟩
  have eq : d = 3 := by
    by_contra hne
    have hg := gap (d := d-1) (by omega) (dv _ (by omega) (by omega))
      (dv _ (by omega) (by omega))
    rw [show d-1+2=d+1 by omega] at hg
    apply Nat.find_min hp (show d-1 < d by omega)
    unfold P
    rw [show d-1+1=d by omega]
    omega
  rw [eq] at mid
  have h2 := dv 2 (by decide) (by omega)
  have h3 := dv 3 (by decide) (by omega)
  have h5 := dv 5 (by decide) (by omega)
  have a := Nat.div_mul_cancel h2
  have b := Nat.div_mul_cancel h3
  have c := Nat.div_mul_cancel h5
  have f := Nat.div_mul_cancel (dv 4 (by decide) (by omega))
  by_cases last : 6*n ≤ 6*(N/2 + N/5) + N
  · exact ⟨2,5,h2,h5,by decide, by omega,last⟩
  · exact ⟨2,3,h2,h3,by decide, by omega,by omega⟩

private theorem join_pair {m N d e : ℕ} (hN : 0 < N)
    (hd : d ∣ N) (he : e ∣ N) (hc : d.Coprime e)
    (x : Fin m → ℕ) (hx : ∀ i, 0 < x i ∧ x i ∣ N) :
    ∃ y : Fin (m+2) → ℕ, (∀ i, 0 < y i) ∧
      ∑ i, y i = N/d + N/e + ∑ i, x i ∧ univ.lcm y = N := by
  let y : Fin (m+2) → ℕ := Fin.cons (N/d) (Fin.cons (N/e) x)
  have hdiv : ∀ i, y i ∣ N := by
    refine Fin.cases (Nat.div_dvd_of_dvd hd) ?_
    exact Fin.cases (Nat.div_dvd_of_dvd he) (fun i => (hx i).2)
  refine ⟨y, fun i => Nat.pos_of_dvd_of_pos (hdiv i) hN, ?_,
    Nat.dvd_antisymm (lcm_dvd (fun i _ => hdiv i)) ?_⟩
  · simp [y, Fin.sum_univ_succ, add_assoc]
  · have a : N/d ∣ univ.lcm y := dvd_lcm (f := y) (mem_univ (0 : Fin (m+2)))
    have b : N/e ∣ univ.lcm y :=
      dvd_lcm (f := y) (mem_univ (Fin.succ (0 : Fin (m+1))))
    have u : N ∣ univ.lcm y * d := by
      simpa only [Nat.div_mul_cancel hd] using Nat.mul_dvd_mul a (dvd_refl d)
    have v : N ∣ univ.lcm y * e := by
      simpa only [Nat.div_mul_cancel he] using Nat.mul_dvd_mul b (dvd_refl e)
    simpa only [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one] using Nat.dvd_gcd u v

theorem block {k n : ℕ} (hk : 7 ≤ k) (lo : 5 * k.factorial ≤ 2*n)
    (hi : n ≤ k*k.factorial) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      univ.lcm x = (k+1).factorial := by
  let N := (k+1).factorial
  obtain ⟨d,e,hd,he,hc,a,b⟩ := choose_pair (N := N) hk rfl lo hi
  let r := n - (N/d + N/e)
  have bound : r ≤ (k+1).descFactorial (k-2) := by
    have hf := Nat.factorial_mul_descFactorial (n := k+1) (k := k-2) (by omega)
    rw [show k+1-(k-2) = 3 by omega, show Nat.factorial 3 = 6 by decide] at hf
    change 6 * _ = N at hf
    dsimp only [r]
    omega
  obtain ⟨x,hx,hs⟩ := radix (k+1) (k-2) r (by omega) (by omega) (by unfold r; omega) bound
  obtain ⟨y,hy,hys,hL⟩ := join_pair (show 0 < N from Nat.factorial_pos _) hd he hc x hx
  rw [hs, show N/d + N/e + r = n by unfold r; omega] at hys
  have res : ∃ y : Fin (k-2+2) → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧ univ.lcm y = N :=
    ⟨y, hy, hys, hL⟩
  rwa [show k-2+2 = k by omega] at res

end FactorialPairs

theorem OMA.solution : OMA.R_oeis_a392684_R1_H2_R1.H1 := by
  intro k hk n _ lo hi _
  obtain ⟨x,hx,hs,hL⟩ := FactorialPairs.block hk (FactorialPairs.start_bound hk lo) hi
  refine ⟨x,hx,hs,2,by decide,hL.trans ?_⟩
  simpa only [Nat.factorial_one, one_mul, Nat.add_comm 1 k, Nat.ascFactorial_eq_prod_range]
    using (Nat.factorial_mul_ascFactorial 1 k).symm
