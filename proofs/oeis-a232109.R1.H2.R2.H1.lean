import OMAReductions.R_oeis_a232109_R1_H2_R2
namespace PrimeShift
open Finset ArithmeticFunction

private theorem residue_iff {n p d : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    1 ≡ (p-2)^2+8*n [MOD 8*d] ↔ d ∣ n+(p-1)*(p-3)/8 := by
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two h2
  have hj' : 0 < j := by have := hp.two_le; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
  have h3 : p-3=2*k := by omega
  have h1 : p-1=2*(k+1) := by omega
  have h2' : p-2=2*k+1 := by omega
  have hdiv : 2 ∣ k*(k+1) := Nat.even_mul_succ_self k |>.two_dvd
  have hd := Nat.div_mul_cancel hdiv
  have he : (p-1)*(p-3)=4*(k*(k+1)) := by rw [h1,h3]; ring
  have ha : (p-2)^2+8*n = 8*(n+(p-1)*(p-3)/8)+1 := by
    rw [h2',he]; have hr : (2*k+1)^2=4*(k*(k+1))+1 := by ring
    rw [hr]; omega
  rw [ha,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel]
  exact Nat.mul_dvd_mul_iff_left (by decide)

private theorem primality {n p : ℕ} (hn : 1000 < n) (hle : p < n+5) :
    let q := n+(p-1)*(p-3)/8
    let B := Nat.sqrt (n+(n+3)*(n+1)/8)
    q.Prime ↔ (Nat.gcd (primorial B) q = 1) := by
  intro q B
  have hu : q ≤ n+(n+3)*(n+1)/8 := by
    apply Nat.add_le_add_left; apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsq : n+(n+3)*(n+1)/8 < n*n := by
    have he : (n+3)*(n+1)=n*n+4*n+3 := by ring
    rw [he]; have : 12*n+3 < 7*(n*n) := by nlinarith [Nat.mul_le_mul_left n (show 2 ≤ n by omega)]
    omega
  have hB : B < n := Nat.sqrt_lt'.mpr (by simpa [pow_two] using hsq)
  have hqn : n ≤ q := Nat.le_add_right _ _
  constructor
  · intro hp; exact (hp.coprime_iff_not_dvd.mpr (fun h => (hp.dvd_primorial_iff.mp h).not_gt (by omega))).symm
  · intro hc; by_contra hf
    have hq : q ≠ 1 := by omega
    have hp := Nat.minFac_prime hq
    have hb := Nat.minFac_sq_le_self (n := q) (by omega) hf
    have hb' : q.minFac ≤ B := Nat.le_sqrt'.mpr (hb.trans hu)
    have h := Nat.dvd_gcd (hp.dvd_primorial_iff.mpr hb') (Nat.minFac_dvd q)
    rw [hc] at h; exact hp.not_dvd_one h

private theorem indicator (D q : ℕ) (hD : D ≠ 0) :
    (∑ d ∈ D.divisors, if d ∣ q then moebius d else 0) = if D.gcd q = 1 then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hh : D.divisors.filter (fun d => d ∣ q) = (D.gcd q).divisors := by
    ext; simp [Nat.mem_divisors,hD,Nat.gcd_ne_zero_left hD,Nat.dvd_gcd_iff]
  rw [hh,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]

/-- Exact count of bounded prime witnesses as a signed sum of prime counts
in quadratic residue classes. The divisor weight is the Möbius function. -/
theorem sieve_count (n : ℕ) (hn : 1000 < n) :
    let P := (Finset.Ico 3 (n+5)).filter Nat.Prime
    let D := primorial (Nat.sqrt (n+(n+3)*(n+1)/8))
    ((P.filter (fun p => (n+(p-1)*(p-3)/8).Prime)).card : ℤ) =
      ∑ d ∈ D.divisors, moebius d * ((P.filter (fun p => 1 ≡ (p-2)^2+8*n [MOD 8*d])).card : ℤ) := by
  intro P D
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp',hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨h3,hu⟩ := Finset.mem_Ico.mp hp'
  simp_rw [residue_iff hpr (by omega),mul_ite,mul_one,mul_zero]
  have he : (n+(p-1)*(p-3)/8).Prime ↔ D.gcd (n+(p-1)*(p-3)/8) = 1 := primality hn hu
  simp only [indicator D _ (primorial_ne_zero _),he]

end PrimeShift
theorem OMA.solution : OMA.R_oeis_a232109_R1_H2_R2.H1 := PrimeShift.sieve_count
