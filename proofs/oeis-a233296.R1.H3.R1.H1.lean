import OMAReductions.R_oeis_a233296_R1_H3_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace A233296Additive

open OMA.S_oeis_a233296

private theorem nth_two : Nat.nth Nat.Prime 2 = 5 := by
  have hrank : Nat.count Nat.Prime 5 = 2 := by decide +kernel
  rw [← hrank]
  exact Nat.nth_count (by decide : Nat.Prime 5)

private theorem nth_lower (j : ℕ) (hj : 2 ≤ j) : j + 3 ≤ Nat.nth Nat.Prime j := by
  induction j, hj using Nat.le_induction with
  | base => rw [nth_two]
  | succ j _ ih =>
      have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show j < j + 1 by omega)
      change Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) at hm
      omega

private theorem prime_lower (i : ℕ) (hi : 3 ≤ i) : i + 2 ≤ prime i := by
  have h := nth_lower (i-1) (by omega)
  dsimp [prime]
  omega

private theorem witness (n i : ℕ) (hi : 3 ≤ i) (hin : i < n) (hpar : n % 2 = i % 2)
    (hp : (n-i+prime i).Prime) :
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let m := 2*t + prime (n - 2*t)
      ∀ q : ℕ, q.Prime → q^2 ≤ m → ¬ q ∣ m := by
  let t := (n-i)/2
  have ht : 2*t = n-i := by dsimp [t]; omega
  have he : n - 2*t = i := by omega
  refine ⟨t, by omega, by omega, ?_⟩
  dsimp only
  rw [he, ht]
  intro q hq hbound hd
  rcases hp.eq_one_or_self_of_dvd q hd with h1 | hself
  · exact hq.ne_one h1
  · have hlt : q < q^2 := by nlinarith [hq.two_le]
    omega

private theorem cofinal (i B : ℕ) (hi : 3 ≤ i) :
    ∃ n : ℕ, B < n ∧ i < n ∧ n % 2 = i % 2 ∧
      ¬ (n + 1).Prime ∧ (n-i+prime i).Prime := by
  let d := prime i - i - 1
  have hl := prime_lower i hi
  have hd : 0 < d := by dsimp [d]; omega
  have hsum : prime i = i + d + 1 := by dsimp [d]; omega
  have hpi : (prime i).Prime := Nat.prime_nth_prime _
  have hpiOdd := hpi.eq_two_or_odd.resolve_left (by omega : prime i ≠ 2)
  obtain ⟨q, hqd, hq⟩ := Nat.exists_infinite_primes (d + 1)
  have hcop : d.Coprime q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro h
    have := Nat.le_of_dvd hd h
    omega
  obtain ⟨p, hpB, hp, hpd⟩ := Nat.forall_exists_prime_gt_and_modEq
    (B+i+d+q+3) (q := q) (a := d) hq.ne_zero hcop
  let n := p - (d+1)
  have hpr : p = n+d+1 := by dsimp [n]; omega
  have hnB : B < n := by omega
  have hni : i < n := by omega
  have hpOdd := hp.eq_two_or_odd.resolve_left (by omega : p ≠ 2)
  have hpar : n % 2 = i % 2 := by omega
  have hn1 : q ∣ n+1 := by
    have h := (Nat.modEq_iff_dvd' (show d ≤ p by omega)).mp hpd.symm
    rwa [show p-d=n+1 by omega] at h
  have hend : ¬ (n+1).Prime := by
    intro h
    rcases h.eq_one_or_self_of_dvd q hn1 with hq1 | hqeq
    · exact hq.ne_one hq1
    · omega
  exact ⟨n, hnB, hni, hpar, hend, by rwa [show n-i+prime i=p by omega]⟩

end A233296Additive

theorem OMA.solution : OMA.R_oeis_a233296_R1_H3_R1.H1 :=
  ⟨A233296Additive.witness, A233296Additive.cofinal⟩
