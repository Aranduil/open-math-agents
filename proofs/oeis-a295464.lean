import OMAStatements.S_oeis_a295464
import Mathlib

/-!
Proof of Peter Bala's fractional-index integrality conjecture for OEIS A295464.

Method. For even n the quantity is the integral factorial ratio a(n/2). For odd n, Legendre's
duplication formula, in the form Gamma(t/2 + 1) = t! Gamma(1/2) / (2^t (t div 2)!) for odd t,
turns every half-integer factorial into integer ones; the factors Gamma(1/2) cancel and what is
left is 2^E times a ratio of factorials of k*n/2 (natural division). Its integrality follows from
Legendre's formula once the Landau step-function inequality
  sum over the denominator of floor(k*n/Q) <= sum over the numerator of floor(k*n/Q)
holds for every Q; reducing n modulo Q puts this on a finite grid that the kernel checks by
`decide`.

Attribution. The original factorial valuation argument, the quotient and grid lemmas,
and the half-integer formula are adapted
from the-omega-institute/trureturing, file
D5/S3/Arith/FactorialRatio/OeisA347854BalaHalfIndexIntegral.lean (commit
ff444aeb6b57ff09b8e46cfa5b8e62baf80d7efa), Copyright the-omega-institute contributors, used under the Apache License,
Version 2.0. This revision reduces the scaled argument modulo the common denominator.
-/

namespace A295464P

open OMA.S_oeis_a295464

lemma prod_ne (L : List ℕ) : (L.map Nat.factorial).prod ≠ 0 := by
  simp [Nat.factorial_ne_zero]

lemma byFloor (A B : List ℕ)
    (h : ∀ q : ℕ, 0 < q →
      (B.map (fun n => n / q)).sum ≤ (A.map (fun n => n / q)).sum) :
    (B.map Nat.factorial).prod ∣ (A.map Nat.factorial).prod := by
  apply (Nat.factorization_prime_le_iff_dvd (prod_ne B) (prod_ne A)).mp
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  let b := A.sum+B.sum+1
  have val (C : List ℕ) (hC : C.sum < b) :
      padicValNat p (C.map Nat.factorial).prod =
        ∑ j ∈ Finset.Ico 1 b, (C.map fun c => c / p^j).sum := by
    induction C with
    | nil => simp
    | cons c C ih =>
      simp only [List.sum_cons] at hC
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      rw [padicValNat.mul (Nat.factorial_ne_zero c) (prod_ne C),
        padicValNat_factorial ((Nat.log_le_self p c).trans_lt (show c < b by omega)),
        ih (by omega),Finset.sum_add_distrib]
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,
    val B (by unfold b;omega),val A (by unfold b;omega)]
  exact Finset.sum_le_sum fun j _ => h _ (pow_pos hp.pos j)

lemma quotZ {A B : ℕ} (h : B ∣ A) (hB : B ≠ 0) :
    ∃ z : ℤ, (z : ℝ) = (A : ℝ) / (B : ℝ) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ), ?_⟩
  rw [hk]
  push_cast
  field_simp

lemma grid_floor (L c d r q : ℕ) (hd : 0 < d) (hcd : L = c*d) :
    c*r/q = (L*r/q)/d := by
  rw [Nat.div_div_eq_div_mul, hcd,
    show c*d*r = d*(c*r) by ring,
    show q*d = d*q by ring, Nat.mul_div_mul_left _ _ hd]

lemma grid_landau (L : ℕ) (hL : 0 < L) (cs ds : List ℕ) (hc : ∀ c ∈ cs ++ ds, c ∣ L)
    (hs : ds.sum ≤ cs.sum)
    (hg : ∀ v < L, (ds.map (fun d => v / (L / d))).sum ≤ (cs.map (fun c => v / (L / c))).sum)
    (n Q : ℕ) (hQ : 0 < Q) :
    (ds.map (fun d => d * n / Q)).sum ≤ (cs.map (fun c => c * n / Q)).sum := by
  have splitSum (C : List ℕ) (h : ∀ c ∈ C, c ∣ L) :
      (C.map fun c => c*n/Q).sum =
        (C.map fun c => L*n/Q%L/(L/c)).sum + C.sum*(L*n/Q/L) := by
    induction C with
    | nil => simp
    | cons c C ih =>
      have d := h c (by simp)
      have a := Nat.div_pos (Nat.le_of_dvd hL d) (Nat.pos_of_dvd_of_pos d hL)
      have f (j) : j/(L/c) = j%L/(L/c) + c*(j/L) := by
        rw [← Nat.add_mul_div_left _ _ a,←mul_assoc,Nat.div_mul_cancel d,Nat.mod_add_div]
      simp only [List.map_cons,List.sum_cons]
      rw [grid_floor L c _ n Q a (Nat.mul_div_cancel' d).symm, f,
        ih (fun k hk => h k (by simp [hk]))]; ring
  rw [splitSum ds (fun _ h => hc _ (List.mem_append_right _ h)),
    splitSum cs (fun _ h => hc _ (List.mem_append_left _ h))]
  exact Nat.add_le_add (hg _ (Nat.mod_lt _ hL)) (Nat.mul_le_mul_right _ hs)

lemma half_dvd (L : ℕ) (hL : 0 < L) (cs ds : List ℕ) (hc : ∀ c ∈ cs ++ ds, c ∣ L)
    (hs : ds.sum ≤ cs.sum)
    (hg : ∀ v < L, (ds.map (fun d => v / (L / d))).sum ≤ (cs.map (fun c => v / (L / c))).sum)
    (n : ℕ) :
    ((ds.map (fun k => k * n / 2)).map Nat.factorial).prod ∣
      ((cs.map (fun k => k * n / 2)).map Nat.factorial).prod := by
  apply byFloor
  intro q hq
  simp only [List.map_map, Function.comp_def, Nat.div_div_eq_div_mul]
  exact grid_landau L hL cs ds hc hs hg n (2 * q) (by omega)

lemma ffact_nat (n : ℕ) : ffact (n : ℝ) = (n.factorial : ℝ) := by
  simp [ffact, Real.Gamma_nat_eq_factorial]

lemma even (t : ℕ) (ht : t % 2 = 0) : ffact ((t : ℝ) / 2) = ((t / 2).factorial : ℝ) := by
  have he : (t : ℝ) / 2 = ((t / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero ht) (by norm_num)]; norm_num
  rw [he, ffact_nat]

lemma odd (t : ℕ) (ht : t % 2 = 1) :
    ffact ((t : ℝ) / 2) = (t.factorial : ℝ) * Real.Gamma (1/2) / (2^t * ((t/2).factorial : ℝ)) := by
  obtain ⟨h, rfl⟩ : ∃ h, t = 2*h+1 := ⟨t/2, by omega⟩
  rw [show (2*h+1)/2 = h by omega]
  rw [ffact, show ((2 * h + 1 : ℕ) : ℝ) / 2 + 1 = (h : ℝ) + 1 + 1/2 by push_cast; ring,
    Real.Gamma_nat_add_one_add_half, Real.Gamma_one_half_eq,
    Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  push_cast
  rw [show 2*h+1 = h+h+1 by omega]
  simp only [pow_add, pow_one]
  field_simp


set_option maxRecDepth 20000 in
lemma half_case : ∀ n : ℕ, ∃ z : ℤ, ffact (15 * (n : ℝ)) * ffact (5 * (n : ℝ) / 2) * ffact (3 * (n : ℝ) / 2) / (ffact (15 * (n : ℝ) / 2) * ffact (5 * (n : ℝ)) * ffact (7 * (n : ℝ) / 2) * ffact (3 * (n : ℝ))) = z := by
  intro n
  simp only [← Nat.cast_ofNat (R := ℝ),← Nat.cast_mul,ffact_nat]
  simp only [Nat.cast_ofNat]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · -- n even: the integral factorial ratio at n / 2
    rw [even (5 * n) (by omega), even (3 * n) (by omega), even (15 * n) (by omega), even (7 * n) (by omega)]
    have hd := half_dvd 210 (by decide) [30, 5, 3] [15, 10, 7, 6] (by decide) (by decide) (by decide) n
    simp [show 6 * n / 2 = 3 * n by omega, show 10 * n / 2 = 5 * n by omega, show 30 * n / 2 = 15 * n by omega] at hd
    obtain ⟨z, hz⟩ := quotZ hd (by positivity)
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    field_simp
  · -- n odd: Legendre duplication turns each half-integer factorial into integer ones
    rw [odd (5 * n) (by omega), odd (3 * n) (by omega), odd (15 * n) (by omega), odd (7 * n) (by omega)]
    have hd := half_dvd 210 (by decide) [30, 10, 6, 15, 7] [5, 3, 30, 10, 14, 6] (by decide) (by decide) (by decide) n
    simp [show 6 * n / 2 = 3 * n by omega, show 10 * n / 2 = 5 * n by omega, show 14 * n / 2 = 7 * n by omega, show 30 * n / 2 = 15 * n by omega] at hd
    obtain ⟨z, hz⟩ := quotZ hd (by positivity)
    refine ⟨2 ^ (14 * n) * z, ?_⟩
    push_cast
    rw [hz]
    push_cast
    have hG : Real.Gamma (1/2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp
    ring

end A295464P

theorem OMA.solution : type_of% @OMA.S_oeis_a295464.main := A295464P.half_case
