import OMAReductions.R_oeis_a261306_R1_H2_R1
import Mathlib

-- Reduction oeis-a261306.R1.H2.R1.H2.R1 of step oeis-a261306.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

open OMA.S_oeis_a261306

namespace OMA.R_oeis_a261306_R1_H2_R1_H2_R1

/- For a zero z we only inspect z < i ≤ 15*z/4 with a i > z/2.
   The two estimates concern disjoint sizes of the gcd. The first
   counts drops in (11, sqrt z]. The second sums those above sqrt z. -/
open Finset

def H1 : Prop :=
  ∀ z : ℕ, 18718671446 ≤ z → a z = 0 →
    ((Ico (z+1) (15*z/4+1)).filter fun i =>
      z < 2*a i ∧ 11 < Nat.gcd (a i) (6*i+5) ∧ Nat.gcd (a i) (6*i+5) ≤ z.sqrt).card ≤ z.sqrt

def H2 : Prop :=
  ∀ z : ℕ, 18718671446 ≤ z → a z = 0 →
    2 * (∑ i ∈ Ico (z+1) (15*z/4+1) with z < 2*a i ∧ z.sqrt < Nat.gcd (a i) (6*i+5),
        Nat.gcd (a i) (6*i+5)) ≤ 3*z

/- The invariant 6*(k+a k)+5 on runs of unit drops also occurs in
   M. F. Hasler, Rowland-Cloitre type prime generating sequences,
   OEIS Wiki, Proposition 1. We track remainders for every divisor. -/

lemma pos_step (k : ℕ) (hk : 0 < k) (ha : 0 < a k) :
    a (k+1) + Nat.gcd (a k) (6*k+5) = a k := by
  have hle := Nat.gcd_le_left (6*k+5) ha
  rw [a, if_neg (by omega)]
  omega

lemma reset_step (k : ℕ) (hk : 0 < k) (ha : a k = 0) :
    a (k+1) = 6*k+5 := by
  rw [a, if_neg (by omega), ha, Nat.gcd_zero_left]
  omega

lemma gcd_target (k : ℕ) :
    Nat.gcd (a k) (6*k+5) = Nat.gcd (a k) (6*(k+a k)+5) := by
  rw [show 6*(k+a k)+5 = (6*k+5) + 6*a k by ring, Nat.gcd_add_mul_right_right]

lemma prime_run (k m : ℕ) (hk : 0 < k) (hkm : k ≤ m)
    (hp : (6*(k+a k)+5).Prime)
    (ha : ∀ i, k ≤ i → i < m → i < k+a k ∨ 0 < a i) :
    m + a m = k + a k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have he := ih (fun j hj hji => ha j hj (by omega))
    have hx : 0 < a i := by
      have := ha i hi (by omega)
      omega
    have hco : Nat.Coprime (6*(i+a i)+5) (a i) := by
      rw [he]
      exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hx hd; omega)
    have hg : Nat.gcd (a i) (6*i+5) = 1 := by
      rw [gcd_target]
      exact hco.symm
    have ht := pos_step i (by omega) hx
    omega

lemma prime_to_zero (k n : ℕ) (hk : 0 < k) (hkn : k ≤ n) (hn : a n = 0)
    (ha : ∀ i, k ≤ i → i < n → 0 < a i)
    (hp : (6*(k+a k)+5).Prime) : (6*n+5).Prime := by
  have he := prime_run k n hk hkn hp (fun i hi hin => Or.inr (ha i hi hin))
  rwa [← he, hn, Nat.add_zero] at hp

/- A certificate computes only the prefix ending just after the last
   nonunit drop. Primality forces the rest of the countdown. -/

lemma certified_prefix (z t : ℕ) (hz : 0 < z) (hzero : a z = 0) :
    let p := ((fun p : ℕ × ℕ => (p.1+1, p.2 - Nat.gcd p.2 (6*p.1+5)))^[t]) (z+1,6*z+5)
    0 < p.2 → a p.1 = p.2 ∧ ∀ i, z < i → i ≤ p.1 → 0 < a i := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply]
    intro hp
    have hr := reset_step z hz hzero
    refine ⟨hr, ?_⟩
    intro i hi hi'
    rw [show i = z+1 by omega, hr]
    omega
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    let p := ((fun p : ℕ × ℕ => (p.1+1, p.2 - Nat.gcd p.2 (6*p.1+5)))^[t]) (z+1,6*z+5)
    change 0 < p.2 - Nat.gcd p.2 (6*p.1+5) →
      a (p.1+1) = p.2 - Nat.gcd p.2 (6*p.1+5) ∧
      ∀ i, z < i → i ≤ p.1+1 → 0 < a i
    intro h
    have hp : 0 < p.2 := by omega
    obtain ⟨hs, hpast⟩ := ih hp
    change a p.1 = p.2 at hs
    have hv : 0 < p.1 := by
      by_contra! hh
      have he : p.1 = 0 := by omega
      rw [he, a] at hs
      rw [← hs, Nat.gcd_one_left] at h
      omega
    have hr := pos_step p.1 hv (by omega)
    rw [hs] at hr
    refine ⟨by omega, ?_⟩
    intro i hi hi'
    by_cases hle : i ≤ p.1
    · exact hpast i hi hle
    rw [show i = p.1+1 by omega]
    omega

lemma certified_gap (z t n : ℕ) (hz : 0 < z) (hzero : a z = 0) (hlt : z+1+t < n)
    (hc : ((fun p : ℕ × ℕ => (p.1+1, p.2 - Nat.gcd p.2 (6*p.1+5)))^[t]) (z+1,6*z+5)
      = (z+1+t,n-(z+1+t))) (hp : (6*n+5).Prime) :
    a n = 0 ∧ (∀ i, z < i → i < n → 0 < a i) := by
  have hi := certified_prefix z t hz hzero
  rw [hc] at hi
  let k := z+1+t
  obtain ⟨hs, hh⟩ := hi (show 0 < n - k by omega)
  change a k = n-k at hs
  have he : k+a k = n := by omega
  have hrun : ∀ i, k ≤ i → i ≤ n → i+a i = n := by
    intro i hi hin
    refine (prime_run k i (by omega) hi (by rwa [he]) ?_).trans he
    intro j _ hj
    exact Or.inl (by omega)
  refine ⟨by have := hrun n (by omega) le_rfl; omega, ?_⟩
  intro i hzi hin
  by_cases hik : i ≤ k
  · exact hh i hzi hik
  have := hrun i (by omega) (by omega)
  omega

/- Lucas certificates for the larger candidate primes and their factors. -/

set_option maxHeartbeats 1500000 in
lemma prime46777229 : Nat.Prime 46777229 := by
  apply lucas_primality _ 2
  · norm_num
    reduce_mod_char
  intro q hq hd
  rw [show 46777229-1 = (2*2)*(41*(285227)) by norm_num] at hd
  simp only [hq.dvd_mul, or_self,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 41 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 285227 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl
  all_goals
    norm_num
    reduce_mod_char
    decide

set_option maxHeartbeats 1500000 in
lemma prime327440609 : Nat.Prime 327440609 := by
  apply lucas_primality _ 3
  · norm_num
    reduce_mod_char
  intro q hq hd
  rw [show 327440609-1 = (2*2*2*2*2)*(11*(930229)) by norm_num] at hd
  simp only [hq.dvd_mul, or_self,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 930229 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl
  all_goals
    norm_num
    reduce_mod_char
    decide

set_option maxHeartbeats 1500000 in
lemma prime2292083093 : Nat.Prime 2292083093 := by
  apply lucas_primality _ 2
  · norm_num
    reduce_mod_char
  intro q hq hd
  rw [show 2292083093-1 = (2*2)*(13*(29*((101*101)*(149)))) by norm_num] at hd
  simp only [hq.dvd_mul, or_self,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 13 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 29 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 101 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 149 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    norm_num
    reduce_mod_char
    decide

set_option maxHeartbeats 1500000 in
lemma prime501392993 : Nat.Prime 501392993 := by
  apply lucas_primality _ 3
  · norm_num
    reduce_mod_char
  intro q hq hd
  rw [show 501392993-1 = (2*2*2*2*2)*(47*(389*(857))) by norm_num] at hd
  simp only [hq.dvd_mul, or_self,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 47 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 389 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 857 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    norm_num
    reduce_mod_char
    decide

set_option maxHeartbeats 1500000 in
lemma prime16044575777 : Nat.Prime 16044575777 := by
  apply lucas_primality _ 3
  · norm_num
    reduce_mod_char
  intro q hq hd
  rw [show 16044575777-1 = (2*2*2*2*2)*(501392993) by norm_num] at hd
  simp only [hq.dvd_mul, or_self,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq prime501392993] at hd
  rcases hd with rfl | rfl
  all_goals
    norm_num
    reduce_mod_char
    decide

set_option maxHeartbeats 1500000 in
lemma prime17884081 : Nat.Prime 17884081 := by
  apply lucas_primality _ 7
  · norm_num
    reduce_mod_char
  intro q hq hd
  rw [show 17884081-1 = (2*2*2*2)*((3*3)*(5*(59*(421)))) by norm_num] at hd
  simp only [hq.dvd_mul, or_self,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 59 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 421 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    norm_num
    reduce_mod_char
    decide

set_option maxHeartbeats 1500000 in
lemma prime112312028681 : Nat.Prime 112312028681 := by
  apply lucas_primality _ 3
  · norm_num
    reduce_mod_char
  intro q hq hd
  rw [show 112312028681-1 = (2*2*2)*(5*(157*(17884081))) by norm_num] at hd
  simp only [hq.dvd_mul, or_self,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 157 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq prime17884081] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    norm_num
    reduce_mod_char
    decide

lemma extend_checked (z t n : ℕ) (hz : 0 < z)
    (h : a z = 0 ∧ ∀ i, 3002 ≤ i → i ≤ z → a i = 0 → (6*i+5).Prime)
    (hlt : z+1+t < n)
    (hc : ((fun p : ℕ × ℕ => (p.1+1, p.2 - Nat.gcd p.2 (6*p.1+5)))^[t]) (z+1,6*z+5)
      = (z+1+t,n-(z+1+t))) (hp : (6*n+5).Prime) :
    a n = 0 ∧ ∀ i, 3002 ≤ i → i ≤ n → a i = 0 → (6*i+5).Prime := by
  obtain ⟨hn, hgap⟩ := certified_gap z t n hz h.1 hlt hc hp
  refine ⟨hn, ?_⟩
  intro i hi hin hi0
  rcases le_or_gt i z with hle | hgt
  · exact h.2 i hi hle hi0
  rcases hin.eq_or_lt with rfl | hlt'
  · exact hp
  have := hgap i hgt hlt'
  omega

set_option maxHeartbeats 2000000 in
lemma checked_initial :
    a 18718671446 = 0 ∧ ∀ i, 3002 ≤ i → i ≤ 18718671446 → a i = 0 → (6*i+5).Prime := by
  have s0 : a 2 = 0 ∧ ∀ i, 3002 ≤ i → i ≤ 2 → a i = 0 → (6*i+5).Prime :=
    ⟨by decide +kernel, by intro i hi h; omega⟩
  have s1 := extend_checked 2 3 16 (by decide) s0 (by decide)
    (by decide +kernel) (by norm_num)
  have s2 := extend_checked 16 20 76 (by decide) s1 (by decide)
    (by decide +kernel) (by norm_num)
  have s3 := extend_checked 76 38 466 (by decide) s2 (by decide)
    (by decide +kernel) (by norm_num)
  have s4 := extend_checked 466 8 3258 (by decide) s3 (by decide)
    (by decide +kernel) (by norm_num)
  have s5 := extend_checked 3258 11 22774 (by decide) s4 (by decide)
    (by decide +kernel) (by norm_num)
  have s6 := extend_checked 22774 81 159306 (by decide) s5 (by decide)
    (by decide +kernel) (by norm_num)
  have s7 := extend_checked 159306 201 1114124 (by decide) s6 (by decide)
    (by decide +kernel) (by norm_num)
  have s8 := extend_checked 1114124 1908 7796204 (by decide) s7 (by decide)
    (by decide +kernel) prime46777229
  have s9 := extend_checked 7796204 0 54573434 (by decide) s8 (by decide)
    (by decide +kernel) prime327440609
  have s10 := extend_checked 54573434 34 382013848 (by decide) s9 (by decide)
    (by decide +kernel) prime2292083093
  have s11 := extend_checked 382013848 415 2674095962 (by decide) s10 (by decide)
    (by decide +kernel) prime16044575777
  have s12 := extend_checked 2674095962 123 18718671446 (by decide) s11 (by decide)
    (by decide +kernel) prime112312028681
  exact s12

/- Starting at a zero z, let M be the sum of nonunit drops so far.
   Every divisor d > 1 of the current candidate satisfies
   k + a k % d ≤ z + M + d. At a unit drop the left side is unchanged.
   At a larger drop g, use the bound for g before the drop to
   restart the inequality for all divisors of the new candidate. -/

lemma unit_remainder {b d : ℕ} (hd : 1 < d) (hn : ¬ d ∣ b+1) :
    (b+1)%d = b%d + 1 := by
  have he : (b+1)%d = (b%d + 1)%d := (Nat.mod_add_mod b d 1).symm
  rw [he]
  apply Nat.mod_eq_of_lt
  have hr := Nat.mod_lt b (show 0 < d by omega)
  by_contra! hh
  have hm : b%d + 1 = d := by omega
  apply hn
  exact Nat.dvd_of_mod_eq_zero (by rw [he, hm, Nat.mod_self])

lemma push_bound (k z M : ℕ) (hk : 0 < k) (ha : 0 < a k)
    (h : ∀ d : ℕ, 1 < d → d ∣ 6*(k+a k)+5 → k + a k % d ≤ z + M + d) :
    ∀ d : ℕ, 1 < d → d ∣ 6*(k+1+a (k+1))+5 →
      k+1 + a (k+1) % d ≤ z + (M + (if 1 < Nat.gcd (a k) (6*k+5) then Nat.gcd (a k) (6*k+5) else 0)) + d := by
  have ht := pos_step k hk ha
  have hg := Nat.gcd_pos_of_pos_right (a k) (show 0 < 6*k+5 by omega)
  intro d hd hdv
  split
  next hbig =>
    have hdiv : Nat.gcd (a k) (6*k+5) ∣ 6*(k+a k)+5 := by
      rw [gcd_target]
      exact Nat.gcd_dvd_right _ _
    have hl := h _ hbig hdiv
    have hr := Nat.mod_lt (a (k+1)) (show 0 < d by omega)
    omega
  next hs =>
    have hg1 : Nat.gcd (a k) (6*k+5) = 1 := by omega
    rw [show k+1+a (k+1) = k+a k by omega] at hdv
    have hn : ¬ d ∣ a k := by
      intro hx
      have hy := Nat.dvd_gcd hx hdv
      rw [← gcd_target, hg1] at hy
      exact (not_le.mpr hd) (Nat.le_of_dvd Nat.one_pos hy)
    have hl := h d hd hdv
    have he : a k = a (k+1) + 1 := by omega
    rw [he] at hl hn
    rw [unit_remainder hd hn] at hl
    omega

lemma run_bounds (z k : ℕ) (hz : 0 < z) (hzero : a z = 0) (hk : z+1 ≤ k)
    (hpos : ∀ i, z < i → i < k → 0 < a i)
    (w : ℕ → ℕ) (hw : ∀ i, w i = if 1 < Nat.gcd (a i) (6*i+5) then Nat.gcd (a i) (6*i+5) else 0) :
    k + a k ≤ 7*z+6 ∧
    7*z+6 ≤ k + a k + ∑ i ∈ Ico (z+1) k, w i ∧
    ∀ d : ℕ, 1 < d → d ∣ 6*(k+a k)+5 →
      k + a k % d ≤ z + (∑ i ∈ Ico (z+1) k, w i) + d := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [reset_step z hz hzero, Ico_self, sum_empty]
    refine ⟨by omega, by omega, ?_⟩
    intro d hd _
    have hr := Nat.mod_lt (6*z+5) (show 0 < d by omega)
    omega
  | succ k hk ih =>
    have ha := hpos k hk (by omega)
    obtain ⟨hu, hl, hr⟩ := ih (fun i hi hi' => hpos i hi (by omega))
    have ht := pos_step k (by omega) ha
    have hg := Nat.gcd_pos_of_pos_right (a k) (show 0 < 6*k+5 by omega)
    rw [sum_Ico_succ_top hk, hw k]
    refine ⟨by omega, ?_, push_bound k z _ (by omega) ha hr⟩
    split <;> omega

lemma prime_at_cut {z b M : ℕ} (hz : 3000 ≤ z) (hM : 8*M ≤ 21*z)
    (hu : 15*z/4+1+b ≤ 7*z+6)
    (hr : ∀ d : ℕ, 1 < d → d ∣ 6*(15*z/4+1+b)+5 → 15*z/4+1 + b%d ≤ z+M+d) :
    (6*(15*z/4+1+b)+5).Prime := by
  let N := 6*(15*z/4+1+b)+5
  change N.Prime
  have hN : 1 < N ∧ N ≤ 42*z+41 := by unfold N; omega
  by_contra hn
  have ht := Nat.minFac_sq_le_self (show 0 < N by omega) hn
  have hd := hr N.minFac (Nat.minFac_prime (by omega : N ≠ 1)).two_le (Nat.minFac_dvd N)
  have hb : z < 8*N.minFac := by omega
  nlinarith

/- The only possible drops strictly between 1 and 13 are 5, 7 and 11.
   For these drops the candidate changes by -24, -36 and -60.
   Bound their total cost between larger drops by a function of the
   candidate modulo 5*7*11. The finite check verifies all inequalities,
   so no bound on the number of successive drops is assumed. -/

lemma small_potential :
    ∃ f : ℕ → ℕ, (∀ n, f n ≤ 28) ∧
      ∀ n m d : ℕ, n = m + 6*(d-1) → d ∣ n →
        (d = 5 ∨ d = 7 ∨ d = 11) → d + f m ≤ f n := by
  let step := fun (g : ℕ → ℕ) (i : ℕ) =>
    max (if i % 5 = 0 then 5 + g ((i+361)%385) else 0)
      (max (if i % 7 = 0 then 7 + g ((i+349)%385) else 0)
        (if i % 11 = 0 then 11 + g ((i+325)%385) else 0))
  let F := (step^[4]) (fun _ => 0)
  let P := fun i : ℕ => F i ≤ 28 ∧
    (i%5 = 0 → 5 + F ((i+361)%385) ≤ F i) ∧
    (i%7 = 0 → 7 + F ((i+349)%385) ≤ F i) ∧
    (i%11 = 0 → 11 + F ((i+325)%385) ≤ F i)
  have hc : (List.range 385).all (fun i => decide (P i)) = true := by
    decide +kernel
  have hv (n : ℕ) : P (n%385) := by
    exact of_decide_eq_true (List.all_eq_true.mp hc _ (List.mem_range.mpr (Nat.mod_lt n (by decide))))
  refine ⟨fun n => F (n%385), fun n => (hv n).1, ?_⟩
  intro n m d he hd hs
  rcases hs with rfl | rfl | rfl
  · have h := (hv n).2.1 (by omega)
    rwa [show (n%385+361)%385 = m%385 by omega] at h
  · have h := (hv n).2.2.1 (by omega)
    rwa [show (n%385+349)%385 = m%385 by omega] at h
  · have h := (hv n).2.2.2 (by omega)
    rwa [show (n%385+325)%385 = m%385 by omega] at h

lemma charge_bound (z k : ℕ) (hk : z+1 ≤ k)
    (hpos : ∀ i, z < i → i < k → 0 < a i) (w c : ℕ → ℕ)
    (hw : ∀ i, w i = if 1 < Nat.gcd (a i) (6*i+5) then Nat.gcd (a i) (6*i+5) else 0)
    (hc : ∀ i, c i = if 11 < Nat.gcd (a i) (6*i+5) then Nat.gcd (a i) (6*i+5) + 28 else 0) :
    (∑ i ∈ Ico (z+1) k, w i) ≤ 28 + ∑ i ∈ Ico (z+1) k, c i := by
  obtain ⟨f, hb, hf⟩ := small_potential
  suffices ∀ j : ℕ, z+1 ≤ j → j ≤ k →
      (∑ i ∈ Ico (z+1) j, w i) + f (6*(j+a j)+5) ≤ 28 + ∑ i ∈ Ico (z+1) j, c i by
    exact (Nat.le_add_right _ _).trans (this k hk le_rfl)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    rw [Ico_self, sum_empty, sum_empty, zero_add, add_zero]
    apply hb
  | succ j hj ih =>
    intro hjk
    have hpre := ih (by omega)
    have ht := pos_step j (by omega) (hpos j hj (by omega))
    let d := Nat.gcd (a j) (6*j+5)
    have he : 6*(j+a j)+5 = 6*(j+1+a (j+1))+5 + 6*(d-1) := by
      have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
      unfold d at *
      omega
    rw [sum_Ico_succ_top hj, sum_Ico_succ_top hj, hw, hc]
    by_cases hbig : 11 < d
    · rw [if_pos (show 1 < d by omega), if_pos hbig]
      have := hb (6*(j+1+a (j+1))+5)
      omega
    rw [if_neg hbig]
    by_cases hsmall : 1 < d
    · rw [if_pos hsmall]
      have hdv : d ∣ 6*(j+a j)+5 := by
        unfold d
        rw [gcd_target]
        exact Nat.gcd_dvd_right _ _
      have hy : d ∣ 6*j+5 := Nat.gcd_dvd_right _ _
      have hs : d = 5 ∨ d = 7 ∨ d = 11 := by
        interval_cases d <;> omega
      have := hf _ _ _ he hdv hs
      omega
    rw [if_neg hsmall]
    rw [show 6*(j+a j)+5 = 6*(j+1+a (j+1))+5 by omega] at hpre
    omega

/- Allow 28 extra for each drop above 11 and another 28 initially.
   Since sqrt z ≥ 896, the cost of this allowance is at most 1/32
   of the respective upper bounds, plus the initial 28. Hence 8*M ≤ 21*z.
   This keeps a i above z/2 through the cutoff and rules out any
   divisor between 2 and z/8 at the cutoff. -/

lemma mass_bound (z k : ℕ) (hz : 18718671446 ≤ z) (hzero : a z = 0)
    (hl : z < k) (hk : k ≤ 15*z/4+1)
    (hpos : ∀ i, z < i → i < k → z < 2*a i)
    (w : ℕ → ℕ) (hw : ∀ i, w i = if 1 < Nat.gcd (a i) (6*i+5) then Nat.gcd (a i) (6*i+5) else 0)
    (h1 : H1) (h2 : H2) : 8 * (∑ i ∈ Ico (z+1) k, w i) ≤ 21*z := by
  let g := fun i : ℕ => Nat.gcd (a i) (6*i+5)
  let I := Ico (z+1) (15*z/4+1)
  let A := fun i => z < 2*a i ∧ 11 < g i ∧ g i ≤ z.sqrt
  let B := fun i => z < 2*a i ∧ z.sqrt < g i
  let c := fun i => if 11 < g i then g i + 28 else 0
  have hroot : 896 ≤ z.sqrt := by
    by_contra! h
    have := (Nat.lt_succ_sqrt z).trans_le (Nat.mul_le_mul h h)
    omega
  have hc : (I.filter A).card ≤ z.sqrt := h1 z hz hzero
  have hs : 32 * (∑ i ∈ I.filter A, (g i + 28)) ≤ 33*z := by
    have hh := sum_le_card_nsmul (I.filter A) (fun i => g i + 28) (z.sqrt+28)
      (fun i hi => Nat.add_le_add_right (mem_filter.mp hi).2.2.2 _)
    rw [smul_eq_mul] at hh
    have ha := hh.trans (Nat.mul_le_mul_right _ hc)
    nlinarith [Nat.sqrt_le z]
  have hb : 2 * (∑ i ∈ I.filter B, g i) ≤ 3*z := h2 z hz hzero
  have hb' : 32 * (∑ i ∈ I.filter B, (g i + 28)) ≤ 33 * (∑ i ∈ I.filter B, g i) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    have : z.sqrt < g i := (mem_filter.mp hi).2.2
    omega
  have hm : (∑ i ∈ Ico (z+1) k, c i) ≤
      (∑ i ∈ I.filter A, (g i + 28)) + ∑ i ∈ I.filter B, (g i + 28) := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply le_trans _ (sum_le_sum_of_subset (Ico_subset_Ico (le_refl (z+1)) hk))
    apply sum_le_sum
    intro i hi
    have hxi := hpos i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    unfold c
    by_cases hg : 11 < g i
    · by_cases hd : g i ≤ z.sqrt
      · have hA : A i := ⟨hxi, hg, hd⟩
        rw [if_pos hg, if_pos hA]
        omega
      · have hB : B i := ⟨hxi, by omega⟩
        rw [if_pos hg, if_pos hB]
        omega
    · rw [if_neg hg]
      exact Nat.zero_le _
  have hpos' : ∀ i, z < i → i < k → 0 < a i := by
    intro i hi hik
    have := hpos i hi hik
    omega
  have hcharge := charge_bound z k hl hpos' w c hw (fun _ => rfl)
  omega

lemma cut_reached (z n : ℕ) (hz : 18718671446 ≤ z) (hzero : a z = 0) (hzn : z < n)
    (hn : a n = 0) (ha : ∀ i, z < i → i < n → 0 < a i)
    (h1 : H1) (h2 : H2) : (6*n+5).Prime := by
  let w := fun i : ℕ => if 1 < Nat.gcd (a i) (6*i+5) then Nat.gcd (a i) (6*i+5) else 0
  have ht : ∀ k, z < k → k ≤ 15*z/4+1 → z < 2*a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk hcut
      have hhi : ∀ i, z < i → i < k → z < 2*a i :=
        fun i hi hik => ih i hik hi (by omega)
      have hm := mass_bound z k hz hzero hk hcut hhi w (fun _ => rfl) h1 h2
      have hpos : ∀ i, z < i → i < k → 0 < a i := by
        intro i hi hik
        have := hhi i hi hik
        omega
      have hl := (run_bounds z k (by omega) hzero hk hpos w (fun _ => rfl)).2.1
      omega
  have hnc : 15*z/4+1 < n := by
    by_contra! hh
    have := ht n hzn hh
    omega
  have hm := mass_bound z (15*z/4+1) hz hzero (by omega) le_rfl
    (fun i hi hik => ht i hi (by omega)) w (fun _ => rfl) h1 h2
  obtain ⟨hu, _, hr⟩ := run_bounds z (15*z/4+1) (by omega) hzero (by omega)
    (fun i hi hik => ha i hi (by omega)) w (fun _ => rfl)
  exact prime_to_zero (15*z/4+1) n (by omega) (by omega) hn
    (fun i hi hin => ha i (by omega) hin) (prime_at_cut (by omega) hm hu hr)

theorem main : H1 → H2 → OMA.R_oeis_a261306_R1_H2_R1.H2 := by
  intro h1 h2 n hn hzero hne
  obtain ⟨hb, hchecked⟩ := checked_initial
  by_cases hle : n ≤ 18718671446
  · exact hchecked n (by omega) hle hzero
  let Z := fun i : ℕ => a i = 0
  let z := Nat.findGreatest Z (n-1)
  have hz : 18718671446 ≤ z := Nat.le_findGreatest (by omega : 18718671446 ≤ n-1) (show Z _ from hb)
  have hzn : z < n := by
    have : z ≤ n-1 := Nat.findGreatest_le _
    omega
  have hz0 : a z = 0 := Nat.findGreatest_spec (P := Z) (by omega : 18718671446 ≤ n-1) hb
  have hpos : ∀ i, z < i → i < n → 0 < a i := by
    intro i hi hin
    exact Nat.pos_of_ne_zero (Nat.findGreatest_is_greatest (P := Z) hi (by omega))
  exact cut_reached z n hz hz0 hzn hzero hpos h1 h2

end OMA.R_oeis_a261306_R1_H2_R1_H2_R1
