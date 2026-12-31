import OMAReductions.R_oeis_a344422_R1
import Mathlib

-- Credit: @kumagi
/-!
# Divisor records require increasing prime support
Source: https://oeis.org/A344422 (Schoenfield's conjecture).

Use the palindrome consisting of D eights for D = 2^a 3^b. Each doubling
of the length contributes a coprime factor 10^d + 1. Each such factor
has b successive coprime splittings by the sum-of-cubes identity.
Consequently every record with r distinct prime divisors is smaller
than 10^(6^(3r+1)). The construction also proves infinitude of records.
The minimum-threshold and Nat.nth arguments follow the same strategy
as @neurofoo in https://github.com/lefttosolve2/open-math-agents/pull/265011.
The family of competitors and quantitative bounds are different.
-/

namespace OMA.R_oeis_a344422_R1_H1_R2
open OMA.S_oeis_a344422

/-- A family of even competitors, independently of any record assumption. -/
def H1 : Prop := ∀ a b : ℕ, ∃ k : ℕ, IsPal k ∧ Even k ∧
    k < 10^(2^a * 3^b) ∧ 2^(2+a*(b+1)) ≤ k.divisors.card

/-- It remains to dominate odd palindromes with large prime support that
already beat all the explicit divisor thresholds below them. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → IsPal m → Odd m →
    m < 10^(6^(3*m.primeFactors.card+1)) →
    (∀ a b : ℕ, 10^(2^a * 3^b) ≤ m → 2^(2+a*(b+1)) < m.divisors.card) →
    ∃ k < m, IsPal k ∧ m.divisors.card ≤ k.divisors.card

theorem two_divisors (x : ℕ) (hx : 1 < x) : 2 ≤ x.divisors.card := by
  have h : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    have h0 : x ≠ 0 := by omega
    rcases hy with rfl|rfl <;> simp [Nat.mem_divisors,h0]
  simpa [ne_of_lt hx] using Finset.card_le_card h

theorem cube_step (x : ℕ) (hx : 2 ≤ x) (h3 : x % 3 = 1) :
    (x+1).divisors.card * 2 ≤ (x^3+1).divisors.card := by
  let y := 3+(x+1)*(x-2)
  have he : x^3+1 = (x+1)*y := by
    unfold y
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [Nat.add_sub_cancel_left]
    ring
  have hc : Nat.Coprime (x+1) y := by
    unfold y
    rw [Nat.coprime_add_mul_left_right]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  rw [he,hc.card_divisors_mul]
  exact Nat.mul_le_mul_left _ (two_divisors y (by unfold y; omega))

theorem plus_factors (d b : ℕ) (hd : 0 < d) :
    2^(b+1) ≤ (10^(d*3^b)+1 : ℕ).divisors.card := by
  induction b with
  | zero => simpa using two_divisors (10^d+1) (by simp)
  | succ b ih =>
    have h3 : 10^(d*3^b) % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    rw [pow_succ 3,← mul_assoc,pow_mul 10, pow_succ 2]
    exact (Nat.mul_le_mul_right 2 ih).trans (cube_step _ (by
      have : 1 < (10:ℕ)^(d*3^b) := one_lt_pow₀ (by decide) (by positivity)
      omega) h3)

theorem eights_value (d : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate d (8:ℕ)) + 8 = 8 * 10^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ]
    omega

theorem eights_pal (d : ℕ) (hd : 0 < d) :
    let v := Nat.ofDigits 10 (List.replicate d (8:ℕ))
    IsPal v ∧ 8 ∣ v ∧ v < 10^d := by
  intro v
  have he : 9*v+8=8*10^d := eights_value d
  have hp : 1 < (10:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have hv : 0 < v := by omega
  refine ⟨⟨hv,?_⟩,by omega,by omega⟩
  have hdig : Nat.digits 10 v = List.replicate d 8 := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro t ht
      simp only [List.mem_replicate] at ht
      omega
    · intro h
      have hlast := List.getLast_mem h
      simp only [List.mem_replicate] at hlast
      omega
  rw [hdig,List.reverse_replicate]

theorem double_step (d : ℕ) (hd : 0 < d) :
    let v := Nat.ofDigits 10 (List.replicate d (8:ℕ))
    let w := Nat.ofDigits 10 (List.replicate (d*2) (8:ℕ))
    w.divisors.card = v.divisors.card * (10^d+1 : ℕ).divisors.card := by
  intro v w
  let x := 10^d
  have hx : 1 < x := one_lt_pow₀ (by decide) hd.ne'
  have hev : 2 ∣ x := dvd_pow (by decide : 2 ∣ 10) hd.ne'
  have hv : 9*v+8 = 8*x := eights_value d
  have hw : 9*w+8 = 8*x^2 := by simpa only [x,pow_mul] using eights_value (d*2)
  have hwv : w=v*(x+1) := by nlinarith [congrArg (· * x) hv]
  have hdv : v ∣ 8*(x-1) := ⟨9,by rw [Nat.mul_sub]; omega⟩
  have cop : Nat.Coprime v (x+1) := by
    apply Nat.Coprime.of_dvd_left hdv
    rw [Nat.coprime_mul_iff_left]
    have h2 : Nat.Coprime 2 (x+1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    refine ⟨show Nat.Coprime (2^3) (x+1) from h2.pow_left 3,?_⟩
    rw [show x+1 = x-1+2 by omega,Nat.coprime_self_add_right]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  rw [hwv,cop.card_divisors_mul]

theorem rich (a b : ℕ) :
    2^(2+a*(b+1)) ≤ (Nat.ofDigits 10 (List.replicate (2^a*3^b) (8:ℕ))).divisors.card := by
  induction a with
  | zero =>
    rw [pow_zero,one_mul,zero_mul,add_zero]
    obtain ⟨hp,h8,_⟩ := eights_pal (3^b) (by positivity)
    have hbase : 2^2 ≤ (8:ℕ).divisors.card := by decide
    exact hbase.trans (Finset.card_le_card (Nat.divisors_subset_of_dvd hp.1.ne' h8))
  | succ a ih =>
    rw [show 2^(a+1)*3^b = 2^a*3^b*2 by ring, double_step _ (by positivity),
      show 2+(a+1)*(b+1) = (2+a*(b+1))+(b+1) by ring, pow_add]
    exact Nat.mul_le_mul ih (plus_factors (2^a) b (by positivity))

theorem competitors : H1 := by
  intro a b
  obtain ⟨hp,h8,hl⟩ := eights_pal (2^a*3^b) (by positivity)
  exact ⟨_,hp,even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) h8),hl,rich a b⟩

/-- A least palindrome crossing any prescribed divisor threshold is a record. -/
theorem record_above (h : H1) (N : ℕ) : ∃ m, IsTerm m ∧ N < m := by
  classical
  obtain ⟨k,hk,_,_,hb⟩ := h N 0
  have hhigh : N < k.divisors.card := by
    have hh : N < 2^N := Nat.lt_pow_self (by decide)
    exact hh.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : N ≤ 2+N*(0+1))).trans hb)
  have ex : ∃ m : ℕ, IsPal m ∧ N < m.divisors.card := ⟨k,hk,hhigh⟩
  obtain ⟨hm,hm'⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,⟨hm,?_⟩,hm'.trans_le (Nat.card_divisors_le_self _)⟩
  intro l hl hp
  by_contra! hle
  exact Nat.find_min ex hl ⟨hp,hm'.trans_le hle⟩

theorem records_infinite (h : H1) : (Set.ofPred IsTerm).Infinite := by
  intro hf
  obtain ⟨N,hN⟩ := hf.bddAbove
  obtain ⟨m,hm,hl⟩ := record_above h N
  exact hl.not_ge (hN (show m ∈ Set.ofPred IsTerm from hm))

/-- The upper bound uses the number of *distinct* prime factors. -/
theorem support_upper {m d : ℕ} (hm : 0 < m) (hd : m < 10^d) :
    m.divisors.card ≤ (4*d)^m.primeFactors.card := by
  rw [Nat.card_divisors hm.ne']
  calc
    _ ≤ ∏ _p ∈ m.primeFactors, (4*d) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have he : p^m.factorization p ∣ m := Nat.ordProj_dvd m p
      have ht : 2^m.factorization p < 2^(4*d) := calc
        _ ≤ p^m.factorization p := Nat.pow_le_pow_left hp2 _
        _ ≤ m := Nat.le_of_dvd hm he
        _ < 10^d := hd
        _ ≤ 2^(4*d) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht
    _ = _ := by rw [Finset.prod_const]

theorem record_lower (h : H1) {m : ℕ} (hm : IsTerm m) (a b : ℕ)
    (hab : 10^(2^a * 3^b) ≤ m) : 2^(2+a*(b+1)) < m.divisors.card := by
  obtain ⟨k,hp,_,hl,hd⟩ := h a b
  exact hd.trans_lt (hm.2 k (hl.trans_le hab) hp)

/-- In the block from 10^(6^t) to 10^(6^(t+1)) the central choice a=b=t
forces t ≤ 3r. The exponent on the competitor grows quadratically in t,
while the upper bound for r primes has exponent at most (3t+5)r. -/
theorem block_bound (h : H1) {m t : ℕ} (hm : IsTerm m)
    (hlo : 10^(6^t) ≤ m) (hhi : m < 10^(6^(t+1))) :
    t ≤ 3*m.primeFactors.card := by
  have hlow := record_lower h hm t t (by rw [← mul_pow]; exact hlo)
  have hu := support_upper hm.1.1 hhi
  have hex : 4 * 6^(t+1) ≤ 2^(3*t+5) := calc
    _ ≤ 4 * (2^3)^(t+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(3*t+5) := by
      rw [← pow_mul, show 3*t+5 = 2+3*(t+1) by ring,pow_add]
      norm_num
  have hh := hlow.trans_le (hu.trans (Nat.pow_le_pow_left hex m.primeFactors.card))
  rw [← pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hh
  by_contra! hn
  nlinarith [Nat.mul_le_mul_right (3*t+5) (show 3*m.primeFactors.card+1 ≤ t by omega)]

theorem support_bound (h : H1) {m : ℕ} (hm : IsTerm m) :
    m < 10^(6^(3*m.primeFactors.card+1)) := by
  by_contra! hbig
  let d := Nat.log 10 m
  let t := Nat.log 6 d
  have hd : 6^(3*m.primeFactors.card+1) ≤ d := Nat.le_log_of_pow_le (by decide) hbig
  have ht : 3*m.primeFactors.card+1 ≤ t := Nat.le_log_of_pow_le (by decide) hd
  have hlo : 10^(6^t) ≤ m := by
    have hd0 : d ≠ 0 := (lt_of_lt_of_le (by positivity) hd).ne'
    exact (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.pow_log_le_self 6 hd0)).trans
      (Nat.pow_log_le_self 10 hm.1.1.ne')
  have hhi : m < 10^(6^(t+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 10) m).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.lt_pow_succ_log_self (by decide : 1 < 6) d))
  have hb := block_bound h hm hlo hhi
  omega

theorem support_grows (r n : ℕ) (hn : 10^(6^(3*r+1)) < n) :
    r < (a n).primeFactors.card := by
  have hinf := records_infinite competitors
  have hs : n-1 ≤ a n := (Nat.nth_strictMono (p := IsTerm) hinf).id_le _
  have ht : IsTerm (a n) := Nat.nth_mem_of_infinite (p := IsTerm) hinf (n-1)
  by_contra! h
  have he : 10^(6^(3*(a n).primeFactors.card+1)) ≤ 10^(6^(3*r+1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have := (support_bound competitors ht).trans_le he
  omega

theorem tendsto_prime_support :
    Filter.Tendsto (fun n => (a n).primeFactors.card) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun r => ?_
  exact (Filter.eventually_gt_atTop (10^(6^(3*r+1)) : ℕ)).mono fun n hn =>
    (support_grows r n hn).le

theorem main : H1 → H2 → OMA.R_oeis_a344422_R1.H1 := by
  intro h1 h2 n hn
  have hi := records_infinite h1
  have hm : IsTerm (a n) := Nat.nth_mem_of_infinite (p := IsTerm) hi (n-1)
  have h0 : IsTerm (Nat.nth IsTerm 0) := Nat.nth_mem_of_infinite hi 0
  have hlt : Nat.nth IsTerm 0 < a n :=
    Nat.nth_strictMono (p := IsTerm) hi (by omega : 0 < n-1)
  have hgt : 1 < a n := lt_of_le_of_lt h0.1.1 hlt
  by_contra he
  obtain ⟨k,hk,hp,hd⟩ := h2 (a n) hgt hm.1 (Nat.not_even_iff_odd.mp he)
    (support_bound h1 hm) (record_lower h1 hm)
  exact hd.not_gt (hm.2 k hk hp)

end OMA.R_oeis_a344422_R1_H1_R2
