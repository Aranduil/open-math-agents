import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1
import Mathlib

-- Reduction Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H3.R1.H1.R1 of step Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H3.R1.H1
-- Credit: @ErwinTxp

/-!
# A six-integer window and repunits in bases 3 and −3

Write M = 2·3^b, b ≡ 2 (mod 3). For sufficiently large M we prove
unconditionally that even b work and that the windows starting at M and
M−1 work. The window starting at M−2 also works unless b is a prime
in five specified classes modulo 60.

At that last offset, both (3^b−1)/2 and (3^b+1)/4 must be powers of
primes congruent to 1 modulo 2b. Neither exponent can have a factor
of 2 or 3. The square obstruction on the minus side uses an elementary
descent on 3x²−2y² = 1, including the exceptional solution b = 5.

H1 treats the simultaneous primes. H2 isolates any proper powers with
exponent at least five. In both cases only the two odd neighbors remain.
The converse at the end shows no stronger conjecture is required.
-/

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1_H1_R1

open Finset Filter
open scoped ArithmeticFunction.omega
open OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1
open OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1


/-- The positive solutions of 3x² - 2y² = 1 can be grouped around cubes.
The three positions correspond to multiplying a cube by the inverse of
5 + 2√6, by 1 or by 5 + 2√6, respectively. We only use integer identities. -/
private lemma three_positions (x y : ℕ) (hx : 0 < x) (h : 3 * x^2 = 2 * y^2 + 1) :
    ∃ u v : ℕ, 0 < u ∧ 3 * u^2 = 2 * v^2 + 1 ∧
      let X := 3 * (u^3 + 2 * u * v^2)
      let Y := 9 * u^2 * v + 2 * v^3
      (5*x + 4*y = X ∧ 6*x + 5*y = Y) ∨
      (x = X ∧ y = Y) ∨ (x = 5*X + 4*Y ∧ y = 6*X + 5*Y) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hx1 : x = 1
    · subst x
      have hy : y = 1 := by nlinarith
      subst y
      exact ⟨1, 1, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    have hx3 : 3 ≤ x := by
      by_contra! ht
      have : x = 2 := by omega
      subst x
      omega
    have h₁ : 4*y < 5*x := by
      by_contra! h'
      nlinarith [Nat.mul_le_mul h' h']
    have h₂ : 6*x ≤ 5*y := by
      by_contra! h'
      nlinarith [Nat.mul_le_mul h'.le h'.le]
    have h₃ : x < y := by
      by_contra! h'
      nlinarith [Nat.mul_le_mul h' h']
    let r := 5*x - 4*y
    let s := 5*y - 6*x
    have hr : 0 < r := by unfold r; omega
    have hrx : r < x := by unfold r; omega
    have hfx : x = 5*r + 4*s := by unfold r s; omega
    have hfy : y = 6*r + 5*s := by unfold r s; omega
    have hrs : 3*r^2 = 2*s^2+1 := by
      rw [hfx, hfy] at h
      nlinarith
    obtain ⟨u,v,hu,huv,hpos⟩ := ih r hrx s hr hrs
    dsimp only at hpos
    rcases hpos with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩
    · exact ⟨u,v,hu,huv,Or.inr (Or.inl ⟨hfx.trans e,hfy.trans f⟩)⟩
    · exact ⟨u,v,hu,huv,Or.inr (Or.inr ⟨by rw [hfx,e,f],by rw [hfy,e,f]⟩)⟩
    · refine ⟨5*u+4*v,6*u+5*v,by omega,by nlinarith,Or.inl ?_⟩
      constructor <;> rw [hfx,hfy,e,f] <;> ring

private lemma dvd_three_power {n k : ℕ} (hn : 1 < n) (hd : n ∣ 3^k) : 3 ∣ n := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have h3 := hp.dvd_of_dvd_pow (hpn.trans hd)
  rwa [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3] at hpn

/-- Among the positive solutions, the first coordinate is a power of 3
only for x = 1 and x = 9. -/
lemma ternary_pell {k y : ℕ} (h : 3 * (3^k)^2 = 2 * y^2 + 1) :
    k = 0 ∨ k = 2 := by
  by_cases hk : k = 0
  · exact Or.inl hk
  have hd : 3 ∣ 3^k := dvd_pow_self 3 hk
  have hny : ¬ 3 ∣ y := by
    rintro ⟨t,rfl⟩
    rw [mul_pow] at h
    omega
  obtain ⟨u,v,hu,huv,hpos⟩ := three_positions (3^k) y (by positivity) h
  dsimp only at hpos
  rcases hpos with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩
  · omega
  · have hu1 : u = 1 := by
      by_contra hne
      have hf : 3^k = (2*u-1) * (2*u+1) * (3*u) := by
        have hm : 2*u-1+1 = 2*u := by omega
        have hh : (2*u-1)*(2*u+1)+1 = 4*u^2 := by
          nlinarith [congrArg (fun t : ℕ => t*(2*u+1)) hm]
        rw [e]
        nlinarith [congrArg (fun t : ℕ => t*u) hh,congrArg (fun t : ℕ => t*u) huv]
      have hleft := dvd_three_power (k := k) (by omega : 1 < 2*u-1)
        (by rw [hf]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      have hright := dvd_three_power (k := k) (by omega : 1 < 2*u+1)
        (by rw [hf]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      omega
    subst u
    have hv : v = 1 := by nlinarith
    subst v
    right
    exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 3)).injective e
  · omega

/-- The only square ternary repunits of odd positive length are 1 and 121. -/
lemma ternary_square {b y : ℕ} (hb : Odd b) (heq : 3^b = 2*y^2 + 1) :
    b = 1 ∨ b = 5 := by
  obtain ⟨k,rfl⟩ := hb
  rw [pow_succ,mul_comm 2 k, pow_mul, Nat.mul_comm] at heq
  rcases ternary_pell heq with h | h <;> omega

/-- For an even exponent at least 6, one of the two *common* upper
neighbors is already enough. No congruence modulo three is needed here. -/
lemma even_witness {b : ℕ} (hb : 6 ≤ b) (he : Even b) :
    3 ≤ ω (2 * 3^b + 2) ∨ 3 ≤ ω (2 * 3^b + 3) := by
  have hb2 := Nat.even_iff.mp he
  by_cases h4 : b % 4 = 0
  · right
    let t := 2 * 3^(b-1) + 1
    have ht : 2 * 3^b + 3 = 3 * t := by
      unfold t
      have hh : (3:ℕ)^b = 3^(b-1) * 3 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [hh]
      ring
    have h5 : 5 ∣ t := by
      have h : 3^(b-1) % 5 = 2 := by
        rw [pow_mod_period 3 (k := 4) (by decide) (by decide), show (b-1)%4 = 3 by omega]
        decide
      unfold t
      omega
    have h3 : ¬ 3 ∣ t := by
      have hd := dvd_pow_self 3 (by omega : b-1 ≠ 0)
      unfold t
      omega
    have hp : ∀ i : ℕ, t ≠ 5^i := by
      intro i hi
      have h : t % 4 = 3 := by
        have r := pow_mod_period 3 (i := b-1) (k := 2) (m := 4) (by decide) (by decide)
        rw [show (b-1)%2 = 1 by omega, pow_one] at r
        unfold t
        omega
      rw [hi, pow_mod_period 5 (k := 1) (by decide) (by decide), Nat.mod_one, pow_zero] at h
      omega
    obtain ⟨p,hp',hdp,hp5⟩ := exists_prime_ne (by
      unfold t
      have : 0 < 3^(b-1) := by positivity
      omega) hp
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hdp
    rw [ht]
    exact three_le_omega (by unfold t; positivity) Nat.prime_three (by decide : Nat.Prime 5) hp'
      (by decide) hp3.symm hp5.symm (dvd_mul_right _ _) (dvd_mul_of_dvd_right h5 _)
      (dvd_mul_of_dvd_right hdp _)
  · left
    let n := b/2
    have hn : 3 ≤ n := by unfold n; omega
    have hn' : Odd n := Nat.odd_iff.mpr (by unfold n; omega)
    obtain ⟨p,hp,hpd,hp10⟩ := six_new_prime (by decide : 3 ≤ 9) hn hn'
    have h₁ : p ≠ 2 := by rintro rfl; exact hp10 (by decide)
    have h₂ : p ≠ 5 := by rintro rfl; exact hp10 (by decide)
    have h5 : 5 ∣ 9^n + 1 :=
      (by decide : 5 ∣ 9 + 1).trans (by simpa using hn'.nat_add_dvd_pow_add_pow 9 1)
    have h : (3:ℕ)^b = 9^n := by
      have hbn : b = 2*n := by unfold n; omega
      rw [hbn, pow_mul, show (3:ℕ)^2 = 9 by decide]
    rw [h, show 2 * 9^n + 2 = 2 * (9^n + 1) by ring]
    exact three_le_omega (by positivity) Nat.prime_two (by decide : Nat.Prime 5) hp
      (by decide) h₁.symm h₂.symm (dvd_mul_right _ _) (dvd_mul_of_dvd_right h5 _)
      (dvd_mul_of_dvd_right hpd _)

/-- In this progression 7 divides the odd part at +4. No power of 7
can account for the whole odd part, by reduction modulo 3.
See also TheBeems' plus_four_good in the neighboring branch. -/
lemma plus_four {b : ℕ} (hb : b % 6 = 5) : 3 ≤ ω (2 * 3^b + 4) := by
  have h7 : 7 ∣ 3^b + 2 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_mod_period 3 (k := 6) (by decide) (by decide), hb]
    decide
  have hnot : ∀ i : ℕ, 3^b + 2 ≠ 7^i := by
    intro i hi
    have h₁ : 7^i % 3 = 1 := by
      rw [pow_mod_period 7 (k := 1) (by decide) (by decide), Nat.mod_one]
      decide
    have h₂ : 3 ∣ 3^b := dvd_pow_self _ (by omega)
    omega
  obtain ⟨p,hp,hd,hp7⟩ := exists_prime_ne (Nat.le_add_left 2 (3^b)) hnot
  have hp2 : p ≠ 2 := by
    rintro rfl
    have ht : Odd (3^b) := (show Odd (3:ℕ) by decide).pow
    rw [Nat.odd_iff] at ht
    omega
  rw [show 2 * 3^b + 4 = 2 * (3^b + 2) by ring]
  exact three_le_omega (by positivity) Nat.prime_two (by decide : Nat.Prime 7) hp
    (by decide) hp2.symm hp7.symm (dvd_mul_right _ _) (dvd_mul_of_dvd_right h7 _)
    (dvd_mul_of_dvd_right hd _)

/-- The class 23 modulo 60 forces both 5 and 11 at +1. Their powers
cannot give the required residue modulo 56. -/
lemma class23 {b : ℕ} (h : b % 60 = 23) : 3 ≤ ω (2 * 3^b + 1) := by
  let n := 2 * 3^b + 1
  have hn : n ≠ 0 := by unfold n; positivity
  have h55 : 55 ∣ n := by
    unfold n
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, pow_mod_period 3 (k := 20) (m := 55)
      (by decide) (by decide), show b % 20 = 3 by omega]
    decide
  have h56 : n % 56 = 39 := by
    unfold n
    rw [Nat.add_mod, Nat.mul_mod, pow_mod_period 3 (k := 6) (m := 56)
      (by decide) (by decide), show b % 6 = 5 by omega]
    decide
  have hsub : ({5,11} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 5 ∣ 55).trans h55, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 11 ∣ 55).trans h55, hn⟩
  change 3 ≤ ω n
  by_contra! hsmall
  have hcard : ω n = n.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  rw [hcard] at hsmall
  have hpf : n.primeFactors = {5,11} :=
    (eq_of_subset_of_card_le hsub (by rw [card_pair (by decide)]; omega)).symm
  have hf := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization, hpf, prod_pair (by decide)] at hf
  have hmod : ∀ i j : Fin 6, (5^i.val * 11^j.val : ℕ) % 56 ≠ 39 := by decide
  have hne (i j : ℕ) : (5^i * 11^j : ℕ) % 56 ≠ 39 := by
    rw [Nat.mul_mod, pow_mod_period 5 (k := 6) (m := 56) (by decide) (by decide),
      pow_mod_period 11 (k := 6) (m := 56) (by decide) (by decide), ← Nat.mul_mod]
    exact hmod ⟨i%6, Nat.mod_lt _ (by decide)⟩ ⟨j%6, Nat.mod_lt _ (by decide)⟩
  exact hne _ _ ((congrArg (· % 56) hf).trans h56)

private lemma allowed_residue {b : ℕ} (hb : b.Prime) (hb5 : 5 < b) (h : b % 6 = 5)
    (hprime : (2 * 3^(b-1) + 1).Prime) (hbad : ¬ 3 ≤ ω (2 * 3^b + 1)) :
    b % 60 ∈ ([11,17,41,47,53] : List ℕ) := by
  have h5 : b % 5 ≠ 0 := by
    intro h0
    rcases (Nat.dvd_prime hb).mp (Nat.dvd_of_mod_eq_zero h0) with hh | hh <;> omega
  have h4 : b % 5 ≠ 4 := by
    intro h4
    have h11 : 11 ∣ 2 * 3^(b-1) + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, pow_mod_period 3 (k := 5) (m := 11)
        (by decide) (by decide), show (b-1)%5 = 3 by omega]
      decide
    have hl : 27 ≤ 3^(b-1) :=
      Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : 3 ≤ b-1)
    rcases (Nat.dvd_prime hprime).mp h11 with hh | hh <;> omega
  have h23 : b % 60 ≠ 23 := fun hh => hbad (class23 hh)
  have table : ∀ i : Fin 60, i.val % 6 = 5 → i.val % 5 ≠ 0 → i.val % 5 ≠ 4 →
      i.val ≠ 23 → i.val ∈ ([11,17,41,47,53] : List ℕ) := by decide
  have h6' : b % 60 % 6 = 5 := by rw [Nat.mod_mod_of_dvd b (by decide : 6 ∣ 60),h]
  have h5' : b % 60 % 5 = b % 5 := Nat.mod_mod_of_dvd b (by decide : 5 ∣ 60)
  exact table ⟨b%60,Nat.mod_lt _ (by decide)⟩ h6' (h5'.symm ▸ h5) (h5'.symm ▸ h4) h23

-- We reuse the cofactor argument of the adjacent branch, with credit to
-- TheBeems (original PR #232394) and the preceding reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.lean#L39-L46 (via LTS Wiki)
private lemma cofactor_growth {x v : ℕ} (hx : 3 ≤ x) (hv : 2 ≤ v) :
    (x + 1) * v < x ^ v + 1 := by
  induction v, hv using Nat.le_induction with
  | base => nlinarith [Nat.mul_le_mul_right x hx]
  | succ v hv ih =>
    have hbase := Nat.le_self_pow (by omega : v ≠ 0) x
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (x ^ v) hx]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.lean#L81-L83 (via LTS Wiki)
private lemma pow_three_mod_eight {b : ℕ} (hb : Odd b) : 3 ^ b % 8 = 3 := by
  rw [pow_mod_period 3 (k := 2) (m := 8) (by decide) (by decide), Nat.odd_iff.mp hb]
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.H1.R1.lean#L104-L118 (via LTS Wiki)
private theorem cofactor_prime_power {a n c : ℕ} (hc : c.Prime) (ha : 1 < a)
    (hca : ¬ c ∣ a) (hn : n ≠ 0) (hcd : c ∣ n) (had : a ∣ n) (hbad : ¬ 3 ≤ ω n) :
    ∃ p e : ℕ, p.Prime ∧ p ≠ c ∧ 0 < e ∧ a = p^e := by
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have hpc : p ≠ c := fun h => hca (h ▸ hpa)
  by_cases h : ∃ e : ℕ, a = p^e
  · obtain ⟨e,he⟩ := h
    refine ⟨p,e,hp,hpc,?_,he⟩
    by_contra! hzero
    rw [show e=0 by omega, pow_zero] at he
    omega
  · obtain ⟨q,hq,hqa,hqp⟩ := exists_prime_ne (by omega : 2 ≤ a) fun e he => h ⟨e,he⟩
    have hqc : q ≠ c := fun h => hca (h ▸ hqa)
    exact (hbad (three_le_omega hn hc hp hq hpc.symm hqc.symm hqp.symm hcd
      (hpa.trans had) (hqa.trans had))).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.H1.R1.lean#L120-L154 (via LTS Wiki)
private theorem prime_two_b_dvd_sub_one {b p : ℕ} (hb : b.Prime) (hbo : Odd b)
    (hp : p.Prime) (hp₂ : p ≠ 2) (hpd : p ∣ 3^b+1) : 2*b ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum : (3 : ZMod p)^b+1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (3^b+1) p).mpr hpd
    simpa using h
  have h3 : (3 : ZMod p)^b = -1 := by linear_combination hsum
  let x : ZMod p := -3
  have hx : x^b = 1 := by
    dsimp only [x]
    rw [hbo.neg_pow, h3, neg_neg]
  have hx1 : x ≠ 1 := by
    intro h
    change -(3 : ZMod p) = 1 at h
    have hc : ((4 : ℕ) : ZMod p) = 0 := by
      change (4 : ZMod p) = 0
      linear_combination -h
    have hd := (ZMod.natCast_eq_zero_iff 4 p).mp hc
    exact hp₂ (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two (show p ∣ 2^2 from hd))
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hb.ne_zero] at hx
    exact zero_ne_one hx
  have ho : orderOf x = b := by
    rcases (Nat.dvd_prime hb).mp (orderOf_dvd_of_pow_eq_one hx) with h | h
    · exact (hx1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hbd : b ∣ p-1 := by
    rw [← ho]
    exact ZMod.orderOf_dvd_card_sub_one hx0
  have h2d : 2 ∣ p-1 := by
    obtain ⟨k,hk⟩ := hp.even_sub_one hp₂
    exact ⟨k, by omega⟩
  have hpar := Nat.odd_iff.mp hbo
  exact Nat.Prime.dvd_mul_of_dvd_ne (by omega : 2 ≠ b) Nat.prime_two hb h2d hbd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.H1.R1.lean#L156-L179 (via LTS Wiki)
private theorem exponent_of_plus_one_odd {b p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : 3^b+1 = 4*p^e) : Odd e := by
  rcases Nat.even_or_odd e with hEven | hOdd
  · obtain ⟨d,hd⟩ := hEven
    have hd0 : d ≠ 0 := by omega
    let t := p^d
    have ht : 2 ≤ t := hp.two_le.trans (Nat.le_self_pow hd0 p)
    rw [hd, pow_add] at h
    change 3^b+1 = 4*(t*t) at h
    have hfac : (2*t-1)*(2*t+1) = 3^b := by
      have hpoly : 2*t*(2*t+1) = 4*(t*t)+2*t := by ring
      rw [Nat.sub_mul, hpoly, one_mul]
      have cancel (x y z : ℕ) (hz : z + 1 = x) : x + y - (y + 1) = z := by omega
      exact cancel _ _ _ h
    have hthree (s : ℕ) (hs : 1 < s) (hsd : s ∣ 3^b) : 3 ∣ s := by
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
      have heq := Nat.prime_eq_prime_of_dvd_pow hq (by decide : Nat.Prime 3) (hqd.trans hsd)
      simpa only [heq] using hqd
    have hleft : 3 ∣ 2*t-1 := hthree _ (by omega) ⟨2*t+1,hfac.symm⟩
    have hright : 3 ∣ 2*t+1 := hthree _ (by omega) ⟨2*t-1, by rw [mul_comm]; exact hfac.symm⟩
    obtain ⟨u,hu⟩ := hleft
    obtain ⟨v,hv⟩ := hright
    omega
  · exact hOdd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.H1.R1.lean#L181-L188 (via LTS Wiki)
private theorem odd_square_mod_eight {q : ℕ} (hq : Odd q) : q^2%8 = 1 := by
  have hpar : q%8%2 = 1 := by
    have h := Nat.odd_iff.mp hq
    omega
  have hlt := Nat.mod_lt q (by decide : 0 < 8)
  rw [Nat.pow_mod]
  generalize hre : q%8 = r at hpar hlt ⊢
  interval_cases r <;> norm_num at hpar <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.H1.R1.lean#L190-L197 (via LTS Wiki)
private theorem odd_exponent_of_residue_three {q d : ℕ} (hq : Odd q) (h : q^d%8 = 3) :
    Odd d := by
  rw [pow_mod_period q (k := 2) (m := 8) (by decide) (odd_square_mod_eight hq)] at h
  have hd : d%2 = 1 := by
    by_contra hnot
    rw [show d%2=0 by omega, pow_zero] at h
    norm_num at h
  exact Nat.odd_iff.mpr hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.H1.R1.lean#L199-L256 (via LTS Wiki)
private theorem cofactor_exponent_eq_one {q d m : ℕ} (hq : q.Prime) (hqo : Odd q)
    (hd : 0 < d) (hdo : Odd d) (hm : 0 < m) (h8 : q^d%8 = 3)
    (h : 2*3^m+1 = q^d) : d = 1 := by
  by_contra hdone
  have hd2 : 2 ≤ d := by omega
  have hq2 := hq.two_le
  have hqpar := Nat.odd_iff.mp hqo
  have hqge : 3 ≤ q := by omega
  have hq3 : q%3 = 1 := by
    have hpow : 3^m%3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hm.ne')
    have hmod : q^d%3 = 1 := by rw [← h]; omega
    rw [Nat.pow_mod] at hmod
    have hlt := Nat.mod_lt q (by decide : 0 < 3)
    generalize he : q%3 = r at hmod hlt ⊢
    interval_cases r
    · rw [zero_pow hd.ne'] at hmod
      norm_num at hmod
    · rfl
    · rw [pow_mod_period 2 (k := 2) (m := 3) (by decide) (by decide), Nat.odd_iff.mp hdo] at hmod
      norm_num at hmod
  have hqsub : q^d-1 = 2*3^m := by omega
  obtain ⟨c,hfac⟩ := Nat.sub_one_dvd_pow_sub_one q d
  have hc0 : c ≠ 0 := by
    intro he
    rw [he, mul_zero] at hfac
    rw [hfac] at hqsub
    exact (by positivity : 0 < 2*3^m).ne' hqsub.symm
  have hcodd : Odd c := by
    rw [Nat.odd_iff]
    by_contra hpar
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : c%2=0)
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero (by omega : (q-1)%2=0)
    have hfour : 4 ∣ q^d-1 := ⟨v*k, by rw [hfac,hv,hk]; ring⟩
    have hbad := Nat.mod_eq_zero_of_dvd hfour
    omega
  have hcdiv : c ∣ 2*3^m := ⟨q-1, hqsub.symm.trans (hfac.trans (mul_comm _ _))⟩
  have hc3 := (Nat.coprime_two_right.mpr hcodd).dvd_mul_left.mp hcdiv
  have primeThree : Nat.Prime 3 := by decide
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow primeThree).mp hc3
  have hcproj : 3^c.factorization 3 = c := by rw [hv, Nat.factorization_pow_self primeThree]
  let : Fact (Nat.Prime 3) := ⟨primeThree⟩
  have hmod : 3 ∣ q-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hnot : ¬ 3 ∣ q := fun he => by have hzero := Nat.mod_eq_zero_of_dvd he; omega
  have hval := padicValNat.pow_sub_pow (x := q) (y := 1) (p := 3)
    (by decide) hq.one_lt hmod hnot hd.ne'
  rw [one_pow,hfac,padicValNat.mul (by omega) hc0] at hval
  have hsame : c.factorization 3 = d.factorization 3 := by
    rw [Nat.factorization_def c primeThree, Nat.factorization_def d primeThree]
    omega
  have hcle : c ≤ d := by
    rw [← hcproj,hsame]
    exact Nat.ordProj_le 3 hd.ne'
  have hlarge := cofactor_growth (x := q) (v := d) hqge hd2
  have hscale : (q+1)*d = (q-1)*d+2*d := by
    rw [← add_mul, show q-1+2 = q+1 by omega]
  rw [hscale] at hlarge
  have hle := Nat.mul_le_mul_left (q-1) hcle
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.H1.R1.lean#L258-L316 (via LTS Wiki)
private theorem necessary_cofactors {b : ℕ} (hb : b.Prime) (hb5 : 5 ≤ b)
    (hb2 : ¬ 3 ≤ ω (2*3^b+2)) (hb3 : ¬ 3 ≤ ω (2*3^b+3)) :
    (2*3^(b-1)+1).Prime ∧
      ∃ p e : ℕ, p.Prime ∧ Odd e ∧ 2*b ∣ p-1 ∧ 3^b+1 = 4*p^e := by
  have ho : Odd b := hb.odd_of_ne_two (by omega)
  have h8 : 3^b%8 = 3 := pow_three_mod_eight ho
  have hlarge : 9 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 2 ≤ b by omega)
  let A := (3^b+1)/4
  have hA : 4*A = 3^b+1 := by
    dsimp only [A]
    omega
  have hAodd : ¬ 2 ∣ A := by
    intro h
    have ha := Nat.mod_eq_zero_of_dvd h
    omega
  obtain ⟨p,e,hp,hp₂,he,hpe⟩ := cofactor_prime_power Nat.prime_two
    (show 1 < A by omega) hAodd (show 2*3^b+2 ≠ 0 by omega)
    ⟨3^b+1, by ring⟩ ⟨8, by omega⟩ hb2
  have hpeq : 3^b+1 = 4*p^e := by rw [← hA, hpe]
  have hpd : p ∣ 3^b+1 := by
    rw [hpeq]
    exact dvd_mul_of_dvd_right (dvd_pow_self p he.ne') 4
  let B := 2*3^(b-1)+1
  have hexp : 3^b = 3^(b-1)*3 := calc
    3^b = 3^(b-1+1) := congrArg (fun u : ℕ => 3^u) (by omega)
    _ = _ := pow_succ _ _
  have hBfac : 2*3^b+3 = 3*B := by
    dsimp only [B]
    rw [hexp]
    ring
  have hB8 : B%8 = 3 := by
    have hpar := Nat.odd_iff.mp ho
    have hThree : 3^(b-1)%8 = 1 := by
      rw [pow_mod_period 3 (k := 2) (m := 8) (by decide) (by decide),
        show (b-1)%2=0 by omega]
      decide
    dsimp only [B]
    omega
  have hB3 : ¬ 3 ∣ B := by
    intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    have hp := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (show b-1 ≠ 0 by omega))
    change (2*3^(b-1)+1)%3 = 0 at hm
    omega
  obtain ⟨q,d,hq,_,hd,hqe⟩ := cofactor_prime_power (by decide : Nat.Prime 3)
    (show 1 < B by omega) hB3 (show 2*3^b+3 ≠ 0 by omega)
    ⟨B,hBfac⟩ ⟨3, hBfac.trans (mul_comm _ _)⟩ hb3
  have hqodd : Odd q := by
    apply hq.odd_of_ne_two
    intro h
    have hv : q ∣ B := hqe.symm ▸ dvd_pow_self q hd.ne'
    have hmod := Nat.mod_eq_zero_of_dvd (show 2 ∣ B from h ▸ hv)
    omega
  have hqd : q^d%8 = 3 := by rw [← hqe]; exact hB8
  have hdodd := odd_exponent_of_residue_three hqodd hqd
  have hdone := cofactor_exponent_eq_one hq hqodd hd hdodd (by omega : 0 < b-1) hqd hqe
  rw [hdone, pow_one] at hqe
  have hBprime : B.Prime := by rwa [hqe]
  exact ⟨hBprime,
    p,e,hp,exponent_of_plus_one_odd hp he hpeq,prime_two_b_dvd_sub_one hb ho hp hp₂ hpd,hpeq⟩

/-- At offset two the lower neighbor is four times an odd prime power.
The descent above, applied to that power, is what excludes an even exponent. -/
lemma minus_two {b : ℕ} (hb : b.Prime) (hb5 : 5 < b) (hbad : ¬ 3 ≤ ω (2 * 3^b - 2)) :
    ∃ q f : ℕ, q.Prime ∧ Odd f ∧ 2*b ∣ q-1 ∧ 3^b = 2*q^f+1 := by
  have ho := hb.odd_of_ne_two (by omega)
  have h8 := pow_three_mod_eight ho
  have hlarge : 9 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 2 ≤ b)
  let A := (3^b-1)/2
  have hA : 2*A+1 = 3^b := by unfold A; omega
  have hAodd : ¬ 2 ∣ A := by omega
  obtain ⟨q,f,hq,hq2,hf,hqf⟩ := cofactor_prime_power Nat.prime_two
    (by omega : 1 < A) hAodd (by omega : 2*3^b-2 ≠ 0)
    (by omega) ⟨4, by omega⟩ hbad
  have heq : 3^b = 2*q^f+1 := by rw [← hqf,hA]
  have hfodd : Odd f := by
    rcases Nat.even_or_odd f with ⟨t,ht⟩ | ht
    · rw [ht,pow_add,← sq] at heq
      rcases ternary_square ho heq with e | e <;> omega
    · exact ht
  have hord : 2*b ∣ q-1 := by
    let : Fact q.Prime := ⟨hq⟩
    have hqpow : q ∣ q^f := dvd_pow_self _ hf.ne'
    have hz : ((q^f : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqpow
    have hv : (3 : ZMod q)^b = 1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod q)) heq
      push_cast at h hz
      rw [h,hz,mul_zero,zero_add]
    have h3 : (3 : ZMod q) ≠ 1 := by
      intro h3
      have h2 : ((2 : ℕ) : ZMod q) = 0 := by
        change (2 : ZMod q) = 0
        linear_combination h3
      have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h2
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    have h0 : (3 : ZMod q) ≠ 0 := by
      intro h
      rw [h,zero_pow hb.ne_zero] at hv
      exact zero_ne_one hv
    have horder : orderOf (3 : ZMod q) = b := by
      rcases (Nat.dvd_prime hb).mp (orderOf_dvd_of_pow_eq_one hv) with hh | hh
      · exact (h3 (orderOf_eq_one_iff.mp hh)).elim
      · exact hh
    have hbd : b ∣ q-1 := by
      rw [← horder]
      exact ZMod.orderOf_dvd_card_sub_one h0
    have h2d : 2 ∣ q-1 := by
      obtain ⟨k,hk⟩ := hq.even_sub_one hq2
      exact ⟨k,by omega⟩
    exact Nat.Prime.dvd_mul_of_dvd_ne (by omega : 2 ≠ b) Nat.prime_two hb h2d hbd
  exact ⟨q,f,hq,hfodd,hord,heq⟩

/-- Both odd parts have residues modulo nine that cubes cannot attain. -/
private lemma no_cube {p e : ℕ} (h : p^e % 9 = 4 ∨ p^e % 9 = 7) : e % 3 ≠ 0 := by
  intro hm
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero hm
  rw [ht,mul_comm 3 t,pow_mul,Nat.pow_mod] at h
  have hx : ∀ i : Fin 9, i.val^3 % 9 ≠ 4 ∧ i.val^3 % 9 ≠ 7 := by decide
  have hh := hx ⟨p^t % 9, Nat.mod_lt _ (by decide)⟩
  exact h.elim hh.1 hh.2

/-- Three simultaneous primes, with the two odd neighbors still to test. -/
def H1 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ b p q : ℕ, 5 < b → b.Prime → M = 2 * 3^b →
    b % 60 ∈ ([11,17,41,47,53] : List ℕ) → (2 * 3^(b-1) + 1).Prime →
    p.Prime → q.Prime → 3^b + 1 = 4*p → 3^b = 2*q + 1 →
    3 ≤ ω (M-1) ∨ 3 ≤ ω (M+1)

/-- The alternative involving a higher prime power in a ternary repunit. -/
def H2 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ b p q e f : ℕ, 5 < b → b.Prime → M = 2 * 3^b →
    b % 60 ∈ ([11,17,41,47,53] : List ℕ) → (2 * 3^(b-1) + 1).Prime →
    p.Prime → q.Prime → 2*b ∣ p-1 → 2*b ∣ q-1 →
    Odd e → Odd f → e % 3 ≠ 0 → f % 3 ≠ 0 → (5 ≤ e ∨ 5 ≤ f) →
    3^b + 1 = 4*p^e → 3^b = 2*q^f + 1 →
    3 ≤ ω (M-1) ∨ 3 ≤ ω (M+1)

/-- This removes every even exponent, both offsets below two and three
additional classes of prime exponents before invoking the hypotheses. -/
theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1.H1
  filter_upwards [h1,h2,eventually_ge_atTop 487] with M hpr hpow hM
  intro b hb heq hmod hs i hi
  subst M
  have hb5 : 5 < b := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) h
    norm_num at hsmall
    omega
  rcases Nat.even_or_odd b with he | ho
  · rcases even_witness hb5 he with h | h
    · exact six_all_windows (by omega) (by decide : 2 ≤ 3) h i hi
    · exact six_all_windows (by omega) (by decide : 3 ≤ 3) h i hi
  have h6 : b % 6 = 5 := by have := Nat.odd_iff.mp ho; omega
  by_cases hi1 : i ≤ 1
  · exact ⟨2 * 3^b + 4, mem_Ico.mpr ⟨by omega,by omega⟩, plus_four h6⟩
  have hi2 : i = 2 := by omega
  subst i
  have hbp : b.Prime := by
    by_contra hn
    obtain ⟨u,v,hu,hv,huv⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 1 < b)).mp hn
    have hu' := ho.of_dvd_nat (show u ∣ b from ⟨v,huv.symm⟩)
    have hv' := ho.of_dvd_nat (show v ∣ b from ⟨u,by rw [mul_comm]; exact huv.symm⟩)
    have hu2 := Nat.odd_iff.mp hu'
    have hv2 := Nat.odd_iff.mp hv'
    have hun : u ≠ 1 := by rintro rfl; rw [one_mul] at huv; omega
    have hvn : v ≠ 1 := by rintro rfl; rw [mul_one] at huv; omega
    exact hs ⟨1,u,v,by decide,by omega,hu',by omega,hv',by rw [one_mul,huv]⟩
  by_contra hbad
  have bad (x : ℕ) (hx : 2*3^b-2 ≤ x) (hx' : x ≤ 2*3^b+3) : ¬3 ≤ ω x :=
    fun h => hbad ⟨x,mem_Ico.mpr ⟨hx,by omega⟩,h⟩
  obtain ⟨hc,p,e,hp,he,hdivp,hep⟩ := necessary_cofactors hbp hb5.le
    (bad _ (by omega) (by omega)) (bad _ (by omega) (by omega))
  obtain ⟨q,f,hq,hf,hdivq,hfq⟩ := minus_two hbp hb5 (bad _ le_rfl (by omega))
  have hr := allowed_residue hbp hb5 h6 hc (bad _ (by omega) (by omega))
  have h9 : 9 ∣ 3^b := pow_dvd_pow 3 (by omega : 2 ≤ b)
  have he3 := no_cube (p := p) (e := e) (Or.inr (by omega))
  have hf3 := no_cube (p := q) (e := f) (Or.inl (by omega))
  have hodd : 3 ≤ ω (2*3^b-1) ∨ 3 ≤ ω (2*3^b+1) := by
    by_cases hh : 5 ≤ e ∨ 5 ≤ f
    · exact hpow b p q e f hb5 hbp rfl hr hc hp hq hdivp hdivq he hf he3 hf3 hh hep hfq
    · have h₁ := Nat.odd_iff.mp he
      have h₂ := Nat.odd_iff.mp hf
      rw [show e = 1 by omega,pow_one] at hep
      rw [show f = 1 by omega,pow_one] at hfq
      exact hpr b p q hb5 hbp rfl hr hc hp hq hep hfq
  exact hodd.elim (bad _ (by omega) (by omega)) (bad _ (by omega) (by omega))

private lemma two_bases {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) : ω (p^a * q^b) ≤ 2 := by
  by_cases h : p = q
  · subst q
    rw [← pow_add, ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp (by omega)]
    decide
  rw [ArithmeticFunction.cardDistinctFactors_mul (((Nat.coprime_primes hp hq).mpr h).pow a b),
    ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp ha,
    ArithmeticFunction.cardDistinctFactors_apply_prime_pow hq hb]

/-- A witness in a window with the displayed prime powers necessarily
lies at one of the two odd neighbors. -/
private lemma remaining {M b p q e f : ℕ} (hb : 5 < b) (hbp : b.Prime) (hM : M = 2*3^b)
    (hr : b % 60 ∈ ([11,17,41,47,53] : List ℕ)) (hc : (2 * 3^(b-1) + 1).Prime)
    (hp : p.Prime) (hq : q.Prime) (he : e ≠ 0) (hf : f ≠ 0)
    (hep : 3^b + 1 = 4*p^e) (hfq : 3^b = 2*q^f+1)
    (hw : ∀ n : ℕ, 0 < n → M = 2*3^n → n % 3 = 2 →
      (¬ ∃ v r s : ℕ, 0 < v ∧ 3 ≤ r ∧ Odd r ∧ 3 ≤ s ∧ Odd s ∧ n = v*r*s) →
      ∀ i : ℕ, i ≤ 2 → ∃ x ∈ Ico (M-i) (M-i+6), 3 ≤ ω x) :
    3 ≤ ω (M-1) ∨ 3 ≤ ω (M+1) := by
  have h3 : b % 3 = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have hn : ¬ ∃ v r s : ℕ, 0 < v ∧ 3 ≤ r ∧ Odd r ∧ 3 ≤ s ∧ Odd s ∧ b = v*r*s := by
    rintro ⟨v,r,s,hv,hr',_,hs,_,hvrs⟩
    have hvr : 3 ≤ v*r := hr'.trans (Nat.le_mul_of_pos_left r hv)
    have hd : s ∣ b := ⟨v*r,by rw [hvrs,mul_comm s]⟩
    rcases (Nat.dvd_prime hbp).mp hd with h | h
    · omega
    · nlinarith
  obtain ⟨x,hx,hω⟩ := hw b (by omega) hM h3 hn 2 le_rfl
  have hge : 2 ≤ M := by
    have : 0 < 3^b := by positivity
    omega
  have h0 : ω M ≤ 2 := by
    rw [hM]
    simpa using two_bases Nat.prime_two Nat.prime_three (by decide : 1 ≠ 0) (by omega : b ≠ 0)
  have hm : ω (M-2) ≤ 2 := by
    rw [show M-2 = 2^2 * q^f by omega]
    exact two_bases Nat.prime_two hq (by decide) hf
  have h2 : ω (M+2) ≤ 2 := by
    rw [show M+2 = 2^3 * p^e by omega]
    exact two_bases Nat.prime_two hp (by decide) he
  have ht : (3:ℕ)^b = 3^(b-1)*3 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hplus : ω (M+3) ≤ 2 := by
    have hfac : M+3 = 3^1 * (2 * 3^(b-1) + 1)^1 := by rw [hM,ht]; ring
    rw [hfac]
    exact two_bases Nat.prime_three hc (by decide) (by decide)
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have hx' : x = M-2 ∨ x = M-1 ∨ x = M ∨ x = M+1 ∨ x = M+2 ∨ x = M+3 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact Or.inl hω
  · omega
  · exact Or.inr hω
  · omega
  · omega

lemma converse : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1.H1 → H1 ∧ H2 := by
  intro h
  unfold OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1.H1 at h
  constructor
  · unfold H1
    filter_upwards [h] with M hw
    intro b p q hb hbp hM hr hc hp hq hep hfq
    exact remaining hb hbp hM hr hc hp hq (by decide : 1 ≠ 0) (by decide : 1 ≠ 0)
      (by simpa using hep) (by simpa using hfq) hw
  · unfold H2
    filter_upwards [h] with M hw
    intro b p q e f hb hbp hM hr hc hp hq _ _ he hf _ _ _ hep hfq
    have h₁ := Nat.odd_iff.mp he
    have h₂ := Nat.odd_iff.mp hf
    exact remaining hb hbp hM hr hc hp hq (by omega : e ≠ 0) (by omega : f ≠ 0) hep hfq hw

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1_H1_R1
