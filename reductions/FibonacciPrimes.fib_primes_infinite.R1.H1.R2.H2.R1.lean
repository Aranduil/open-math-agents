import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2
import Mathlib

/-!
# A size obstruction for the Lucas divisor of a Fibonacci totient
Reduction of FibonacciPrimes.fib_primes_infinite.R1.H1.R2.H2 by @kumagi.
The choice of L and the even Cassini identity are from #277844.

Write F_n = L H + 1. The companion identity 5H² + L² = 5LH + 1
puts a restriction on every nontrivial splitting of F_n. If D divides L
and one factor minus one, both factors have shape Da+1 and Db+1.
With r = L/D, this forces 5(a+b)² congruent to r² modulo D. Here
a+b ≤ r², and the two sides cannot coincide. Thus D+r² ≤ 5r⁴.

The theorem dispersion proves H1 unconditionally. As a result, any
prime D violating the bound certifies primality of F_n under the
totient hypothesis, without assumptions on the number of factors.
Removing any prime factor of a composite survivor also leaves a
cofactor B satisfying L ≤ (B-1)².

H2 remains open. It concerns only indices passing both size tests.
The residual product of gcds tests divisibility exactly, by cover:
it accounts for shared prime powers of L across distinct factors of
F_n. The argument uses no assertion about the frequency of Fibonacci
primes or the absence of repeated factors.
-/

namespace OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2_H2_R1
open Nat Finset
open OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2

def H1 : Prop := ∀ n : ℕ, Odd n → 5 ≤ n →
    let L := fib (2*(n/4)) + fib (2*(n/4)+2)
    ∀ p q D r : ℕ, 1 < p → 1 < q → p*q = fib n → L = D*r → D ∣ p-1 →
      D + r^2 ≤ 5*r^4

def H2 : Prop := {n : ℕ | n.Prime ∧ Odd n ∧ 5 ≤ n ∧
    (∃ a b c : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ a*b*c = fib n) ∧
    let L := fib (2*(n/4)) + fib (2*(n/4)+2)
    (∀ D r : ℕ, D.Prime → L = D*r → D + r^2 ≤ 5*r^4) ∧
    (∀ p ∈ (fib n).primeFactors, L ≤ (fib n / p - 1)^2) ∧
    L ∣ ∏ p ∈ (fib n).primeFactors, Nat.gcd L (p-1)}.Finite

lemma companion (n : ℕ) (ho : Odd n) (hn : 5 ≤ n) :
    let L := fib (2*(n/4)) + fib (2*(n/4)+2)
    ∃ H : ℕ, 0 < H ∧ H < L ∧ fib n = L*H+1 ∧ 5*H^2 + L^2 = 5*L*H + 1 := by
  dsimp only
  generalize he : n/4 = k
  obtain ⟨m, hm⟩ := ho
  have ha := fib_pos.mpr (show 0 < 2*k by omega)
  have hb := fib_pos.mpr (show 0 < 2*k+1 by omega)
  have hc := even_cassini k
  rcases show n = 2*(2*k)+1 ∨ n = 2*(2*k+1)+1 by omega with rfl | rfl
  · rw [fib_two_mul_add_one, fib_add_two (n := 2*k)]
    exact ⟨fib (2*k), ha, by omega, by nlinarith, by nlinarith⟩
  · rw [fib_two_mul_add_one, show 2*k+1+1 = 2*k+2 by omega, fib_add_two (n := 2*k)]
    exact ⟨fib (2*k)+fib (2*k+1), by omega, by omega, by nlinarith, by nlinarith⟩

lemma gap {D r H a b : ℕ} (hd : 0 < D) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < H) (hs : H < D*r)
    (ht : D*(a*b)+(a+b) = r*H)
    (he : 5*H^2 + (D*r)^2 = 5*(D*r)*H + 1) :
    D + r^2 ≤ 5*r^4 := by
  have hm : 5*H^2 ≡ 1 [MOD D] := by
    have h : 5*H^2 + D*(D*r^2) ≡ D*(5*r*H) + 1 [MOD D] := by
      rw [show 5*H^2 + D*(D*r^2) = D*(5*r*H) + 1 by nlinarith only [he]]
    simpa using h
  have hv : a+b ≡ r*H [MOD D] := by
    have h : D*(a*b)+(a+b) ≡ r*H [MOD D] := by rw [ht]
    simpa using h
  have hc : 5*(a+b)^2 ≡ r^2 [MOD D] := by
    apply ((hv.pow 2).mul_left 5).trans
    rw [mul_pow, mul_left_comm]
    simpa using hm.mul_left (r^2)
  have hl : D*r ≤ 5*H := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hr)
    nlinarith only [he, show 1 ≤ H^2 by exact Nat.one_le_pow _ _ hh]
  have hu : a*b < r^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    have h := Nat.mul_lt_mul_of_pos_left hs hr
    nlinarith only [h, ht, ha, hb]
  have hu' : a+b ≤ r^2 := by
    have m : a+b ≤ a*b + 1 := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [hi,hj]
      nlinarith
    omega
  have hw : r^2 < 5*(a+b)^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    have h₁ : D*r^2 ≤ 5*(D*(a*b)+(a+b)) := by
      rw [ht]
      nlinarith only [Nat.mul_le_mul_right r hl]
    have h₂ : D*(a*b)+(a+b) < D*(a+b)^2 := by
      have z : a*b+(a+b) < (a+b)^2 := by nlinarith
      have y : a+b ≤ D*(a+b) := Nat.le_mul_of_pos_left _ hd
      nlinarith only [Nat.mul_lt_mul_of_pos_left z hd, y]
    nlinarith only [h₁, h₂]
  have g := Nat.ModEq.add_le_of_lt hc.symm hw
  have f := Nat.pow_le_pow_left hu' 2
  nlinarith only [g, f]


theorem dispersion : H1 := by
  intro n ho hn L p q D r hp hq he hl hdp
  obtain ⟨H, hh, hs, hf, hc⟩ := companion n ho hn
  change H < L at hs
  change fib n = L*H+1 at hf
  change 5*H^2 + L^2 = 5*L*H + 1 at hc
  rw [hl] at hs hf hc
  have hd : 0 < D := Nat.pos_of_mul_pos_right (hh.trans hs)
  have hr : 0 < r := Nat.pos_of_mul_pos_left (hh.trans hs)
  obtain ⟨a,ha⟩ := hdp
  have pa : p = D*a+1 := by omega
  have ha' : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at pa; omega)
  have hq' : D ∣ q-1 := by
    have e : D*a*q + (q-1) = D*r*H := by
      rw [pa,hf] at he
      rw [add_mul, one_mul] at he
      omega
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (dvd_mul_right D a) q)).mpr
      (e.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right D r) H)
  obtain ⟨b,hb⟩ := hq'
  have qb : q = D*b+1 := by omega
  have hb' : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at qb; omega)
  rw [pa,qb,hf] at he
  apply gap hd hr ha' hb' hh hs _ hc
  apply Nat.eq_of_mul_eq_mul_left hd
  nlinarith only [he]

lemma clip (S : Finset ℕ) (L t : ℕ) :
    L ∣ t * ∏ p ∈ S, Nat.gcd L (p-1) ↔ L ∣ t * ∏ p ∈ S, (p-1) := by
  induction S using Finset.induction_on generalizing t with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, ← mul_assoc, ih, mul_assoc]
    rw [mul_left_comm, mul_left_comm t (a-1)]
    exact Nat.dvd_gcd_mul_iff_dvd_mul

lemma cover {N L : ℕ} (hc : Nat.Coprime L N) :
    L ∣ N.totient ↔ L ∣ ∏ p ∈ N.primeFactors, Nat.gcd L (p-1) := by
  have hz := clip N.primeFactors L 1
  rw [one_mul, one_mul] at hz
  rw [hz, Nat.totient_eq_div_primeFactors_mul]
  have hd := Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd N)
  exact ⟨(hc.of_dvd_right hd).dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩


lemma coprime_lucas {n : ℕ} (ho : Odd n) (hn : 5 ≤ n) :
    Nat.Coprime (fib (2*(n/4)) + fib (2*(n/4)+2)) (fib n) := by
  obtain ⟨H, _, _, he, _⟩ := companion n ho hn
  rw [he, add_comm _ 1, Nat.coprime_add_mul_left_right]
  simp

/-- A large prime divisor of the Lucas number rules out every composite
Fibonacci number satisfying the totient condition, including semiprimes. -/
theorem large_prime_test (h₁ : H1) {n : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (D r : ℕ) (hd : D.Prime)
    (hl : fib (2*(n/4)) + fib (2*(n/4)+2) = D*r)
    (hlarge : 5*r^4 < D + r^2)
    (ht : (fib (2*(n/4)) + fib (2*(n/4)+2)) ∣ (fib n).totient) :
    (fib n).Prime := by
  have hc := coprime_lucas ho hn
  have hw := (cover hc).mp ht
  have hdL : D ∣ fib (2*(n/4)) + fib (2*(n/4)+2) := ⟨r, hl⟩
  obtain ⟨p,hp,hg⟩ := (hd.prime.dvd_finsetProd_iff _).mp (hdL.trans hw)
  obtain ⟨pp,⟨q,hq⟩,hne⟩ := Nat.mem_primeFactors.mp hp
  by_cases h : q = 1
  · simpa [hq, h] using pp
  have hq' : 1 < q := by
    have : q ≠ 0 := by intro e; exact hne (hq.trans (by rw [e,mul_zero]))
    omega
  exact False.elim (hlarge.not_ge (h₁ n ho hn p q D r pp.one_lt hq' hq.symm hl
    (hg.trans (Nat.gcd_dvd_right _ _))))

/-- Removing any prime divisor leaves a cofactor B with
L dividing (B-1) times its totient. This also handles repeated primes. -/
theorem cofactor {L p B : ℕ} (hp : p.Prime) (hb : 1 < B)
    (hm : L ∣ p*B-1) (ht : L ∣ (p*B).totient) :
    L ∣ (B-1)*B.totient ∧ L ≤ (B-1)^2 := by
  have hd : L ∣ (B-1)*B.totient := by
    by_cases h : p ∣ B
    · rw [Nat.totient_mul_of_prime_of_dvd hp h] at ht
      have hc : Nat.Coprime (p*B-1) (p*B) := by
        have e : p*B-1+1 = p*B := Nat.sub_add_cancel (Nat.mul_pos hp.pos (by omega))
        conv => rhs; rw [← e]
        rw [Nat.coprime_self_add_right]
        simp
      exact dvd_mul_of_dvd_right (((hc.of_dvd_left hm).of_dvd_right
        (dvd_mul_right p B)).dvd_of_dvd_mul_left ht) _
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h] at ht
      have he : (p-1)*B + (B-1) = p*B-1 := by
        rw [Nat.sub_mul, one_mul]
        have := Nat.le_mul_of_pos_left B hp.pos
        omega
      have hd := dvd_mul_of_dvd_left hm B.totient
      rw [← he, add_mul, mul_right_comm (p-1) B] at hd
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left ht B)).mpr hd
  have hh := Nat.totient_lt B hb
  exact ⟨hd, (Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.totient_pos.mpr (by omega))) hd).trans
    (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))⟩

theorem main : H1 → H2 → OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2.H2 := by
  intro h₁ h₂
  unfold H2 at h₂
  apply (h₂.union (Set.finite_Iio 5)).subset
  rintro n ⟨hp, ho, ht, hsplit⟩
  by_cases hn : 5 ≤ n
  · left
    have hnprime : ¬ (fib n).Prime := by
      intro pf
      obtain ⟨a,b,c,ha,hb,hc,he⟩ := hsplit
      have hab : 1 < a*b := by nlinarith
      rw [← he] at pf
      have := pf.eq_one_or_self_of_dvd c (dvd_mul_left c (a*b))
      have := Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < c)
      omega
    refine ⟨hp,ho,hn,hsplit,?_,?_,(cover (coprime_lucas ho hn)).mp ht⟩
    · intro D r hd hl
      by_contra! h
      exact hnprime (large_prime_test h₁ ho hn D r hd hl h ht)
    · intro p h
      obtain ⟨pp,⟨B,hB⟩,hne⟩ := Nat.mem_primeFactors.mp h
      have hb : 1 < B := by
        have h₀ : B ≠ 0 := fun e => hne (hB.trans (by rw [e,mul_zero]))
        have h₁' : B ≠ 1 := fun e => hnprime (by simpa [hB,e] using pp)
        omega
      have hm := (lucas_test n ho hn).1
      rw [hB] at ht hm ⊢
      rw [Nat.mul_div_cancel_left _ pp.pos]
      exact (cofactor pp hb hm ht).2
  · right
    exact Nat.lt_of_not_ge hn

end OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2_H2_R1
