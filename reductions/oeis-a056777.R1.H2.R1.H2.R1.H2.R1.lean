import OMAReductions.R_oeis_a056777_R1_H2_R1_H2_R1
import Mathlib

/-!
# A056777: a squarefree member and a powerful member

Credit: @Qnia28. This builds on @para1lel's `moment_products` and dyadic
calculation (#268738), @romius's formulas and reductions (#154669), and the
product bound of Roy Choudhury and Wei (arXiv:2606.10331). The elimination
and growth arguments adapt ideas in @para1lel's #356456. For background
on the odd squarefree dichotomy see Yi Yu (Zenodo 24702597, 24770888).
For the parent case with x+12 = y, @eruannaarte's `MixedMoment.large_d`
and `squarefree_weight` in #400643 also give min(p^(2a),q^(2b+1)) < ω(x).

Suppose x and y are greater than one, x is squarefree, and each prime
factor of y occurs at least twice. Assume x−y = φ(x)−φ(y) = σ(x)−σ(y) = ±12.
Write k = ω(x), P for the largest prime of y and N for its exponent.

`powerful_profile` gives k ≥ 859, P > 2^410 and N ≥ 513 in either direction.
It also gives k < (8⌊log₂(N+1)⌋+18)(N+1) and x^(2^k) ≤ k^(64·3^k).
Thus bounding N alone leaves finitely many y (`finite_largest_exponent`).
For every positive integer A, there are at most X possible y up to X^A
for all sufficiently large X (`powerful_counting`).

`main` reduces the parent step to two open cases for y = p^(2a+1) q^(2b+2).
The bounds in H1 force q < p; those in H2 force p < q. In H2 the smaller
prime has odd exponent, and `even_large` gives k ≥ 48038846, P > 2^24019371
and N ≥ 727862. Neither case has been excluded.

* `centered_moment` bounds (σ−φ)² by 4k(x²−φσ) on odd squarefree x.
  A margin for k ≥ 6 absorbs the shift. For the smaller prime power r^(j+1)
  in y, the resulting inequality (r^j+σ(r^j))² < 4k r^j implies r^j+2 ≤ k.
* `prime_separation` eliminates P^(N−1) from the two congruences modulo 2^k.
  The resulting nonzero multiple of 2^k gives 2^k < P² r^(4j).
  `joint_size` combines the ratios φ(x)/x and σ(x)/x to cancel the
  first-order terms and bound successive primes of x.
* In H1, `cutoff_859` uses the exponent residue for all 75 possible r^j ≤ 856.
  The kernel checks the witnesses modulo 2^512. For 13 ≤ k ≤ 512, interval
  bounds contradict 27N·2^k ≤ 64·3^k. For k ≥ 512 the low 510 bits already
  give N−1 ≥ 5·2^501. Larger r^j force k ≥ 859 directly.
* Conversely `unique_bases` determines both prime residues from the two
  exponents and the direction. The second table excludes N ≤ 512 in H1.
  In H2, `fifth_power_base` combines the conditions modulo 64 and 5.
* `least_prime_window` gives r^(j+2) < (minFac x)² and minFac x < r^(j+1).
  For 7², minFac x is 19 or 23. For 11², we have 3 ∤ N.
  `unshared_primes` bounds d = gcd(x,φ(x)σ(x)) by d^171 < x. At least
  ten primes of x divide neither function, and at most three divide both.
-/

namespace OMA.R_oeis_a056777_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset OMA.R_oeis_a056777_R1_H2_R1
open scoped ArithmeticFunction.sigma

private lemma product_bounds (s : Finset ℕ) (hs : ∀ r ∈ s, 3 ≤ r) :
    let n := ∏ r ∈ s, (r : ℤ)
    let f := ∏ r ∈ s, ((r : ℤ) - 1)
    let g := ∏ r ∈ s, ((r : ℤ) + 1)
    1 ≤ n ∧ (s.Nonempty → 3 ≤ n) ∧ 0 ≤ n-f ∧ 0 ≤ f+g-2*n ∧
      n-f + 2*(f+g-2*n) ≤ n^2-f*g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    have h : (3 : ℤ) ≤ r := by exact_mod_cast hs r (mem_insert_self _ _)
    obtain ⟨hn, _, ht, he, hd⟩ := ih (fun p hp => hs p (mem_insert_of_mem hp))
    let n := ∏ p ∈ s, (p : ℤ)
    have hn' : 3 ≤ (r : ℤ)*n := by nlinarith only [h, hn]
    simp only [prod_insert hr]
    refine ⟨by linarith only [hn'], fun _ => hn', ?_, ?_, ?_⟩
    · nlinarith only [hn, mul_nonneg (show 0 ≤ (r : ℤ)-1 by omega) ht]
    · nlinarith only [ht, mul_nonneg (show 0 ≤ (r : ℤ)+1 by omega) he]
    · have hr₁ : 0 ≤ (r : ℤ)^2-r-4 := by nlinarith
      have hr₂ : 0 ≤ (r : ℤ)^2-r-2 := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (r : ℤ)^2-1 by nlinarith),
        mul_nonneg hr₁ ht, mul_nonneg hr₂ he, hn]

private lemma two_factor_bound (s : Finset ℕ) (hs : ∀ r ∈ s, 3 ≤ r ∧ r%2 = 1)
    (hc : 2 ≤ s.card) :
    let n := ∏ r ∈ s, (r : ℤ)
    let f := ∏ r ∈ s, ((r : ℤ) - 1)
    let g := ∏ r ∈ s, ((r : ℤ) + 1)
    0 ≤ g-n ∧ 8*(f+g-2*n) + 2*(n-f) < n^2-f*g := by
  obtain ⟨r, hr, hr5⟩ : ∃ r ∈ s, 5 ≤ r := by
    by_contra! small
    have sub : s ⊆ {3} := fun p hp => mem_singleton.mpr (by
      have := hs p hp
      have := small p hp
      omega)
    have := card_le_card sub
    simp only [card_singleton] at this
    omega
  have h : (5 : ℤ) ≤ r := by exact_mod_cast hr5
  obtain ⟨_, hn, ht, he, hd⟩ := product_bounds (s.erase r)
    (fun p hp => (hs p (mem_of_mem_erase hp)).1)
  have hb := hn (card_pos.mp (by rw [card_erase_of_mem hr]; omega))
  rw [← insert_erase hr]
  simp only [prod_insert (notMem_erase _ _)]
  constructor
  · nlinarith only [hb, he, ht, mul_nonneg (show 0 ≤ (r : ℤ) by omega)
      (add_nonneg he ht)]
  · have hr₁ : 0 ≤ (r : ℤ)^2-2*r-15 := by nlinarith
    have hr₂ : 0 ≤ (r : ℤ)^2-4*r-5 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (r : ℤ)^2-1 by nlinarith),
      mul_nonneg hr₁ ht, mul_nonneg hr₂ he, hb]

private lemma insert_last (r k n f g : ℤ) (hr : 7 ≤ r) (hk : 0 < k)
    (hg : 0 ≤ g-n) (hd : 8*(f+g-2*n) + 2*(n-f) < n^2-f*g)
    (hm : (n-f)^2 ≤ k*(n^2-f*g)) :
    (r*n-(r-1)*f)^2 < (k+1)*((r*n)^2-(r-1)*f*((r+1)*g) -
      12*((r-1)*f+(r+1)*g-2*(r*n))) := by
  have gap : 12*((r-1)*f+(r+1)*g-2*(r*n)) < 2*(r-1)*(n^2-f*g) := by
    nlinarith only [mul_lt_mul_of_pos_left hd (show 0 < r-1 by omega),
      mul_nonneg (show 0 ≤ r-7 by omega) hg]
  apply lt_of_mul_lt_mul_left _ hk.le
  nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ (k+1)*(r-1)^2 by positivity),
    mul_lt_mul_of_pos_left gap (show 0 < k*(k+1) by positivity),
    sq_nonneg ((r-1)*(n-f)-k*n)]

/-- On an odd squarefree product of at least three primes the slack in
the second moment is strictly larger than the full cost of the shift. -/
theorem squarefree_margin {x : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 3 ≤ x.primeFactors.card) :
    let n : ℤ := x
    let f : ℤ := x.totient
    let g : ℤ := sigma 1 x
    (n-f)^2 < (x.primeFactors.card : ℤ)*(n^2-f*g-12*(f+g-2*n)) := by
  have odd (p : ℕ) (hp : p ∈ x.primeFactors) : 3 ≤ p ∧ p%2 = 1 := by
    have h := odd_prime (n := x) (p := p) (by rwa [odd_support_eq ox])
    have := h.1.two_le
    omega
  obtain ⟨r, hr, hr7⟩ : ∃ r ∈ x.primeFactors, 7 ≤ r := by
    by_contra! small
    have sub : x.primeFactors ⊆ {3, 5} := by
      intro p hp
      have := odd p hp
      have := small p hp
      simp only [mem_insert, mem_singleton]
      omega
    have := (card_le_card sub).trans (by decide : ({3, 5} : Finset ℕ).card ≤ 2)
    omega
  let s := x.primeFactors.erase r
  have ks : 2 ≤ s.card := by unfold s; rw [card_erase_of_mem hr]; omega
  have os (p : ℕ) (hp : p ∈ s) := odd p (mem_of_mem_erase hp)
  obtain ⟨hg, hd⟩ := two_factor_bound s os ks
  have hm := (OMA.R_oeis_a056777_R1_H2_R1_H2_R1.moment_products s
    (fun p hp => (show 1 ≤ 3 by decide).trans (os p hp).1)).2
  obtain ⟨hf, hg'⟩ := squarefree_products hs
  have n : (x : ℤ) = ∏ p ∈ x.primeFactors, (p : ℤ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  have f : (x.totient : ℤ) = ∏ p ∈ x.primeFactors, ((p : ℤ)-1) := by
    rw [hf, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,
      Nat.cast_one])
  have g : (sigma 1 x : ℤ) = ∏ p ∈ x.primeFactors, ((p : ℤ)+1) := by
    rw [hg', Nat.cast_prod]; push_cast; rfl
  dsimp only
  rw [n, f, g, ← insert_erase hr]
  simp only [prod_insert (notMem_erase _ _), card_insert_of_notMem (notMem_erase _ _),
    Nat.cast_add, Nat.cast_one]
  exact insert_last r s.card _ _ _ (by omega) (by omega) hg hd hm

/-- The same coefficient k works for the product defect at *either* endpoint. -/
theorem sharp_shift {x y : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 3 ≤ x.primeFactors.card)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    ((y : ℤ)-y.totient)^2 < (x.primeFactors.card : ℤ)*((y : ℤ)^2-y.totient*(sigma 1 y : ℤ)) := by
  have eq : (y : ℤ)-y.totient = (x : ℤ)-x.totient := by rcases pair with h|h <;> omega
  rw [eq]
  apply (squarefree_margin hs ox hc).trans_le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hl : 2*(x : ℤ) ≤ x.totient + (sigma 1 x : ℤ) := by exact_mod_cast sum_lower hs.ne_zero
  rcases pair with ⟨h, f, g⟩ | ⟨h, f, g⟩
  · rw [f, g, ← h]; push_cast; exact le_of_eq (by ring)
  · rw [f, g, ← h] at hl ⊢
    push_cast at hl ⊢
    linarith

/-- Exact defect for two prime powers, retaining the subtracted unit and
using k instead of 2k in the test of #268738. -/
theorem exponent_bound {x y p q i j : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 3 ≤ x.primeFactors.card) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    p^i*q^j*(p+q-1)^2 + x.primeFactors.card <
      x.primeFactors.card*(p^i*p^2+q^j*q^2) := by
  let u := p^i
  let v := q^j
  let k := x.primeFactors.card
  have huv : 0 < u*v := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have cp := ((Nat.coprime_primes hp hq).mpr hne).pow_left (i+1) |>.pow_right (j+1)
  have t : y.totient + u*v*(p+q-1) = y := by
    rw [hy, Nat.totient_mul cp, Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq,
      pow_succ p i, pow_succ q j]
    have h : (p-1)*(q-1)+(p+q-1) = p*q := by
      nlinarith [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hq.one_le,
        Nat.sub_add_cancel (show 1 ≤ p+q by have := hp.one_le; omega)]
    change u*(p-1)*(v*(q-1))+u*v*(p+q-1) = u*p*(v*q)
    nlinarith only [congrArg (fun n : ℕ => u*v*n) h]
  have d : y^2 + u*v = y.totient*sigma 1 y + u*v*(u*p^2+v*q^2) := by
    rw [hy, Nat.totient_mul cp, isMultiplicative_sigma.map_mul_of_coprime cp]
    have h1 : (p^(i+1)).totient*sigma 1 (p^(i+1)) + u = (u*p)^2 := by
      rw [power_product hp i, pow_succ]; rfl
    have h2 : (q^(j+1)).totient*sigma 1 (q^(j+1)) + v = (v*q)^2 := by
      rw [power_product hq j, pow_succ]; rfl
    rw [show (p^(i+1)*q^(j+1))^2 = (u*p)^2*(v*q)^2 by rw [mul_pow, pow_succ p, pow_succ q]]
    nlinarith only [congrArg₂ (· * ·) h1 h2, congrArg (fun n : ℕ => v*n) h1,
      congrArg (fun n : ℕ => u*n) h2]
  have bound := sharp_shift hs ox hc pair
  rw [show (y : ℤ)-y.totient = (↑(u*v*(p+q-1)) : ℤ) by omega, mul_sub,
    lt_sub_iff_add_lt] at bound
  have h : (u*v*(p+q-1))^2 + k*(y.totient*sigma 1 y) < k*y^2 := by
    unfold k
    exact_mod_cast bound
  apply lt_of_mul_lt_mul_left _ huv.le
  change u*v*(u*v*(p+q-1)^2 + k) < u*v*(k*(u*p^2+v*q^2))
  nlinarith only [h, congrArg (fun n : ℕ => k*n) d]

theorem small_power {p q u v k : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : u*v*(p+q-1)^2 + k < k*(u*p^2+v*q^2)) : min u v < k := by
  by_contra! big
  obtain ⟨hku, hkv⟩ := le_min_iff.mp big
  have gap : p^2+q^2 ≤ (p+q-1)^2 := by
    nlinarith [show p+q-1+1 = p+q by omega, Nat.mul_le_mul hp hq,
      Nat.mul_le_mul_left p hq, Nat.mul_le_mul_left q hp]
  nlinarith only [h, Nat.mul_le_mul_left (u*v) gap,
    Nat.mul_le_mul_right (u*p^2) hkv, Nat.mul_le_mul_right (v*q^2) hku, Nat.zero_le k]

/-- For the repeated-prime case the squarefree member has at least eight
prime factors, or at least 344 when the even exponent is at least four. -/
theorem factor_counts {x y p q a b : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 3 ≤ x.primeFactors.card) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp11 : 11 ≤ p) (hq7 : 7 ≤ q) (ha : 2 ≤ a) (hy : y = p^(2*a+1)*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    min (p^(2*a)) (q^(2*b+1)) < x.primeFactors.card ∧
    8 ≤ x.primeFactors.card ∧ (1 ≤ b → 344 ≤ x.primeFactors.card) := by
  have h := exponent_bound (i := 2*a) (j := 2*b+1) hs ox hc hp hq hne hy pair
  have small := small_power hp.two_le hq.two_le h
  have hu : 11^4 ≤ p^(2*a) :=
    (Nat.pow_le_pow_left hp11 4).trans (Nat.pow_le_pow_right hp.pos (by omega))
  have hv : 7 ≤ q^(2*b+1) := by
    exact hq7.trans (by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ 2*b+1 by omega))
  refine ⟨small, by omega, ?_⟩
  intro hb
  have hv' : 7^3 ≤ q^(2*b+1) :=
    (Nat.pow_le_pow_left hq7 3).trans (Nat.pow_le_pow_right hq.pos (by omega))
  omega

/- In increasing order, consecutive odd factors are at least two apart.
Consequently (r-1)(g-f) ≥ 2kg just before inserting r. This controls the
cross term for (g-f)², leaving a reserve w in the defect. -/
private lemma centered_insert (r k n f g w : ℤ) (hk : 0 < k) (hr : 3 ≤ r)
    (hfg : f ≤ g) (hsep : 2*k*g ≤ (r-1)*(g-f))
    (hm : (g-f)^2 + 4*k*w ≤ 4*k*(n^2-f*g)) :
    ((r+1)*g-(r-1)*f)^2 + 4*(k+1)*((r^2-1)*w + (n^2-f*g)) ≤
      4*(k+1)*((r*n)^2-(r-1)*f*((r+1)*g)) := by
  have h₁ := sub_nonneg.mpr hsep
  have h₂ : 0 ≤ (r+1)*(g-f)-2*k*f := by
    nlinarith only [h₁, mul_nonneg (show 0 ≤ k+1 by omega) (sub_nonneg.mpr hfg)]
  apply le_of_mul_le_mul_left _ hk
  nlinarith only [mul_nonneg h₁ h₂, mul_le_mul_of_nonneg_left hm
    (mul_nonneg (show 0 ≤ k+1 by omega) (show 0 ≤ r^2-1 by nlinarith))]

private lemma centered_products (s : Finset ℕ) (ho : ∀ p ∈ s, 3 ≤ p ∧ p%2 = 1)
    (b : ℤ) (hb : 2 ≤ b) (cap : ∀ p ∈ s, (p : ℤ)+1 ≤ b) :
    let n := ∏ p ∈ s, (p : ℤ)
    let f := ∏ p ∈ s, ((p : ℤ)-1)
    let g := ∏ p ∈ s, ((p : ℤ)+1)
    let k : ℤ := s.card
    let d := n^2-f*g
    ∃ w : ℤ, 0 ≤ w ∧ (g-f)^2 + 4*k*w ≤ 4*k*d ∧
      2*k+2 ≤ b ∧ 0 ≤ g ∧ f ≤ g ∧ 2*k*g ≤ b*(g-f) ∧ 0 ≤ d ∧
      (1 ≤ k → g ≤ b*d) ∧ (2 ≤ k → g ≤ d) ∧
      (3 ≤ k → g ≤ b*w) ∧ (4 ≤ k → g ≤ w) ∧ (6 ≤ k → 12*g ≤ w) := by
  induction s using induction_on_max generalizing b with
  | empty => exact ⟨0, by simp [hb]⟩
  | insert r s top ih =>
    obtain ⟨hr, or'⟩ := ho r (mem_insert_self _ _)
    have hr' : (3 : ℤ) ≤ r := by omega
    have hbr := cap r (mem_insert_self _ _)
    have os (p : ℕ) (hp : p ∈ s) := ho p (mem_insert_of_mem hp)
    have prev (p : ℕ) (hp : p ∈ s) : (p : ℤ)+1 ≤ (r : ℤ)-1 := by
      have := os p hp
      have := top p hp
      omega
    have nr : r ∉ s := fun h => (top r h).false
    simp only [prod_insert nr, card_insert_of_notMem nr, Nat.cast_add, Nat.cast_one]
    by_cases zero : s = ∅
    · subst s
      refine ⟨0, ?_⟩
      simp only [prod_empty, card_empty, Nat.cast_zero, zero_add, mul_one,
        show (r : ℤ)^2-((r : ℤ)-1)*((r : ℤ)+1) = 1 by ring]
      constructor
      · exact le_rfl
      constructor
      · linarith
      refine ⟨by omega, by omega, by omega, by linarith, by omega,
        by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨w, hw, hm, size, hg, hfg, sep, hd, one, two, three, four, _⟩ :=
      ih os (r-1) (by omega) prev
    let n := ∏ p ∈ s, (p : ℤ)
    let f := ∏ p ∈ s, ((p : ℤ)-1)
    let g := ∏ p ∈ s, ((p : ℤ)+1)
    let k : ℤ := s.card
    let d := n^2-f*g
    have hk : 0 < k := by
      unfold k
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr zero)
    have rr : 0 ≤ (r : ℤ)^2-1 := by nlinarith
    have dg : ((r : ℤ)+1)*g ≤ ((r : ℤ)^2-1)*d := by
      nlinarith only [mul_le_mul_of_nonneg_left (one hk) (show 0 ≤ (r : ℤ)+1 by omega)]
    have dg' : ((r : ℤ)+1)*g ≤ ((r : ℤ)*n)^2-((r : ℤ)-1)*f*((r+1)*g) := by
      unfold d at dg
      nlinarith only [dg, sq_nonneg n]
    have gg := mul_nonneg (show 0 ≤ (r : ℤ)+1 by omega) hg
    have next : ((r : ℤ)-1)*f ≤ (r+1)*g := by
      nlinarith only [hg, mul_le_mul_of_nonneg_left hfg (show 0 ≤ (r : ℤ)-1 by omega)]
    refine ⟨((r : ℤ)^2-1)*w + d, add_nonneg (mul_nonneg rr hw) hd,
      centered_insert r k n f g w hk hr' hfg sep hm, by omega, gg, next,
      ?_, gg.trans dg', ?_, fun _ => dg', ?_, ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_left sep (show 0 ≤ (r : ℤ)+1 by omega)
      nlinarith only [h, mul_le_mul_of_nonneg_right hbr (sub_nonneg.mpr next)]
    · intro _
      exact dg'.trans (le_mul_of_one_le_left (gg.trans dg') (by omega))
    · intro hk'
      have hw' : g ≤ ((r : ℤ)^2-1)*w+d := (two (by omega)).trans
        (le_add_of_nonneg_left (mul_nonneg rr hw))
      exact mul_le_mul hbr hw' hg (by omega)
    · intro hk'
      nlinarith only [hd, mul_le_mul_of_nonneg_left (three (by omega))
        (show 0 ≤ (r : ℤ)+1 by omega)]
    · intro hk'
      have r13 : (13 : ℤ) ≤ r := by omega
      have enough : 12*((r : ℤ)+1) ≤ (r : ℤ)^2-1 := by nlinarith
      exact (show 12*(((r : ℤ)+1)*g) = 12*((r : ℤ)+1)*g by ring).le.trans
        ((mul_le_mul enough (four (by omega)) hg rr).trans (le_add_of_nonneg_right hd))

/-- The centered squarefree estimate uses the full difference σ-φ.
For at least six primes it also absorbs the jump in either direction. -/
theorem centered_moment {x : ℕ} (hs : Squarefree x) (ox : x%2 = 1) :
    let n : ℤ := x
    let f : ℤ := x.totient
    let g : ℤ := sigma 1 x
    let k : ℤ := x.primeFactors.card
    (g-f)^2 ≤ 4*k*(n^2-f*g) ∧
      (6 ≤ k → (g-f)^2 + 48*k*g ≤ 4*k*(n^2-f*g)) := by
  have odd (p : ℕ) (hp : p ∈ x.primeFactors) : 3 ≤ p ∧ p%2 = 1 := by
    have h := odd_prime (n := x) (p := p) (by rwa [odd_support_eq ox])
    have := h.1.two_le
    omega
  have cap (p : ℕ) (hp : p ∈ x.primeFactors) : (p : ℤ)+1 ≤ (x : ℤ)+2 := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
    omega
  obtain ⟨w, hw, hm, _, _, _, _, _, _, _, _, _, large⟩ :=
    centered_products x.primeFactors odd (x+2) (by omega) cap
  obtain ⟨hf, hg⟩ := squarefree_products hs
  have n : (x : ℤ) = ∏ p ∈ x.primeFactors, (p : ℤ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  have f : (x.totient : ℤ) = ∏ p ∈ x.primeFactors, ((p : ℤ)-1) := by
    rw [hf, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,
      Nat.cast_one])
  have g : (sigma 1 x : ℤ) = ∏ p ∈ x.primeFactors, ((p : ℤ)+1) := by
    rw [hg, Nat.cast_prod]; push_cast; rfl
  dsimp only
  rw [n, f, g]
  have hk : 0 ≤ 4*(x.primeFactors.card : ℤ) := by positivity
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg hk hw)).trans hm
  · intro hk6
    nlinarith only [hm, mul_le_mul_of_nonneg_left (large hk6) hk]

private lemma shift_data {x y : ℕ} (hs : Squarefree x)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    (sigma 1 y : ℤ)-y.totient = (sigma 1 x : ℤ)-x.totient ∧
    (x : ℤ)^2-x.totient*(sigma 1 x : ℤ)-12*(sigma 1 x : ℤ) ≤
      (y : ℤ)^2-y.totient*(sigma 1 y : ℤ) := by
  constructor
  · rcases pair with h|h <;> omega
  · have le : (x.totient : ℤ) ≤ x := by exact_mod_cast Nat.totient_le x
    have hl : 2*(x : ℤ) ≤ x.totient + (sigma 1 x : ℤ) := by exact_mod_cast sum_lower hs.ne_zero
    rcases pair with ⟨hxy, f, g⟩ | ⟨hxy, f, g⟩
    · rw [f, g, ← hxy]; push_cast; linarith
    · rw [f, g, ← hxy] at hl ⊢
      push_cast at hl ⊢
      linarith

theorem centered_shift {x y : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 6 ≤ x.primeFactors.card)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    ((sigma 1 y : ℤ)-y.totient)^2 ≤
      4*(x.primeFactors.card : ℤ)*((y : ℤ)^2-y.totient*(sigma 1 y : ℤ)) := by
  have h := (centered_moment hs ox).2 (by exact_mod_cast hc)
  obtain ⟨eq, bound⟩ := shift_data hs pair
  rw [eq]
  nlinarith only [h, mul_le_mul_of_nonneg_left bound
    (show 0 ≤ (x.primeFactors.card : ℤ) by positivity)]

private lemma power_data {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (p^(i+1)).totient + p^i = p^(i+1) ∧
    sigma 1 (p^(i+1)) = p^(i+1) + sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.totient_prime_pow_succ hp, ← mul_add_one, Nat.sub_add_cancel hp.one_le, pow_succ]
  · rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, sum_range_succ, add_comm]
  · have := sum_lower (v := p^i) (pow_ne_zero _ hp.ne_zero)
    have := Nat.totient_le (p^i)
    omega

/-- At least one local ratio (u+σ(u))²/(4u), for u = p^i or q^j,
is strictly smaller than the number of prime factors of x. -/
theorem local_test {x y p q i j : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 6 ≤ x.primeFactors.card) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    (p^i+sigma 1 (p^i))^2 < 4*x.primeFactors.card*p^i ∨
    (q^j+sigma 1 (q^j))^2 < 4*x.primeFactors.card*q^j := by
  let A := p^(i+1)
  let B := q^(j+1)
  let u := p^i
  let v := q^j
  let U := sigma 1 u
  let V := sigma 1 v
  let k := x.primeFactors.card
  have cp : A.Coprime B := ((Nat.coprime_primes hp hq).mpr hne).pow_left _ |>.pow_right _
  obtain ⟨fa, ga, ua⟩ := power_data hp i
  obtain ⟨fb, gb, vb⟩ := power_data hq j
  have width : A*(v+V)+B*(u+U) + y.totient ≤ sigma 1 y := by
    rw [hy, Nat.totient_mul cp, isMultiplicative_sigma.map_mul_of_coprime cp, ga, gb]
    change A.totient + u = A at fa
    change B.totient + v = B at fb
    change u ≤ U at ua
    change v ≤ V at vb
    change A*(v+V)+B*(u+U) + A.totient*B.totient ≤ (A+U)*(B+V)
    nlinarith only [Nat.mul_le_mul ua vb, congrArg₂ (· * ·) fa fb,
      congrArg (fun z => z*v) fa, congrArg (fun z => z*u) fb]
  have d : y^2+u*v = y.totient*sigma 1 y + A^2*v+B^2*u := by
    rw [hy, Nat.totient_mul cp, isMultiplicative_sigma.map_mul_of_coprime cp, mul_pow]
    have ha : A.totient*sigma 1 A + u = A^2 := power_product hp i
    have hb : B.totient*sigma 1 B + v = B^2 := power_product hq j
    change A^2*B^2+u*v = A.totient*B.totient*(sigma 1 A*sigma 1 B)+A^2*v+B^2*u
    rw [← ha, ← hb]
    ring
  have w : (↑(A*(v+V)+B*(u+U)) : ℤ) ≤ (sigma 1 y : ℤ)-y.totient :=
    le_sub_iff_add_le.mpr (by exact_mod_cast width)
  have h := (pow_le_pow_left₀ (by positivity) w 2).trans (centered_shift hs ox hc pair)
  rw [mul_sub, le_sub_iff_add_le] at h
  have hn : (A*(v+V)+B*(u+U))^2 + 4*k*(y.totient*sigma 1 y) ≤ 4*k*y^2 := by
    unfold k
    exact_mod_cast h
  by_contra! bad
  change 4*k*u ≤ (u+U)^2 ∧ 4*k*v ≤ (v+V)^2 at bad
  have hu : 0 < u := pow_pos hp.pos _
  have hv : 0 < v := pow_pos hq.pos _
  have hk : 0 < k := by unfold k; omega
  nlinarith only [hn, congrArg (fun n : ℕ => 4*k*n) d,
    Nat.mul_le_mul_left (A^2) bad.2, Nat.mul_le_mul_left (B^2) bad.1,
    show 0 < 4*k*(u*v) by positivity, Nat.zero_le (A*(v+V)*(B*(u+U)))]

theorem local_counts {p i k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hi : 1 ≤ i)
    (test : (p^i+sigma 1 (p^i))^2 < 4*k*p^i) :
    sigma 1 (p^i) < k ∧ p+2 ≤ k ∧ (3 ≤ i → 403 ≤ k) ∧
    (11 ≤ p → 4 ≤ i → 16142 ≤ k) := by
  have lt : sigma 1 (p^i) < k := by
    by_contra! ge
    nlinarith only [test, Nat.mul_le_mul_right (p^i) ge,
      sq_nonneg ((p : ℤ)^i-(sigma 1 (p^i) : ℤ))]
  have big := (power_data hp i).2.2.trans_lt lt
  have two : p+2 ≤ k := by
    have le : p ≤ p^i := by simpa using Nat.pow_le_pow_right hp.pos hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [Nat.succ_eq_add_one] at le lt
    rw [(power_data hp j).2.1] at lt
    have := sigma_pos 1 (p^j) (pow_ne_zero _ hp.ne_zero)
    omega
  refine ⟨lt, two, ?_, ?_⟩
  · intro hi3
    by_cases h : 8 ≤ p
    · have := (Nat.pow_le_pow_left h 3).trans (Nat.pow_le_pow_right hp.pos hi3)
      omega
    by_cases h' : 4 ≤ i
    · have := (Nat.pow_le_pow_left hp7 4).trans (Nat.pow_le_pow_right hp.pos h')
      omega
    have : p = 7 := by omega
    have : i = 3 := by omega
    subst p i
    rw [sigma_one_apply_prime_pow hp] at test
    norm_num [sum_range_succ] at test
    omega
  · intro hp11 hi4
    by_cases h : 12 ≤ p
    · have := (Nat.pow_le_pow_left h 4).trans (Nat.pow_le_pow_right hp.pos hi4)
      omega
    by_cases h' : 5 ≤ i
    · have := (Nat.pow_le_pow_left hp11 5).trans (Nat.pow_le_pow_right hp.pos h')
      omega
    have : p = 11 := by omega
    have : i = 4 := by omega
    subst p i
    rw [sigma_one_apply_prime_pow hp] at test
    norm_num [sum_range_succ] at test
    omega

/-- No parity restriction on a and no residue conditions on p and q
are needed for these exclusions. The two orders of x and y are allowed. -/
theorem strengthened_counts {x y p q a b : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 3 ≤ x.primeFactors.card) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp11 : 11 ≤ p) (hq7 : 7 ≤ q) (ha : 2 ≤ a) (hy : y = p^(2*a+1)*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    min (sigma 1 (p^(2*a))) (sigma 1 (q^(2*b+1))) < x.primeFactors.card ∧
    9 ≤ x.primeFactors.card ∧ (1 ≤ b → 403 ≤ x.primeFactors.card) := by
  have h8 := (factor_counts hs ox hc hp hq hne hp11 hq7 ha hy pair).2.1
  rcases local_test (i := 2*a) (j := 2*b+1) hs ox (by omega) hp hq hne hy pair with h|h
  · obtain ⟨l, _, _, count⟩ := local_counts hp (by omega) (by omega) h
    have := count hp11 (by omega)
    exact ⟨(min_le_left _ _).trans_lt l, by omega, by omega⟩
  · obtain ⟨l, least, count, _⟩ := local_counts hq hq7 (by omega) h
    exact ⟨(min_le_right _ _).trans_lt l, by omega, fun _ => count (by omega)⟩

/- Eliminate the entire p-power from the two jumps, in the spirit of
@para1lel's #356456. The surviving expression is nonzero modulo q. -/
private lemma multiple_gap {m P Q R F G f g : ℕ} (hf : m ∣ F) (hg : m ∣ G)
    (ne : P*F ≠ Q*G) (eq : P*f = Q*g + R)
    (jumps : (F = f+12 ∧ G = g+12) ∨ (f = F+12 ∧ g = G+12)) :
    m ≤ R+12*(P+Q) := by
  have both : P*F ≤ Q*G+(R+12*(P+Q)) ∧ Q*G ≤ P*F+(R+12*(P+Q)) := by
    rcases jumps with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
      constructor <;> nlinarith
    · rw [h, h'] at eq
      constructor <;> nlinarith
  have h₁ := dvd_mul_of_dvd_right hf P
  have h₂ := dvd_mul_of_dvd_right hg Q
  rcases lt_or_gt_of_ne ne with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₂ h₁)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₁ h₂)
    omega

private lemma gap_congruence {m P Q R F G f g : ℕ} (hf : m ∣ F) (hg : m ∣ G)
    (eq : P*f = Q*g + R)
    (jumps : (F = f+12 ∧ G = g+12) ∨ (f = F+12 ∧ g = G+12)) :
    R+12*P ≡ 12*Q [MOD m] ∨ R+12*Q ≡ 12*P [MOD m] := by
  have same : P*F ≡ Q*G [MOD m] :=
    (dvd_mul_of_dvd_right hf P).modEq_zero_nat.trans (dvd_mul_of_dvd_right hg Q).zero_modEq_nat
  rcases jumps with ⟨h, h'⟩ | ⟨h, h'⟩
  · left
    apply Nat.ModEq.add_left_cancel' (Q*g)
    rw [show Q*g+(R+12*P) = P*F by rw [h]; nlinarith only [eq],
      show Q*g+12*Q = Q*G by rw [h']; ring]
    exact same
  · right
    apply Nat.ModEq.add_left_cancel' (Q*G)
    rw [h, h'] at eq
    rw [show Q*G+(R+12*Q) = P*F+12*P by nlinarith only [eq]]
    exact same.add_right _

private lemma gap_upper {p a v b S : ℕ} (hp : 7 ≤ p) (ha : a ≤ p) (hv : 7 ≤ v)
    (hb : b ≤ v^2) (hS : S ≤ 2*v^2) (hbS : b*S ≤ v^4) :
    a*b*S + 12*(p^2*S+a^2*b) < p^2*v^4 := by
  have bound : a*b*S + 12*(p^2*S+a^2*b) ≤ p*v^4+36*(p^2*v^2) := by
    nlinarith only [Nat.mul_le_mul ha hbS, Nat.mul_le_mul_left (p^2) hS,
      Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hb]
  have h₁ : 7*p*v^4 ≤ p^2*v^4 := by
    nlinarith only [Nat.mul_le_mul_right (p*v^4) hp]
  have h₂ : 49*(p^2*v^2) ≤ p^2*v^4 := by
    nlinarith only [Nat.mul_le_mul_right (p^2*v^2) (Nat.pow_le_pow_left hv 2)]
  have hp' : 0 < p := by omega
  have hv' : 0 < v := by omega
  nlinarith only [bound, h₁, h₂, show 0 < p*v^4 by positivity]

private lemma dyadic_pair {x : ℕ} (hs : Squarefree x) (ox : x%2 = 1) :
    2^x.primeFactors.card ∣ x.totient ∧ 2^x.primeFactors.card ∣ sigma 1 x := by
  have df := two_power_totient x
  rw [odd_support_eq ox] at df
  refine ⟨df, ?_⟩
  rw [(squarefree_products hs).2]
  apply product_even_power
  intro r hr
  have := (odd_prime (n := x) (p := r) (by rwa [odd_support_eq ox])).2
  omega

/-- This bound does not involve i. It applies in both orientations, so
it bounds the *other prime* once a reduced prime power is small. -/
theorem prime_separation {x y p q i j : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp7 : 7 ≤ p) (hq7 : 7 ≤ q)
    (hj : 1 ≤ j) (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    2^x.primeFactors.card < p^2*(q^j)^4 ∧
    let b := (q^(j+1)).totient
    let S := sigma 1 (q^(j+1))
    let R := (p-1)*b*S
    R+12*(p^2*S) ≡ 12*((p-1)^2*b) [MOD 2^x.primeFactors.card] ∨
    R+12*((p-1)^2*b) ≡ 12*(p^2*S) [MOD 2^x.primeFactors.card] := by
  let a := p-1
  let v := q^j
  let z := q^(j+1)
  let b := z.totient
  let S := sigma 1 z
  have qv : q ≤ v := by simpa [v] using Nat.pow_le_pow_right hq.pos hj
  have zv : z ≤ v^2 := by rw [show z = v*q from pow_succ q j, sq]; gcongr
  have bz : b ≤ z := Nat.totient_le _
  have s₂ : S ≤ 2*z := by
    have geom : S*(q-1)+1 = z*q := by
      simpa only [S, z, pow_succ q (j+1)] using geometric_product hq (j+1)
    by_contra! gt
    nlinarith only [geom, Nat.mul_le_mul_left z (show q ≤ 2*(q-1) by omega),
      Nat.mul_le_mul_right (q-1) gt.le]
  have bs : b*S ≤ v^4 := by
    rw [show v^4 = (v^2)^2 by ring]
    exact (product_upper z).trans (Nat.pow_le_pow_left zv 2)
  have cp := ((Nat.coprime_primes hp hq).mpr hne).pow_left (i+1) |>.pow_right (j+1)
  have fy : y.totient = p^i*a*b := by
    rw [hy, Nat.totient_mul cp, Nat.totient_prime_pow_succ hp]
  have gy : sigma 1 y = sigma 1 (p^(i+1))*S := by
    rw [hy, isMultiplicative_sigma.map_mul_of_coprime cp]
  have cancel : p^2*S*y.totient = a^2*b*sigma 1 y + a*b*S := by
    have geom : sigma 1 (p^(i+1))*a+1 = p^i*p^2 := by
      rw [← pow_add]
      exact geometric_product hp (i+1)
    rw [fy, gy]
    nlinarith only [congrArg (fun n : ℕ => a*b*S*n) geom]
  have qb : q ∣ b := by
    unfold b z
    rw [Nat.totient_prime_pow_succ hq]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega : j ≠ 0)) _
  have qs : ¬ q ∣ S := by
    intro h
    have geom : S*(q-1)+1 = q^(j+1+1) := geometric_product hq (j+1)
    have hd : q ∣ S*(q-1)+1 := geom.symm ▸ dvd_pow_self q (by omega : j+1+1 ≠ 0)
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h (q-1))).mpr hd)
  have qf : ¬ q ∣ x.totient := by
    intro h
    have qy : q ∣ y.totient := by rw [fy]; exact dvd_mul_of_dvd_right qb _
    have bad : q ∣ 12 := by
      rcases pair with ⟨_, f, _⟩ | ⟨_, f, _⟩
      · rw [f] at qy
        exact (Nat.dvd_add_iff_right h).mpr qy
      · rw [f] at h
        exact (Nat.dvd_add_iff_right qy).mpr h
    rcases hq.dvd_mul.mp (show q ∣ 3*4 from bad) with h3 | h4
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4; omega
  have ne : p^2*S*x.totient ≠ a^2*b*sigma 1 x := by
    intro eq
    have hd : q ∣ p^2*S*x.totient := by
      rw [eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right qb _) _
    have qp := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp ((hq.dvd_mul.mp hd).resolve_right qf)).resolve_right qs)
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp qp).symm
  obtain ⟨df, dg⟩ := dyadic_pair hs ox
  have jumps : (x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12) ∨
      (y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) := by
    rcases pair with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  exact ⟨(multiple_gap df dg ne cancel jumps).trans_lt
    (gap_upper hp7 (Nat.sub_le p 1) (hq7.trans qv) (bz.trans zv)
      (s₂.trans (Nat.mul_le_mul_left 2 zv)) bs), gap_congruence df dg cancel jumps⟩

private lemma exp_tail {k n c d : ℕ} (hn : 10 ≤ n) (hk : n ≤ k) (hc : c ≤ 6)
    (base : d*n^c ≤ 2^n) : d*k^c ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ k h ih =>
    have step : (k+1)^c ≤ 2*k^c := by
      have h₁ := Nat.pow_le_pow_left (show 10*(k+1) ≤ 11*k by omega) c
      rw [mul_pow, mul_pow] at h₁
      have h₂ : 11^c ≤ 2*10^c := by interval_cases c <;> decide
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 10^c by positivity)
      nlinarith only [h₁, Nat.mul_le_mul_right (k^c) h₂]
    rw [pow_succ 2 k]
    nlinarith only [Nat.mul_le_mul_left d step, ih]

private lemma other_prime {k p u n L : ℕ} (sep : 2^k < p^2*u^4)
    (small : u ≤ k) (hn : 10 ≤ n) (hk : n ≤ k)
    (base : L^2*n^4 ≤ 2^n) : L < p := by
  by_contra! le
  have h := exp_tail hn hk (by decide : 4 ≤ 6) base
  exact (not_le_of_gt sep) ((Nat.mul_le_mul (Nat.pow_le_pow_left le 2)
    (Nat.pow_le_pow_left small 4)).trans h)

private lemma above_count {k p u : ℕ} (sep : 2^k < p^2*u^4)
    (small : u ≤ k) (hp : 659 ≤ p) : k+13 ≤ p := by
  by_contra! le
  have h := exp_tail (by decide : 10 ≤ 32) (by omega : 32 ≤ k) (by decide : 6 ≤ 6)
    (by decide : 4*32^6 ≤ 2^32)
  have lower := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : p ≤ 2*k) 2)
    (Nat.pow_le_pow_left small 4)
  exact not_le_of_gt sep (lower.trans (by nlinarith only [h]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma square_cutoff {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp11 : 11 ≤ p) (hq7 : 7 ≤ q) (hp8 : p%8 = 3) (hq4 : q%4 = 3)
    (hk : 13 ≤ k) (small : q+2 ≤ k) (sep : 2^k < p^2*q^4)
    (cong : let b := (q^2).totient
            let S := sigma 1 (q^2)
            let R := (p-1)*b*S
            R+12*(p^2*S) ≡ 12*((p-1)^2*b) [MOD 2^k] ∨
            R+12*((p-1)^2*b) ≡ 12*(p^2*S) [MOD 2^k]) : 5227 ≤ p := by
  by_contra! low
  have lim : k < 47 := by
    by_contra! big
    have := other_prime sep (by omega) (by decide : 10 ≤ 47) big
      (by decide : 5226^2*47^4 ≤ 2^47)
    omega
  have sieve : ∀ i : Fin 653, ∀ j : Fin 11,
      let P := 8*i.val+3
      let Q := 4*j.val+3
      let B := Q*(Q-1)
      let S := Q^2+Q+1
      let R := (P-1)*B*S
      11 ≤ P → 7 ≤ Q → Q.Prime →
      (R+12*(P^2*S) ≡ 12*((P-1)^2*B) [MOD 2^max 13 (Q+2)] ∨
       R+12*((P-1)^2*B) ≡ 12*(P^2*S) [MOD 2^max 13 (Q+2)]) → ¬ P.Prime := by
    decide +kernel
  have excl := sieve ⟨p/8, by omega⟩ ⟨q/4, by omega⟩
  dsimp only at excl cong
  rw [show 8*(p/8)+3 = p by omega, show 4*(q/4)+3 = q by omega] at excl
  have f : (q^2).totient = q*(q-1) := by simpa using Nat.totient_prime_pow_succ hq 1
  have g : sigma 1 (q^2) = q^2+q+1 := by
    rw [sigma_one_apply_prime_pow hq]
    norm_num [sum_range_succ]
    ring
  rw [f, g] at cong
  apply excl hp11 hq7 hq _ hp
  exact cong.imp (fun h => h.of_dvd (Nat.pow_dvd_pow _ (max_le hk small)))
    (fun h => h.of_dvd (Nat.pow_dvd_pow _ (max_le hk small)))

/- Bound the size of x by adjoining its prime factors in increasing order.
This adapts the growth argument in #356456 to both orders of the endpoints.
For every partial product d, coprimality prevents M φ(d) = A d, even
when the shift has the opposite sign. -/
private lemma product_loss (s : Finset ℕ) (r : ℕ) (hr : 1 ≤ r)
    (lo : ∀ t ∈ s, r ≤ t) :
    let z := ∏ t ∈ s, t
    let g := ∏ t ∈ s, (t-1)
    g ≤ z ∧ r*z ≤ s.card*z + r*g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    obtain ⟨hg, hl⟩ := ih (fun a ha => lo a (mem_insert_of_mem ha))
    have rt := lo t (mem_insert_self _ _)
    have et : t-1+1 = t := by omega
    simp only [prod_insert ht, card_insert_of_notMem ht]
    refine ⟨Nat.mul_le_mul (Nat.sub_le _ _) hg, ?_⟩
    nlinarith only [Nat.mul_le_mul_left t hl, Nat.mul_le_mul rt hg,
      congrArg (fun z => z*r*(∏ a ∈ s, (a-1))) et]

private lemma next_bound {A M d f z g r k L : ℕ} (ha : 0 < A) (hlt : A < M)
    (hd : 0 < d) (hf : f ≤ d) (co : M.Coprime d) (hz : 0 < z) (hr : r ≤ z)
    (hg : g ≤ z) (loss : r*z ≤ k*z+r*g)
    (lo : M*(f*g) ≤ A*(d*z)+12*M) (hi : L*(A*(d*z)) ≤ L*(M*(f*g)+12*M)+M*(d*z)) :
    min L r ≤ M*(k+13)*d := by
  have ne : M*f ≠ A*d := by
    intro eq
    have h : M ∣ A*d := by rw [← eq]; exact dvd_mul_right _ _
    exact hlt.not_ge (Nat.le_of_dvd ha (co.dvd_of_dvd_mul_right h))
  rcases lt_or_gt_of_ne ne with h|h
  · have lim : L*z ≤ L*(12*M) + M*(d*z) := by
      nlinarith only [hi, Nat.mul_le_mul_right (L*z) (show M*f+1 ≤ A*d from h),
        Nat.mul_le_mul_left (L*M*f) hg]
    by_contra! large
    obtain ⟨hL, hr'⟩ := lt_min_iff.mp large
    have lower : M*d*13 < L := by nlinarith
    have upper : M*13 < z := by nlinarith [Nat.mul_le_mul_left M hd]
    nlinarith only [lim, Nat.mul_lt_mul_of_pos_right lower hz,
      Nat.mul_lt_mul_of_pos_right upper (show 0 < L by omega)]
  · apply (min_le_right _ _).trans
    apply le_of_mul_le_mul_right _ hz
    have rdz : r ≤ d*z := hr.trans (Nat.le_mul_of_pos_left z hd)
    nlinarith only [Nat.mul_le_mul_right (r*z) (show A*d+1 ≤ M*f from h),
      Nat.mul_le_mul_left (M*f) loss, Nat.mul_le_mul_left r lo,
      Nat.mul_le_mul_right (M*k*z) hf, Nat.mul_le_mul_left M rdz, Nat.zero_le (M*d*z)]

private lemma grow_product {M A k L : ℕ} (ha : 0 < A) (hlt : A < M)
    (s : Finset ℕ) (hs : ∀ r ∈ s, 1 ≤ r) (hk : s.card ≤ k)
    (d f : ℕ) (hd : 0 < d) (hf : f ≤ d) :
    let z := ∏ r ∈ s, r
    let g := ∏ r ∈ s, (r-1)
    let C := M*(k+13)
    M.Coprime (d*z) → M*(f*g) ≤ A*(d*z)+12*M →
      L*(A*(d*z)) ≤ L*(M*(f*g)+12*M)+M*(d*z) →
      min L (C*(d*z)) ≤ (C*d)^(2^s.card) := by
  induction s using induction_on_min generalizing d f with
  | empty => simp
  | insert r s first ih =>
    have nr : r ∉ s := fun h => (first r h).false
    have hr := hs r (mem_insert_self _ _)
    have lo (t : ℕ) (ht : t ∈ insert r s) : r ≤ t := by
      rcases mem_insert.mp ht with h|h
      · exact h.ge
      · exact (first t h).le
    dsimp only
    intro co low high
    have cod := co.of_dvd_right (dvd_mul_right _ _)
    have rz : r ≤ ∏ t ∈ insert r s, t := by
      rw [prod_insert nr]
      exact Nat.le_mul_of_pos_right _ (prod_pos (fun t ht => hs t (mem_insert_of_mem ht)))
    obtain ⟨hg, loss⟩ := product_loss _ r hr lo
    have step := next_bound ha hlt hd hf cod (lt_of_lt_of_le hr rz) rz hg
      (loss.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)) low high
    rcases min_le_iff.mp step with stop|step
    · exact (min_le_left _ _).trans (stop.trans (Nat.le_self_pow (by positivity) _))
    rw [card_insert_of_notMem nr] at hk
    simp only [prod_insert nr, card_insert_of_notMem nr, ← mul_assoc d r,
      ← mul_assoc f (r-1)] at co low high ⊢
    have recBound := ih (fun t ht => hs t (mem_insert_of_mem ht)) (by omega)
      (d*r) (f*(r-1)) (Nat.mul_pos hd hr) (Nat.mul_le_mul hf (Nat.sub_le _ _)) co low high
    rw [pow_succ 2, mul_comm (2^s.card), pow_mul]
    exact recBound.trans (Nat.pow_le_pow_left
      (show M*(k+13)*(d*r) ≤ (M*(k+13)*d)^2 by
        nlinarith only [Nat.mul_le_mul_left (M*(k+13)*d) step]) _)

private lemma partial_size {x A M L : ℕ} (hs : Squarefree x) (hx : L ≤ x)
    (ha : 0 < A) (hlt : A < M) (co : M.Coprime x)
    (lo : M*x.totient ≤ A*x+12*M) (hi : L*(A*x) ≤ L*(M*x.totient+12*M)+M*x)
    {s : Finset ℕ} (sub : s ⊆ x.primeFactors) :
    L ≤ (M*(x.primeFactors.card+13)*(∏ r ∈ s, r))^(2^(x.primeFactors.card-s.card)) := by
  have h := grow_product (L := L) ha hlt (x.primeFactors \ s)
    (fun p hp => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).one_le)
    (card_le_card sdiff_subset) (∏ r ∈ s, r) (∏ r ∈ s, (r-1))
    (prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors (sub hr)).pos))
    (prod_le_prod' fun r _ => Nat.sub_le _ _)
  dsimp only at h
  rw [mul_comm (∏ r ∈ s, r) (∏ r ∈ x.primeFactors \ s, r), prod_sdiff sub,
    mul_comm (∏ r ∈ s, (r-1)) (∏ r ∈ x.primeFactors \ s, (r-1)), prod_sdiff sub,
    Nat.prod_primeFactors_of_squarefree hs, ← (squarefree_products hs).1,
    card_sdiff_of_subset sub] at h
  have pos : 0 < M := ha.trans hlt
  have hL : L ≤ M*(x.primeFactors.card+13)*x :=
    hx.trans (Nat.le_mul_of_pos_left x (by positivity))
  simpa only [min_eq_left hL] using h co lo hi

/-- An effective bound on the precision L of a rational approximation to
φ(x)/x. We use it twice, once with L the large prime and once with L = x. -/
theorem squarefree_size {x A M L : ℕ} (hs : Squarefree x) (hx : L ≤ x)
    (ha : 0 < A) (hlt : A < M) (co : M.Coprime x)
    (lo : M*x.totient ≤ A*x+12*M) (hi : L*(A*x) ≤ L*(M*x.totient+12*M)+M*x) :
    L ≤ (M*(x.primeFactors.card+13))^(2^x.primeFactors.card) := by
  simpa using partial_size hs hx ha hlt co lo hi (empty_subset _)

private lemma coprime_shift {r x y : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hy : r ∣ y) (step : x+12 = y ∨ y+12 = x) : r.Coprime x := by
  apply hr.coprime_iff_not_dvd.mpr
  intro hx
  have h : r ∣ 12 := by
    rcases step with e|e
    · exact (Nat.dvd_add_iff_right hx).mpr (e.symm ▸ hy)
    · exact (Nat.dvd_add_iff_right hy).mpr (e.symm ▸ hx)
  rcases hr.dvd_mul.mp (show r ∣ 3*4 from h) with a | b
  · have := Nat.le_of_dvd (by decide : 0 < 3) a; omega
  · have := Nat.le_of_dvd (by decide : 0 < 4) b; omega

private lemma size_data {x y p q i j : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    let A := (p-1)*(q-1)
    p^(i+1) ≤ x ∧ q.Coprime x ∧ (p*q).Coprime x ∧ 0 < A ∧ A < p*q ∧
    p*q*x.totient ≤ A*x+12*(p*q) ∧ A*x ≤ p*q*x.totient+12*(p*q) := by
  have step := pair.imp And.left And.left
  have cp := ((Nat.coprime_primes hp hq).mpr hne).pow_left (i+1) |>.pow_right (j+1)
  have px : p.Coprime x := coprime_shift hp hp5 (y := y)
    (by rw [hy]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) step
  have qx : q.Coprime x := coprime_shift hq hq5 (y := y)
    (by rw [hy]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) step
  have qq : q ≤ q^(j+1) := by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ j+1 by omega)
  have sx : p^(i+1) ≤ x := by
    have pp := Nat.le_self_pow (by omega : i+1 ≠ 0) p
    have := Nat.mul_le_mul_left (p^(i+1)) (hq5.trans qq)
    omega
  let A := (p-1)*(q-1)
  have ha : 0 < A := Nat.mul_pos (by omega) (by omega)
  have lt : A < p*q := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have exactRatio : p*q*y.totient = A*y := by
    rw [hy, Nat.totient_mul cp, Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hq, pow_succ p, pow_succ q]
    unfold A
    ring
  have both : p*q*x.totient ≤ A*x+12*(p*q) ∧ A*x ≤ p*q*x.totient+12*(p*q) := by
    rcases pair with ⟨s, f, _⟩ | ⟨s, f, _⟩
    · rw [f, ← s] at exactRatio
      constructor <;> nlinarith only [exactRatio, lt, ha]
    · rw [f, ← s]
      constructor <;> nlinarith only [exactRatio, lt, ha]
  exact ⟨sx, qx, Nat.coprime_mul_iff_left.mpr ⟨px,qx⟩, ha, lt, both⟩

private lemma prime_size {x y p q i j : ℕ} (hs : Squarefree x)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    p ≤ (q*(x.primeFactors.card+13))^(2^x.primeFactors.card) ∧
    p^(i+1) ≤ x ∧ x ≤ (p*q*(x.primeFactors.card+13))^(2^x.primeFactors.card) := by
  obtain ⟨sx, qx, co, ha, lt, both⟩ := size_data hp hq hne hp5 hq5 hy pair
  have pp := Nat.le_self_pow (by omega : i+1 ≠ 0) p
  have split : (p-1)*(q-1)*x+(q-1)*x = p*((q-1)*x) := by
    nlinarith only [congrArg (fun t => t*((q-1)*x)) (Nat.sub_add_cancel hp.one_le)]
  constructor
  · refine squarefree_size hs (pp.trans sx) (by omega : 0 < q-1) (by omega) qx ?_ ?_
    · apply Nat.le_of_mul_le_mul_left _ hp.pos
      nlinarith only [both.1, split, Nat.zero_le ((q-1)*x)]
    · nlinarith only [both.2, split, Nat.mul_le_mul_right x (Nat.sub_le q 1)]
  · exact ⟨sx, squarefree_size hs (le_refl _) ha lt co
      both.1 ((Nat.mul_le_mul_left x both.2).trans (Nat.le_add_right _ _))⟩

/-- For a fixed number k of squarefree primes this bounds the larger
prime p independently of its exponent. It also bounds that exponent. -/
theorem finite_window {x y p q i j : ℕ} (hs : Squarefree x)
    (hp : p.Prime) (hq : q.Prime) (hq7 : 7 ≤ q)
    (small : q ≤ x.primeFactors.card) (big : x.primeFactors.card+13 ≤ p)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    p ≤ (q*(x.primeFactors.card+13))^(2^x.primeFactors.card) ∧
    i+1 ≤ 3*2^x.primeFactors.card := by
  obtain ⟨cap, sx, size⟩ := prime_size hs hp hq (by omega) (by omega) (by omega) hy pair
  have b : p*q*(x.primeFactors.card+13) ≤ p^3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left p (by omega)) big
  refine ⟨cap, (Nat.pow_le_pow_iff_right hp.one_lt).mp ?_⟩
  rw [pow_mul]
  exact sx.trans (size.trans (Nat.pow_le_pow_left b _))

private lemma seven_residue {p : ℕ} (hp : p%8 = 3)
    (cong : (p-1)*42*57+12*(p^2*57) ≡ 12*((p-1)^2*42) [MOD 512] ∨
      (p-1)*42*57+12*((p-1)^2*42) ≡ 12*(p^2*57) [MOD 512]) :
    p%256 = 147 := by
  have sieve : ∀ i : Fin 64, let P := 8*i.val+3
      ((P-1)*42*57+12*(P^2*57) ≡ 12*((P-1)^2*42) [MOD 512] ∨
       (P-1)*42*57+12*((P-1)^2*42) ≡ 12*(P^2*57) [MOD 512]) → P%256 = 147 := by
    decide +kernel
  have h := sieve ⟨p%512/8, by omega⟩
  dsimp only at h
  rw [show 8*(p%512/8)+3 = p%512 by omega] at h
  have P := Nat.mod_modEq p 512
  have D := P.sub_right (by omega : 1 ≤ p%512) (by omega)
  have R := (D.mul_right 42).mul_right 57
  have A := ((P.pow 2).mul_right 57).mul_left 12
  have B := ((D.pow 2).mul_right 42).mul_left 12
  have hh := h (cong.imp (fun c => (R.add A).trans (c.trans B.symm))
    (fun c => (R.add B).trans (c.trans A.symm)))
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma seven_exponent {p a : ℕ} (hp : p%256 = 147)
    (cond : (p^(2*a)*(p-1)*42 ≡ 12 [MOD 512] ∧
        p^(2*a+2)*57 ≡ 57+12*(p-1) [MOD 1024]) ∨
      (p^(2*a)*(p-1)*42+12 ≡ 0 [MOD 512] ∧
        p^(2*a+2)*57+12*(p-1) ≡ 57 [MOD 1024])) :
    64 ∣ a ∧ ¬ p^(2*a)*(p-1)*42 ≡ 12 [MOD 512] := by
  have sieve : ∀ i : Fin 4, let P := 256*i.val+147
      P^256 ≡ 1 [MOD 1024] ∧ ∀ j : Fin 128,
      let F := P^(2*j.val)*(P-1)*42
      let G := P^(2*j.val+2)*57
      ((F ≡ 12 [MOD 512] ∧ G ≡ 57+12*(P-1) [MOD 1024]) ∨
       (F+12 ≡ 0 [MOD 512] ∧ G+12*(P-1) ≡ 57 [MOD 1024])) →
        64 ∣ j.val ∧ ¬ F ≡ 12 [MOD 512] := by
    decide +kernel
  have h := sieve ⟨p%1024/256, by omega⟩
  dsimp only at h
  rw [show 256*(p%1024/256)+147 = p%1024 by omega] at h
  have P := Nat.mod_modEq p 1024
  have D := P.sub_right (by omega : 1 ≤ p%1024) (by omega)
  have per := (P.pow 256).symm.trans h.1
  have red : (p%1024)^(2*(a%128)) ≡ p^(2*a) [MOD 1024] := by
    apply (P.pow _).trans
    conv_rhs => rw [show 2*a = 2*(a%128)+256*(a/128) by omega, pow_add, pow_mul p 256]
    simpa only [one_pow, mul_one] using (per.pow (a/128)).symm.mul_left (p^(2*(a%128)))
  have f := ((red.mul D).mul_right 42).of_dvd (by decide : 512 ∣ 1024)
  have g := (red.mul (P.pow 2)).mul_right 57
  rw [← pow_add, ← pow_add] at g
  have check := h.2 ⟨a%128, by omega⟩
  dsimp only at check
  obtain ⟨dvd, neg⟩ := check (cond.imp
    (fun c => ⟨f.trans c.1, g.trans (c.2.trans ((D.mul_left 12).symm.add_left 57))⟩)
    (fun c => ⟨(f.add_right 12).trans c.1, (g.add (D.mul_left 12)).trans c.2⟩))
  exact ⟨by omega, fun eq => neg (f.trans eq)⟩

theorem seven_square {x y p a : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 9 ≤ x.primeFactors.card) (hp : p.Prime) (hp11 : 11 ≤ p) (hp8 : p%8 = 3)
    (hy : y = p^(2*a+1)*7^2)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    p%256 = 147 ∧ 64 ∣ a ∧ y+12 = x := by
  have h7 : Nat.Prime 7 := by decide
  have f7 : (7^2 : ℕ).totient = 42 := by decide
  have g7 : sigma 1 (7^2) = 57 := by
    rw [sigma_one_apply_prime_pow h7]; norm_num [sum_range_succ]
  have cong := (prime_separation (i := 2*a) (j := 1) hs ox hp h7 (by omega)
    (by omega) (by decide) (by decide) hy pair).2
  dsimp only at cong
  rw [f7, g7] at cong
  have pow : 512 ∣ 2^x.primeFactors.card := Nat.pow_dvd_pow 2 hc
  have residue := seven_residue hp8 (cong.imp (fun c => c.of_dvd pow) (fun c => c.of_dvd pow))
  have cp := ((Nat.coprime_primes hp h7).mpr (by omega)).pow_left (2*a+1) |>.pow_right 2
  have f : y.totient = p^(2*a)*(p-1)*42 := by
    rw [hy, Nat.totient_mul cp, Nat.totient_prime_pow_succ hp, f7]
  have g : sigma 1 y*(p-1)+57 = p^(2*a+2)*57 := by
    rw [hy, isMultiplicative_sigma.map_mul_of_coprime cp, g7]
    nlinarith only [geometric_product hp (2*a+1)]
  obtain ⟨df, dg⟩ := dyadic_pair hs ox
  have fx := pow.trans df
  have gx : 1024 ∣ sigma 1 x*(p-1) := Nat.mul_dvd_mul (pow.trans dg) (show 2 ∣ p-1 by omega)
  refine ⟨residue, ?_⟩
  rcases pair with ⟨_, fy, gy⟩ | ⟨s, fy, gy⟩
  · have ft : p^(2*a)*(p-1)*42 ≡ 12 [MOD 512] := by unfold Nat.ModEq; omega
    have gt : p^(2*a+2)*57 ≡ 57+12*(p-1) [MOD 1024] := by
      rw [← g, gy, add_mul]
      unfold Nat.ModEq
      omega
    exact ((seven_exponent residue (.inl ⟨ft,gt⟩)).2 ft).elim
  · refine ⟨(seven_exponent residue (.inr ⟨?_, ?_⟩)).1, s⟩
    · unfold Nat.ModEq; omega
    · rw [gy, add_mul] at gx
      unfold Nat.ModEq
      omega

/- Remove the large prime factors together. Their contribution to the
width σ-φ is small. The remaining factors still have to account for
almost all of the ratio 225/28, so there must be at least nine of them. -/
private lemma tail_loss (s : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) (lo : ∀ r ∈ s, m ≤ r) :
    let f := ∏ r ∈ s, (r-1)
    let g := ∏ r ∈ s, (r+1)
    m*g ≤ m*f + 2*s.card*g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    have h := ih (fun t ht => lo t (mem_insert_of_mem ht))
    have h₁ := lo r (mem_insert_self _ _)
    have h₂ : r-1+2 = r+1 := by omega
    have fg : (∏ t ∈ s, (t-1)) ≤ ∏ t ∈ s, (t+1) := prod_le_prod' fun t _ => by omega
    simp only [prod_insert hr, card_insert_of_notMem hr]
    nlinarith only [Nat.mul_le_mul_left (r+1) h, Nat.mul_le_mul (show m ≤ r+1 by omega) fg,
      congrArg (fun z => z*m*(∏ t ∈ s, (t-1))) h₂]

private lemma erased_moment {r d y : ℕ} (hs : Squarefree (r*d))
    (ox : (r*d)%2 = 1) (hc : d.primeFactors.card ≤ 8)
    (size : y+12 = r*d) (fy : (r*d).totient = y.totient+12)
    (gy : sigma 1 (r*d) = sigma 1 y+12) (hy : y ≠ 0) :
    ((r : ℤ)*((sigma 1 d : ℤ)-d.totient))^2 ≤
      32*((y : ℤ)^2-y.totient*(sigma 1 y : ℤ)) := by
  have cp := Nat.coprime_of_squarefree_mul hs
  have sd : Squarefree d := hs.of_mul_right
  have od := Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr ox)).2
  have h := (centered_moment sd od).1
  have hm : ((sigma 1 d : ℤ)-d.totient)^2 ≤ 32*((d : ℤ)^2-d.totient*(sigma 1 d : ℤ)) := by
    have s : (d.totient : ℤ)*sigma 1 d ≤ (d : ℤ)^2 := by exact_mod_cast product_upper d
    exact h.trans (mul_le_mul_of_nonneg_right (by omega) (sub_nonneg.mpr s))
  have limit : ((↑(r*d) : ℤ))^2-(r*d).totient*(sigma 1 (r*d) : ℤ) ≤
      (y : ℤ)^2-y.totient*(sigma 1 y : ℤ) := by
    rw [fy, gy, ← size]
    push_cast
    linarith only [show 2*(y : ℤ) ≤ (y.totient : ℤ)+sigma 1 y by exact_mod_cast sum_lower hy]
  rw [Nat.totient_mul cp, isMultiplicative_sigma.map_mul_of_coprime cp] at limit
  push_cast at limit
  have rr : (r.totient : ℤ)*sigma 1 r ≤ (r : ℤ)^2 := by exact_mod_cast product_upper r
  nlinarith only [limit, mul_le_mul_of_nonneg_left hm (sq_nonneg (r : ℤ)),
    mul_le_mul_of_nonneg_right rr (show 0 ≤ (d.totient : ℤ)*sigma 1 d by positivity)]

private lemma seven_large_factor {r d y p i : ℕ}
    (loss : 150000*sigma 1 r ≤ 150000*r.totient + 24*sigma 1 r)
    (hs : Squarefree (r*d)) (ox : (r*d)%2 = 1) (hc : d.primeFactors.card ≤ 8)
    (hp : p.Prime) (hp' : 659 ≤ p) (hi : 4 ≤ i) (hy : y = p^(i+1)*7^2)
    (size : y+12 = r*d) (fy : (r*d).totient = y.totient+12)
    (gy : sigma 1 (r*d) = sigma 1 y+12) :
    False := by
  let A := p^(i+1)
  have large : 2401000 ≤ A := by
    exact (by decide : 2401000 ≤ 659^5).trans
      ((Nat.pow_le_pow_left hp' 5).trans (Nat.pow_le_pow_right hp.pos (by omega)))
  have h7 : Nat.Prime 7 := by decide
  have cp := ((Nat.coprime_primes hp h7).mpr (by omega)).pow_left (i+1) |>.pow_right 2
  have f : y.totient = A.totient*42 := by
    rw [hy, Nat.totient_mul cp, show (7^2 : ℕ).totient = 42 by decide]
  have g : sigma 1 y = sigma 1 A*57 := by
    rw [hy, isMultiplicative_sigma.map_mul_of_coprime cp,
      show sigma 1 (7^2) = 57 by rw [sigma_one_apply_prime_pow h7]; norm_num [sum_range_succ]]
  have upper : 1000*((y : ℤ)^2-y.totient*(sigma 1 y : ℤ)) ≤ 7001*(A : ℤ)^2 := by
    have prod : (A.totient : ℤ)*sigma 1 A + (p : ℤ)^i = (A : ℤ)^2 := by
      exact_mod_cast power_product hp i
    have le : (p : ℤ)^i ≤ A := by exact_mod_cast Nat.pow_le_pow_right hp.pos (Nat.le_succ i)
    rw [f, g, show y = A*49 from hy]
    push_cast
    nlinarith only [prod, le, show (2401000 : ℤ) ≤ A by omega]
  have lower : 1499*(A : ℤ) ≤ 100*((r : ℤ)*((sigma 1 d : ℤ)-d.totient)) := by
    have hf : y.totient ≤ A*42 := f.le.trans (Nat.mul_le_mul_right _ (Nat.totient_le A))
    have hg : A*57 ≤ sigma 1 y := (Nat.mul_le_mul_right _ (power_data hp (i+1)).2.2).trans g.ge
    have hd := Nat.totient_le d
    have hsd := sum_lower (v := d) (hs.of_mul_right.ne_zero)
    have cd := Nat.coprime_of_squarefree_mul hs
    have bound : 1499*A+100*(r*d.totient) ≤ 100*(r*sigma 1 d) := by
      rw [Nat.totient_mul cd] at fy
      rw [isMultiplicative_sigma.map_mul_of_coprime cd] at gy
      have diff := Nat.mul_le_mul_left (sigma 1 d) loss
      zify at diff fy gy hf hg large ⊢
      nlinarith only [diff, fy, gy, hf, hg, large,
        mul_nonneg (sub_nonneg.mpr (show (r.totient : ℤ) ≤ r by exact_mod_cast Nat.totient_le r))
          (sub_nonneg.mpr (show (d.totient : ℤ) ≤ sigma 1 d by omega))]
    zify at bound
    linarith only [bound]
  have hm := erased_moment hs ox hc size fy gy (by rw [hy]; have := hp.pos; positivity)
  have pos : (0 : ℤ) < A := by omega
  nlinarith only [upper, hm, pow_le_pow_left₀ (by positivity) lower 2,
    show 0 < (A : ℤ)^2 by positivity]

private lemma nine_small {x y p i : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : x.primeFactors.card ≤ 12) (hp : p.Prime) (hp' : 659 ≤ p)
    (hi : 4 ≤ i) (hy : y = p^(i+1)*7^2)
    (size : y+12 = x) (fy : x.totient = y.totient+12) (gy : sigma 1 x = sigma 1 y+12) :
    9 ≤ (x.primeFactors.filter (· < 150000)).card := by
  let s := x.primeFactors.filter (· < 150000)
  let t := x.primeFactors \ s
  let d := ∏ r ∈ s, r
  let z := ∏ r ∈ t, r
  have sub : s ⊆ x.primeFactors := filter_subset _ _
  have eq : z*d = x := (prod_sdiff sub).trans (Nat.prod_primeFactors_of_squarefree hs)
  have sf : Squarefree (z*d) := eq.symm ▸ hs
  have fd : d.primeFactors = s := Nat.primeFactors_prod fun r hr =>
    Nat.prime_of_mem_primeFactors (sub hr)
  have fz : z.primeFactors = t := Nat.primeFactors_prod fun r hr =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1
  have lo (r : ℕ) (hr : r ∈ t) : 150000 ≤ r := by
    obtain ⟨h, h'⟩ := mem_sdiff.mp hr
    exact le_of_not_gt fun e => h' (mem_filter.mpr ⟨h,e⟩)
  have ht : t.card ≤ 12 := (card_le_card sdiff_subset).trans hc
  have loss : 150000*sigma 1 z ≤ 150000*z.totient + 24*sigma 1 z := by
    obtain ⟨a,b⟩ := squarefree_products sf.of_mul_left
    rw [a,b,fz]
    exact (tail_loss t 150000 (by decide) lo).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2*t.card ≤ 24)) _)
  by_contra! bad
  have hd : d.primeFactors.card ≤ 8 := by rw [fd]; exact Nat.le_of_lt_succ bad
  rw [← eq] at ox size fy gy
  exact seven_large_factor loss sf ox hd hp hp' hi hy size fy gy

private lemma seven_base {p k : ℕ} (hp : p.Prime) (res : p%256 = 147)
    (cong : (p-1)*42*57+12*(p^2*57) ≡ 12*((p-1)^2*42) [MOD 2^k] ∨
      (p-1)*42*57+12*((p-1)^2*42) ≡ 12*(p^2*57) [MOD 2^k]) :
    659 ≤ p ∧ (12 ≤ k → 2000 ≤ p) := by
  have first : 659 ≤ p := by
    by_contra! low
    rcases (show p = 147 ∨ p = 403 by omega) with rfl|rfl
    · exact (by decide : ¬ Nat.Prime 147) hp
    · exact (by decide +kernel : ¬ Nat.Prime 403) hp
  refine ⟨first, ?_⟩
  intro hk
  by_contra! low
  have h : 4096 ∣ 2^k := Nat.pow_dvd_pow 2 hk
  have c := cong.imp (fun z => z.of_dvd h) (fun z => z.of_dvd h)
  have sieve : ∀ i : Fin 8, let P := 256*i.val+147
      659 ≤ P →
      ¬ ((P-1)*42*57+12*(P^2*57) ≡ 12*((P-1)^2*42) [MOD 4096] ∨
         (P-1)*42*57+12*((P-1)^2*42) ≡ 12*(P^2*57) [MOD 4096]) := by decide +kernel
  have bad := sieve ⟨p/256, by omega⟩
  dsimp only at bad
  rw [show 256*(p/256)+147 = p by omega] at bad
  exact bad first c

private lemma seven_cap {p k d : ℕ} (low : 659 ≤ p) (high : 12 ≤ k → 2000 ≤ p)
    (hk : k ≤ 12) (hd : d ≤ 150000^9) :
    (p*7*(k+13)*d)^(2^(k-9)) ≤ p^128 := by
  have b : p*7*(k+13)*d ≤ p*(175*150000^9) := by
    nlinarith only [Nat.mul_le_mul_left (p*7) (Nat.mul_le_mul (show k+13 ≤ 25 by omega) hd)]
  by_cases h : 12 ≤ k
  · have m := (by decide : 175*150000^9 ≤ 2000^15).trans (Nat.pow_le_pow_left (high h) 15)
    have b' : p*7*(k+13)*d ≤ p^16 := b.trans (by rw [pow_succ' p 15]; exact Nat.mul_le_mul_left _ m)
    have e : 2^(k-9) ≤ 8 := Nat.pow_le_pow_right (by decide) (show k-9 ≤ 3 by omega)
    apply (Nat.pow_le_pow_left b' _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · have m := (by decide : 175*150000^9 ≤ 659^31).trans (Nat.pow_le_pow_left low 31)
    have b' : p*7*(k+13)*d ≤ p^32 := b.trans (by rw [pow_succ' p 31]; exact Nat.mul_le_mul_left _ m)
    have e : 2^(k-9) ≤ 4 := Nat.pow_le_pow_right (by decide) (show k-9 ≤ 2 by omega)
    apply (Nat.pow_le_pow_left b' _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-- For q = 7 at exponent two, the dyadic conditions force exponent
at least 129. With at most twelve factors the size bound gives at most 128. -/
theorem thirteen_seven {x y p a : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 9 ≤ x.primeFactors.card) (hp : p.Prime) (hp11 : 11 ≤ p) (hp8 : p%8 = 3)
    (ha : 2 ≤ a) (hy : y = p^(2*a+1)*7^2)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    13 ≤ x.primeFactors.card := by
  by_contra! bad
  obtain ⟨res, dvd, size⟩ := seven_square hs ox hc hp hp11 hp8 hy pair
  have h7 : Nat.Prime 7 := by decide
  have cong := (prime_separation (i := 2*a) (j := 1) hs ox hp h7 (by omega)
    (by omega) (by decide) (by decide) hy pair).2
  dsimp only at cong
  rw [show (7^2 : ℕ).totient = 42 by decide,
    show sigma 1 (7^2) = 57 by rw [sigma_one_apply_prime_pow h7]; norm_num [sum_range_succ]] at cong
  obtain ⟨low, high⟩ := seven_base hp res cong
  have count := nine_small hs ox (by omega) hp low (by omega) hy size
    (by rcases pair with z|z <;> omega) (by rcases pair with z|z <;> omega)
  obtain ⟨s, sub, card⟩ := exists_subset_card_eq count
  have hd : ∏ r ∈ s, r ≤ 150000^9 := by
    have h := prod_le_prod' (s := s) (f := id) (g := fun _ => 150000)
      (fun _ hr => (mem_filter.mp (sub hr)).2.le)
    simpa only [id_eq, prod_const, card] using h
  obtain ⟨sx, _, co, pos, lt, lo, hi⟩ := size_data (j := 1) hp h7 (by omega)
    (by omega) (by decide) hy pair
  have bound := partial_size hs (le_refl _) pos lt co lo
    ((Nat.mul_le_mul_left x hi).trans (Nat.le_add_right _ _)) (sub.trans (filter_subset _ _))
  rw [card] at bound
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (sx.trans (bound.trans (seven_cap low high (by omega) hd)))
  omega

private lemma exponential_gap {p k v n m l : ℕ} (sep : 2^k < p^2*v^4) (small : v ≤ k)
    (hk : n ≤ k) (hn : 10 ≤ n) (base : n^4 ≤ 2^m) (e : l*2+m = n) : 2^l < p := by
  apply other_prime sep small hn hk
  apply (Nat.mul_le_mul_left _ base).trans
  rw [← pow_mul, ← pow_add, e]

private lemma lower_gap {p n : ℕ} (large : 2^n < p) (hn : 184 ≤ n) :
    5227 ≤ p ∧ 2^184 < p := by
  have h := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans_lt large
  exact ⟨(by decide : 5227 ≤ 2^184).trans h.le, h⟩

/-- The two possible orders of the primes. Each fixed k gives effective
bounds on both primes and both exponents. The inequalities below follow
from the jumps themselves, without either of the parent moment tests. -/
theorem alternatives {x y p q a b : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 3 ≤ x.primeFactors.card) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp11 : 11 ≤ p) (hq7 : 7 ≤ q) (hp8 : p%8 = 3) (hq4 : q%4 = 3)
    (ha : 2 ≤ a) (hy : y = p^(2*a+1)*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    let k := x.primeFactors.card
    let u := p^(2*a)
    let v := q^(2*b+1)
    (13 ≤ k ∧ q+2 ≤ k ∧ k+13 ≤ p ∧ 5227 ≤ p ∧
      sigma 1 v < k ∧ (v+sigma 1 v)^2 < 4*k*v ∧ 2^k < p^2*v^4 ∧
      p ≤ (q*(k+13))^(2^k) ∧ 2*a+1 ≤ 3*2^k ∧
      (1 ≤ b → 403 ≤ k ∧ 2^184 < p) ∧
      (b = 0 → q = 7 → p%256 = 147 ∧ 64 ∣ a ∧ y+12 = x)) ∨
    (16142 ≤ k ∧ p+2 ≤ k ∧ k+13 ≤ q ∧ 2^8043 < q ∧
      sigma 1 u < k ∧ (u+sigma 1 u)^2 < 4*k*u ∧ 2^k < q^2*u^4 ∧
      q ≤ (p*(k+13))^(2^k) ∧ 2*b+2 ≤ 3*2^k) := by
  obtain ⟨_, nine, four⟩ := strengthened_counts hs ox hc hp hq hne hp11 hq7 ha hy pair
  rcases local_test (i := 2*a) (j := 2*b+1) hs ox (by omega) hp hq hne hy pair with h|h
  · right
    obtain ⟨l, m, _, count⟩ := local_counts hp (by omega) (by omega) h
    have hk := count hp11 (by omega)
    have swap : y = q^((2*b+1)+1)*p^(2*a+1) := hy.trans (mul_comm _ _)
    have sep := (prime_separation hs ox hq hp hne.symm hq7 (by omega) (by omega) swap pair).1
    have small := (power_data hp (2*a)).2.2.trans l.le
    have large := exponential_gap sep small hk (by decide)
      (by decide : 16142^4 ≤ 2^56) (by decide : 8043*2+56 = 16142)
    have big := above_count sep small ((by decide : 659 ≤ 5227).trans (lower_gap large (by decide)).1)
    obtain ⟨prime, expo⟩ := finite_window hs hq hp (by omega) (by omega) big swap pair
    exact ⟨hk, m, big, large, l, h, sep, prime, expo⟩
  · left
    obtain ⟨l, m, _, _⟩ := local_counts hq hq7 (by omega) h
    obtain ⟨sep, cong⟩ := prime_separation (i := 2*a) (j := 2*b+1)
      hs ox hp hq hne (by omega) hq7 (by omega) hy pair
    have small := (power_data hq (2*b+1)).2.2.trans l.le
    have heavy (hb : 1 ≤ b) := exponential_gap sep small (four hb) (by decide)
      (by decide : 403^4 ≤ 2^35) (by decide : 184*2+35 = 403)
    have hk : 13 ≤ x.primeFactors.card := by
      by_cases hb : b = 0
      · by_cases hq' : q = 7
        · subst b q
          exact thirteen_seven hs ox nine hp hp11 hp8 ha hy pair
        omega
      have := four (by omega)
      omega
    have cut : 5227 ≤ p := by
      by_cases hb : b = 0
      · subst b
        simp only [mul_zero, zero_add, pow_one] at sep
        exact square_cutoff hp hq hp11 hq7 hp8 hq4 hk m sep cong
      exact (by decide : 5227 ≤ 2^184).trans (heavy (by omega)).le
    have big := above_count sep small (by omega)
    obtain ⟨prime, expo⟩ := finite_window (i := 2*a) (j := 2*b+1) hs hp hq hq7
      (by omega) big hy pair
    refine ⟨hk, m, big, cut, l, h, sep, prime, expo, fun hb => ⟨four hb, heavy hb⟩, ?_⟩
    rintro rfl rfl
    exact seven_square hs ox nine hp hp11 hp8 hy pair

/- Recover the hypotheses from the original jumps for a squarefree
member paired with a powerful number. These steps use #154669 and
#268738; in particular, the exclusions of 3 are from the parent. -/
private lemma powerful_shape {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (hs : Squarefree x)
    (full : ∀ r : ℕ, r.Prime → r ∣ y → r^2 ∣ y)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    x%2 = 1 ∧ 3 ≤ x.primeFactors.card ∧ ∃ p q a b : ℕ,
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 7 ≤ q ∧ p%8 = 3 ∧ q%4 = 3 ∧
      2 ≤ a ∧ y = p^(2*a+1)*q^(2*b+2) := by
  have ox : x%2 = 1 := by
    by_contra h
    have two : 2 ∣ y := by rcases pair with z|z <;> omega
    have four := full 2 Nat.prime_two two
    exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
      (by rcases pair with z|z <;> omega)
  have oy : y%2 = 1 := by rcases pair with z|z <;> omega
  have repeated {p t : ℕ} (hp : p.Prime) (eq : y = p*t) : p ∣ t := by
    have h := full p hp (by rw [eq]; exact dvd_mul_right _ _)
    rw [eq, sq] at h
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos h
  have cy : ¬ y.Prime := fun h => h.not_dvd_one (repeated h (mul_one y).symm)
  have cx : ¬ x.Prime := by
    intro h
    have := tot_prime h
    apply cy
    exact (Nat.totient_eq_iff_prime (by omega : 0 < y)).mp (by rcases pair with z|z <;> omega)
  have np : ¬ IsPrimePow y := by
    rcases pair with ⟨rfl, f, g⟩ | ⟨rfl, f, g⟩
    · exact no_upper_power hx cx f g
    · exact no_lower_power cy (by decide : 0 < 12) f g
  have exc := excess_ge_three y hy cy
    (fun ⟨p,hp,e⟩ => np ((isPrimePow_nat_iff y).mpr ⟨p,2,hp,by decide, by rw [sq,e]⟩))
    (fun ⟨p,q,hp,hq,ne,e⟩ => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (repeated hp e)))
  have many := squarefree_many_of_excess hs ox hx (by rcases pair with z|z <;> omega)
  obtain ⟨df, dg⟩ := many_factors hs many
  rw [odd_support_eq ox] at many
  obtain ⟨p,q,a,b,hp,hq,ne,eq⟩ := odd_two_powers hy oy np
    (by rcases pair with z|z <;> omega) (by rcases pair with z|z <;> omega)
  have ha : a ≠ 0 := by
    rintro rfl
    have d := repeated hp (t := q^(2*b+2)) (by simpa using eq)
    exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow d))
  obtain ⟨p8, q4, a2, _⟩ := OMA.R_oeis_a056777_R1_H2_R1_H2_R1.mixed_dyadic
    (Nat.odd_iff.mpr ox) hs many hp hq ne eq pair
  have p7 : 7 ≤ p := by
    by_contra! h
    exact OMA.R_oeis_a056777_R1_H2_R1_H2_R1.repeated_three hs many hp hq ne eq
      (.inl ⟨by omega, by omega, by omega⟩) pair
  have q7 : 7 ≤ q := by
    by_contra! h
    exact OMA.R_oeis_a056777_R1_H2_R1_H2_R1.repeated_three hs many hp hq ne eq
      (.inr ⟨by omega, p7⟩) pair
  exact ⟨ox, many, p, q, a, b, hp, hq, ne, by omega, q7, p8, q4, by omega, eq⟩

/- For a product z of primes ≥ r, both the relative loss in φ and
the relative gain in σ are at most ω(z)/r. -/
private lemma two_losses (s : Finset ℕ) (r : ℕ) (hr : 0 < r)
    (lo : ∀ t ∈ s, r ≤ t) :
    let z := ∏ t ∈ s, t
    let u := ∏ t ∈ s, (t-1)
    let v := ∏ t ∈ s, (t+1)
    u ≤ z ∧ z ≤ v ∧ r*z ≤ s.card*z + r*u ∧ r*v ≤ s.card*v + r*z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    obtain ⟨hu,hv,lf,lg⟩ := ih (fun a ha => lo a (mem_insert_of_mem ha))
    have rt := lo t (mem_insert_self _ _)
    have et : t-1+1 = t := by omega
    simp only [prod_insert ht, card_insert_of_notMem ht]
    refine ⟨Nat.mul_le_mul (Nat.sub_le _ _) hu, Nat.mul_le_mul (by omega) hv, ?_, ?_⟩
    · nlinarith only [Nat.mul_le_mul_left t lf, Nat.mul_le_mul rt hu,
        congrArg (fun z => z*r*(∏ a ∈ s, (a-1))) et]
    · nlinarith only [Nat.mul_le_mul_left t lg, Nat.mul_le_mul_right (∏ a ∈ s, (a+1)) rt,
        Nat.zero_le ((s.card+1)*(∏ a ∈ s, (a+1)))]

/- Replace the two ratios by their limiting rational values. Their linear
errors cancel: z(u+v)-2uv ≤ 2(z-u)(v-z). The nonzero integer a+b-2w
therefore bounds the square of the next prime, instead of the prime. -/
private lemma linear_gap {a b w z u v M p : ℕ}
    (ne : a+b ≠ 2*w) (hu : u ≤ z) (hv : z ≤ v) (hs : 2*z ≤ u+v) (hp : u*v ≤ z^2)
    (af : p*(a*u) ≤ p*(w*z)+M) (fa : p*(w*z) ≤ p*(a*u)+M)
    (bg : p*(b*v) ≤ p*(w*z)+M) (gb : p*(w*z) ≤ p*(b*v)+M) :
    p*(u*v) ≤ 2*(p*w)*((z-u)*(v-z))+2*M*v := by
  have low : 2*(u*v) ≤ z*(u+v) := by
    nlinarith only [Nat.mul_le_mul_left z hs, hp]
  have high : z*(u+v) ≤ 2*(u*v) + 2*((z-u)*(v-z)) := by
    have h : (z-u)*(v-z)+z*z+u*v = z*v+z*u := by
      zify [hu,hv]; ring
    nlinarith only [Nat.mul_le_mul_left z hs, h]
  have uv := hu.trans hv
  rcases lt_or_gt_of_ne ne with small | large
  · nlinarith only [Nat.mul_le_mul_left (p*u*v) (show a+b+1 ≤ 2*w from small),
      Nat.mul_le_mul_left v fa, Nat.mul_le_mul_left u gb, Nat.mul_le_mul_left (p*w) low,
      Nat.mul_le_mul_left M uv, Nat.zero_le (2*(p*w)*((z-u)*(v-z)))]
  · nlinarith only [Nat.mul_le_mul_left (p*u*v) (show 2*w+1 ≤ a+b from large),
      Nat.mul_le_mul_left v af, Nat.mul_le_mul_left u bg, Nat.mul_le_mul_left (p*w) high,
      Nat.mul_le_mul_left M uv]

private lemma square_gap {r k M d D z u v p E L : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hM : 1 ≤ M) (hD : D ≤ M)
    (hz : 0 < z) (hu : u ≤ z) (hv : z ≤ v)
    (lf : r*z ≤ k*z+r*u) (lg : r*v ≤ k*v+r*z)
    (err : 8*M*k^2*d < L → 8*E < p*z)
    (gap : p*(u*v) ≤ 2*(p*(D*d))*((z-u)*(v-z))+2*E*v) :
    min L (r^2) ≤ 8*M*k^2*d := by
  by_contra! large
  obtain ⟨xz, xr⟩ := lt_min_iff.mp large
  have mz := err xz
  have kr : 2*k < r := by
    by_contra! bad
    have h : 1 ≤ M*d := Nat.mul_pos hM hd
    nlinarith only [xr, Nat.mul_le_mul_left (8*k^2) h, sq_nonneg k, Nat.pow_le_pow_left bad 2]
  have half : z ≤ 2*u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    nlinarith only [lf, Nat.mul_le_mul_right (z-u) kr.le,
      congrArg (fun t => r*t) (Nat.sub_add_cancel hu), congrArg (fun t => 2*k*t) (Nat.sub_add_cancel hu)]
  have l : r*(z-u) ≤ k*z := by rw [Nat.mul_sub]; omega
  have g : r*(v-z) ≤ k*v := by rw [Nat.mul_sub]; omega
  have small : z*v ≤ 8*(D*d)*((z-u)*(v-z)) := by
    have hp : 0 < p := by by_contra! e; rw [show p = 0 by omega,zero_mul] at mz; omega
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [Nat.mul_le_mul_right (p*v) half, Nat.mul_le_mul_right v mz.le, gap]
  have zv : 0 < z*v := Nat.mul_pos hz (hz.trans_le hv)
  nlinarith only [Nat.mul_le_mul_left (r^2) small, Nat.mul_le_mul_left (8*(D*d)) (Nat.mul_le_mul l g),
    Nat.mul_le_mul_right (8*k^2*d*z*v) hD, Nat.mul_lt_mul_of_pos_right xr zv]

private lemma tangent_growth {x C : ℕ} (hx : 0 < x) (hC : 0 < C)
    (bound : ∀ d z r : ℕ, d*z = x → 0 < r → (∀ t ∈ z.primeFactors, r ≤ t) →
      min x (r^2) ≤ C*d)
    (s : Finset ℕ) (pr : ∀ t ∈ s, t.Prime) (d : ℕ) (eq : d*(∏ t ∈ s, t) = x) :
    x^(2^s.card) ≤ (C*d)^(3^s.card) := by
  induction s using induction_on_min generalizing d with
  | empty =>
    simp at eq
    simpa [eq] using Nat.le_mul_of_pos_left x hC
  | insert r s first ih =>
    have rs : r ∉ s := fun h => (first r h).false
    have rp := (pr r (mem_insert_self _ _)).pos
    have h := bound d _ r eq rp (by
      rw [Nat.primeFactors_prod pr]
      intro t ht
      rcases mem_insert.mp ht with e|e
      · exact e.ge
      · exact (first t e).le)
    rcases min_le_iff.mp h with stop | step
    · exact (Nat.pow_le_pow_left stop _).trans (Nat.pow_le_pow_right (hx.trans_le stop)
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
    rw [prod_insert rs, ← mul_assoc] at eq
    have recBound := ih (fun t ht => pr t (mem_insert_of_mem ht)) (d*r) eq
    rw [card_insert_of_notMem rs, pow_succ 2, pow_succ' 3, pow_mul, pow_mul]
    apply (Nat.pow_le_pow_left recBound 2).trans
    rw [← pow_mul, mul_comm (3^s.card), pow_mul]
    exact Nat.pow_le_pow_left (by
      rw [← mul_assoc, mul_pow, pow_succ (C*d) 2]
      exact Nat.mul_le_mul_left _ step) _

private lemma tangent_step {x P Q D M k r d z p E L : ℕ} (hs : Squarefree x)
    (hk : x.primeFactors.card = k) (hk' : 1 ≤ k) (hM : 1 ≤ M) (hD : D ≤ M)
    (eq : d*z = x) (hr : 0 < r) (lo : ∀ t ∈ z.primeFactors, r ≤ t)
    (ne : P*d.totient + Q*sigma 1 d ≠ 2*(D*d))
    (err : 8*M*k^2*d < L → 8*E < p*z)
    (f : p*(P*x.totient) ≤ p*(D*x)+E ∧ p*(D*x) ≤ p*(P*x.totient)+E)
    (g : p*(Q*sigma 1 x) ≤ p*(D*x)+E ∧ p*(D*x) ≤ p*(Q*sigma 1 x)+E) :
    min L (r^2) ≤ 8*M*k^2*d := by
  subst x
  have hd := Nat.pos_of_ne_zero hs.of_mul_left.ne_zero
  have hz := Nat.pos_of_ne_zero hs.of_mul_right.ne_zero
  have cp := Nat.coprime_of_squarefree_mul hs
  have card : z.primeFactors.card ≤ k := by
    rw [← hk, cp.primeFactors_mul]
    exact card_le_card subset_union_right
  obtain ⟨fu,gv⟩ := squarefree_products hs.of_mul_right
  have t := two_losses z.primeFactors r hr lo
  dsimp only at t
  rw [Nat.prod_primeFactors_of_squarefree hs.of_mul_right, ← fu, ← gv] at t
  obtain ⟨hu,hv,lf,lg⟩ := t
  rw [Nat.totient_mul cp, ← mul_assoc P, ← mul_assoc D] at f
  rw [isMultiplicative_sigma.map_mul_of_coprime cp, ← mul_assoc Q, ← mul_assoc D] at g
  apply square_gap hk' hd hM hD hz hu hv
    (lf.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ card) _))
    (lg.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ card) _)) err
  exact linear_gap ne hu hv (sum_lower hz.ne') (product_upper z) f.1 f.2 g.1 g.2

private lemma tangent_error {P D E p x y f g : ℕ} (hp : 25 ≤ p)
    (pb : P ≤ p^4) (db : D ≤ p^4) (eb : E ≤ p^4) (exactRatio : P*g + E = D*y)
    (pair : (x+12 = y ∧ g = f+12) ∨ (y+12 = x ∧ f = g+12)) :
    P*f ≤ D*x+p^5 ∧ D*x ≤ P*f+p^5 := by
  have h : 25*p^4 ≤ p^5 := by rw [pow_succ' p 4]; exact Nat.mul_le_mul_right _ hp
  rcases pair with ⟨rfl, rfl⟩|⟨rfl,rfl⟩ <;> constructor <;>
    nlinarith only [exactRatio,h,pb,db,eb,Nat.zero_le P,Nat.zero_le D,Nat.zero_le E,Nat.zero_le (p^4)]

set_option maxHeartbeats 400000 in
private lemma tangent_bound {x y p q i j k : ℕ} (hs : Squarefree x)
    (hk : x.primeFactors.card = k) (hk' : 13 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hp' : 2*k^2 ≤ p) (hq' : 7 ≤ q)
    (hj : 1 ≤ j) (small : q^j < k) (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    ∀ d z r : ℕ, d*z = x → 0 < r → (∀ t ∈ z.primeFactors, r ≤ t) →
      min x (r^2) ≤ p^7*d := by
  let B := q^(j+1)
  let S := sigma 1 B
  let P := p^2*q*S
  let Q := (p-1)^2*(q-1)*B
  let D := p*(p-1)*(q-1)*S
  let E := (p-1)*(q-1)*B*S
  have qk : q < k := (Nat.le_self_pow (by omega : j ≠ 0) q).trans_lt small
  have pk : 3*k ≤ p := by nlinarith
  have qp : q < p := by omega
  have pp : 25 ≤ p := by omega
  have cp := ((Nat.coprime_primes hp hq).mpr qp.ne').pow_left (i+1) |>.pow_right (j+1)
  have b : B ≤ k^2 := by rw [show B = q^j*q from pow_succ _ _, sq]; gcongr
  have s : S+12 < p := by
    have a : S*(q-1)+1 = B*q := geometric_product hq (j+1)
    have l : 2*S ≤ 3*B := by
      by_contra! bad
      nlinarith only [Nat.mul_lt_mul_of_pos_right bad (show 0 < q-1 by omega), a,
        Nat.mul_le_mul_left B (show 2*q ≤ 3*(q-1) by omega)]
    nlinarith
  have bp : B ≤ p := by omega
  have sp : S ≤ p := by omega
  have m : p-1 ≤ p := by omega
  have n : q-1 ≤ p := by omega
  have pb : P ≤ p^4 := by
    change p^2*q*S ≤ _
    rw [show p^4 = p^2*p*p by ring]; gcongr
  have qb : Q ≤ p^4 := by
    change (p-1)^2*(q-1)*B ≤ _
    rw [show p^4 = p^2*p*p by ring]; gcongr
  have db : D ≤ p^4 := by
    change p*(p-1)*(q-1)*S ≤ _
    rw [show p^4 = p*p*p*p by ring]; gcongr
  have eb : E ≤ p^4 := by
    change (p-1)*(q-1)*B*S ≤ _
    rw [show p^4 = p*p*p*p by ring]; gcongr
  have eqf : P*y.totient + 0 = D*y := by
    rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq]
    unfold P D
    rw [pow_succ p i, pow_succ q j]
    ring
  have eqg : Q*sigma 1 y + E = D*y := by
    rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp]
    change (p-1)^2*(q-1)*B*(sigma 1 (p^(i+1))*S) + E = D*(p^(i+1)*B)
    unfold E D
    have h := geometric_product hp (i+1)
    rw [pow_succ p (i+1)] at h
    nlinarith only [congrArg (fun z => (p-1)*(q-1)*B*S*z) h]
  have f := tangent_error pp pb db (by omega) eqf
    (x := x) (f := x.totient) (pair.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩))
  have g := tangent_error pp qb db eb eqg
    (x := x) (f := sigma 1 x) (pair.imp (fun h => ⟨h.1,h.2.2⟩) (fun h => ⟨h.1,h.2.2⟩))
  have pn : ¬ p ∣ sigma 1 x := by
    have sn : 12 < S := by
      have large : 49 ≤ B := (Nat.pow_le_pow_left hq' 2).trans
        (Nat.pow_le_pow_right hq.pos (show 2 ≤ j+1 by omega))
      have := sum_lower (v := B) (by omega)
      have := Nat.totient_le B
      unfold S
      omega
    have cong : sigma 1 y ≡ S [MOD p] := by
      rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp]
      have one : sigma 1 (p^(i+1)) ≡ 1 [MOD p] := by
        rw [sigma_one_apply_prime_pow hp,sum_range_succ',pow_zero]
        simpa only [zero_add] using (dvd_sum (s := range (i+1))
          (f := fun t => p^(t+1)) (fun t _ => dvd_pow_self p (by omega : t+1 ≠ 0))).modEq_zero_nat.add_right 1
      simpa only [one_mul] using one.mul_right S
    intro bad
    rcases pair with ⟨_,_,h⟩|⟨_,_,h⟩
    · have c := cong.symm.trans (h.symm ▸ bad.modEq_zero_nat.add_right 12 :
        sigma 1 y ≡ 0+12 [MOD p])
      unfold Nat.ModEq at c
      rw [Nat.mod_eq_of_lt (by omega : S < p), Nat.mod_eq_of_lt (by omega : 0+12 < p)] at c
      omega
    · rw [h] at bad
      have c := (cong.add_right 12).symm.trans bad.modEq_zero_nat
      unfold Nat.ModEq at c
      rw [Nat.mod_eq_of_lt s,Nat.zero_mod] at c
      omega
  intro d z r right hr lo
  have ne : P*d.totient + Q*sigma 1 d ≠ 2*(D*d) := by
    intro e
    have pd : p ∣ D := by unfold D; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have pq : p ∣ P := by unfold P; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) _
    have h : p ∣ Q*sigma 1 d := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left pq d.totient)).mpr
      rw [e]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pd d) 2
    have nq : ¬ p ∣ Q := by
      intro hq'
      unfold Q B at hq'
      rcases hp.dvd_mul.mp hq' with h|h
      · rcases hp.dvd_mul.mp h with h|h
        · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < p)) (hp.dvd_of_dvd_pow h)
        · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < q-1) (by omega : q-1 < p)) h
      · exact (Nat.not_dvd_of_pos_of_lt hq.pos qp) (hp.dvd_of_dvd_pow h)
    apply pn
    have sf : Squarefree (d*z) := right.symm ▸ hs
    rw [← right,isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul sf)]
    exact dvd_mul_of_dvd_left ((hp.dvd_mul.mp h).resolve_left nq) _
  have err : 8*p^5*k^2*d < x → 8*p^5 < 1*z := by
    intro high
    by_contra! bad
    nlinarith only [high, right, Nat.mul_le_mul_left d bad,
      Nat.mul_le_mul_left (8*p^5*d) (show 1 ≤ k^2 by nlinarith)]
  have step := tangent_step hs hk (by omega) (pow_pos hp.pos 5)
    (db.trans (Nat.pow_le_pow_right hp.pos (by decide : 4 ≤ 5))) right hr lo ne err
    (by simpa only [one_mul] using f) (by simpa only [one_mul] using g)
  apply step.trans
  have le : 8*k^2 ≤ p^2 := by nlinarith [Nat.pow_le_pow_left pk 2]
  nlinarith only [Nat.mul_le_mul_left (p^5*d) le]

private lemma sigma_four_thirds {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) (i : ℕ) :
    3*sigma 1 (p^i) ≤ 4*p^i := by
  have h := geometric_product hp i
  rw [pow_succ] at h
  by_contra! bad
  nlinarith only [h, Nat.mul_lt_mul_of_pos_right bad (show 0 < p-1 by omega),
    Nat.mul_le_mul_left (p^i) (show 3*p ≤ 4*(p-1) by omega)]

private lemma prefix_data {x y p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : 5227 ≤ p) (hq' : 7 ≤ q) (large : 7*q ≤ p) (hj : 1 ≤ j)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    x ≤ 2*y ∧ y + q*x.totient ≤ q*x ∧
      5*(q:ℤ)^2*((x:ℤ)^2-x.totient*(sigma 1 x:ℤ)) ≤ (y:ℤ)^2 := by
  let A := p^(i+1)
  let B := q^(j+1)
  have cp := ((Nat.coprime_primes hp hq).mpr (by omega)).pow_left (i+1) |>.pow_right (j+1)
  have big : 720*q^2 ≤ y := by
    rw [hy]
    exact Nat.mul_le_mul ((show 720 ≤ p by omega).trans (Nat.le_self_pow (by omega) p))
      (Nat.pow_le_pow_right hq.pos (by omega))
  have pos : 12 ≤ y := (show 12 ≤ 720*q^2 by have := hq.pos; nlinarith).trans big
  have ft : y + q*y.totient ≤ q*y := by
    have f : q*B.totient + B = q*B := by
      unfold B
      rw [Nat.totient_prime_pow_succ hq,pow_succ q j]
      nlinarith only [congrArg (fun t => q^j*q*t) (Nat.sub_add_cancel hq.one_le)]
    rw [hy,Nat.totient_mul cp]
    change A*B+q*(A.totient*B.totient) ≤ q*(A*B)
    nlinarith only [congrArg (fun t => A*t) f, Nat.mul_le_mul_right (q*B.totient) (Nat.totient_le A)]
  have g : sigma 1 y ≤ 2*y := by
    rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp]
    nlinarith only [Nat.mul_le_mul (sigma_four_thirds hp (by omega) (i+1))
      (sigma_four_thirds hq (by omega) (j+1)), Nat.zero_le (p^(i+1)*q^(j+1))]
  have d : y^2+p^i*q^j = y.totient*sigma 1 y + A^2*q^j + B^2*p^i := by
    have a : A.totient*sigma 1 A + p^i = A^2 := power_product hp i
    have b : B.totient*sigma 1 B + q^j = B^2 := power_product hq j
    rw [hy,Nat.totient_mul cp,isMultiplicative_sigma.map_mul_of_coprime cp,mul_pow]
    change A^2*B^2+_ = A.totient*B.totient*(sigma 1 A*sigma 1 B)+_+_
    rw [← a,← b]
    ring
  have a : 42*q^2*p^i ≤ A^2 := by
    have h : 42*q^2 ≤ p^2 := by nlinarith [Nat.pow_le_pow_left large 2]
    unfold A
    rw [pow_succ' p i,mul_pow]
    exact Nat.mul_le_mul h (Nat.le_self_pow (by decide) _)
  have b : 7*q^2*q^j ≤ B^2 := by
    have h := hq'.trans (Nat.le_self_pow (by omega : j ≠ 0) q)
    unfold B
    rw [pow_succ' q j,mul_pow]
    nlinarith only [Nat.mul_le_mul_left (q^2*q^j) h]
  have bound : 6*(q:ℤ)^2*((y:ℤ)^2-y.totient*(sigma 1 y:ℤ)) ≤ (y:ℤ)^2 := by
    have y2 : y^2 = A^2*B^2 := by rw [hy,mul_pow]
    have l := Nat.mul_le_mul_left (B^2) a
    have r := Nat.mul_le_mul_left (A^2) b
    have t := Nat.zero_le (q^2*(p^i*q^j))
    zify at d l r t y2
    nlinarith only [congrArg (fun n : ℤ => (q:ℤ)^2*n) d,l,r,t,y2]
  refine ⟨by rcases pair with h|h <;> omega, ?_, ?_⟩
  · rcases pair with ⟨e,h,_⟩|⟨e,h,_⟩ <;> nlinarith
  have diff : (x:ℤ)^2-x.totient*(sigma 1 x:ℤ) ≤ (y:ℤ)^2-y.totient*(sigma 1 y:ℤ)+24*y := by
    have l := sum_lower (v := y) (by omega)
    have t := Nat.totient_le y
    rcases pair with ⟨e,h,j'⟩|⟨e,h,j'⟩ <;> zify at e h j' g l t <;> nlinarith only [e,h,j',g,l,t]
  zify at big
  nlinarith only [bound, mul_le_mul_of_nonneg_left diff (sq_nonneg (q:ℤ)),
    mul_le_mul_of_nonneg_right big (show 0 ≤ (y:ℤ) by positivity)]

private lemma small_prefix_count {d z y q k : ℕ} (hs : Squarefree (d*z))
    (hq : 7 ≤ q) (hk : q ≤ k) (xy : d*z ≤ 2*y) (hy : 0 < y)
    (ft : y + q*(d*z).totient ≤ q*(d*z))
    (dg : 5*(q:ℤ)^2*((↑(d*z):ℤ)^2-(d*z).totient*(sigma 1 (d*z):ℤ)) ≤ (y:ℤ)^2)
    (loss : 16*k^2*z ≤ k*z+16*k^2*z.totient) : 4 ≤ d.primeFactors.card := by
  by_contra! few
  have cp := Nat.coprime_of_squarefree_mul hs
  have l : 16*q*z ≤ z + 16*q*z.totient := by
    have h : 16*k*z ≤ z + 16*k*z.totient := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
      nlinarith only [loss]
    nlinarith only [h,Nat.mul_le_mul_right (z-z.totient) hk,
      congrArg (fun n => k*n) (Nat.sub_add_cancel (Nat.totient_le z)),
      congrArg (fun n => q*n) (Nat.sub_add_cancel (Nat.totient_le z))]
  have lower : 7*y + 8*q*(d.totient*z) ≤ 8*q*(d*z) := by
    rw [Nat.totient_mul cp] at ft
    nlinarith only [ft,xy,Nat.mul_le_mul_left d.totient l, Nat.mul_le_mul_right z (Nat.totient_le d)]
  have upper : 5*(q:ℤ)^2*z^2*((d:ℤ)^2-d.totient*(sigma 1 d:ℤ)) ≤ (y:ℤ)^2 := by
    rw [Nat.totient_mul cp,isMultiplicative_sigma.map_mul_of_coprime cp] at dg
    push_cast at dg
    have h : (z.totient:ℤ)*sigma 1 z ≤ (z:ℤ)^2 := by exact_mod_cast product_upper z
    nlinarith only [dg,mul_le_mul_of_nonneg_left h
      (show 0 ≤ (q:ℤ)^2*d.totient*(sigma 1 d:ℤ) by positivity)]
  have h := OMA.R_oeis_a056777_R1_H2_R1_H2_R1.mixed_moment hs.of_mul_left
  have m : ((d:ℤ)-d.totient)^2 ≤ 3*((d:ℤ)^2-d.totient*(sigma 1 d:ℤ)) := by
    have nn : (d.totient:ℤ)*sigma 1 d ≤ (d:ℤ)^2 := by exact_mod_cast product_upper d
    exact h.trans (mul_le_mul_of_nonneg_right (by omega) (sub_nonneg.mpr nn))
  have w : 7*(y:ℤ) ≤ 8*q*z*((d:ℤ)-d.totient) := by zify at lower; linarith only [lower]
  nlinarith only [upper, pow_le_pow_left₀ (by positivity) w 2,
    mul_le_mul_of_nonneg_left m (show 0 ≤ (q:ℤ)^2*z^2 by positivity), show 0 < (y:ℤ)^2 by positivity]

private lemma gap_square_size {p v k : ℕ} (hp : 5227 ≤ p)
    (small : v < k) (sep : 2^k < p^2*v^4) : 2*k^2 ≤ p := by
  by_cases hk : k < 47
  · have := Nat.pow_le_pow_left (show k ≤ 46 by omega) 2
    omega
  have tail : ∀ n : ℕ, 47 ≤ n → 4*n^8 ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have h := Nat.pow_le_pow_left (show 47*(n+1) ≤ 48*n by omega) 8
      rw [mul_pow,mul_pow] at h
      rw [pow_succ 2]
      nlinarith only [h, ih, Nat.zero_le (n^8)]
  by_contra! lt
  nlinarith only [sep, tail k (by omega), Nat.mul_le_mul (Nat.pow_le_pow_left lt.le 2)
    (Nat.pow_le_pow_left small.le 4)]

/- The first four small factors account for the cost of the two denominators
in the tangent estimate. This holds for either order of the two endpoints. -/
theorem exponent_window {x y p q i j k : ℕ} (hs : Squarefree x)
    (hk : x.primeFactors.card = k) (hk' : 13 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hp' : 5227 ≤ p) (hq' : 7 ≤ q)
    (hj : 1 ≤ j) (small : q^j < k) (sep : 2^k < p^2*(q^j)^4)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    27*(i+1)*2^k ≤ 64*3^k := by
  have pk := gap_square_size hp' small sep
  have qk : q ≤ k := (Nat.le_self_pow (by omega : j ≠ 0) q).trans small.le
  have big : 7*q ≤ p := by nlinarith
  have py : 0 < y := by rw [hy]; exact Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  obtain ⟨xy,ft,dg⟩ := prefix_data hp hq hp' hq' big hj hy pair
  let a := x.primeFactors.filter (· < 16*k^2)
  have sub : a ⊆ x.primeFactors := filter_subset _ _
  have four : 4 ≤ a.card := by
    let t := x.primeFactors \ a
    let d := ∏ r ∈ a, r
    let z := ∏ r ∈ t, r
    have e : d*z = x := (mul_comm d z).trans
      ((prod_sdiff sub).trans (Nat.prod_primeFactors_of_squarefree hs))
    have sf : Squarefree (d*z) := e.symm ▸ hs
    have fd : d.primeFactors = a := Nat.primeFactors_prod fun r hr =>
      Nat.prime_of_mem_primeFactors (sub hr)
    have fz : z.primeFactors = t := Nat.primeFactors_prod fun r hr =>
      Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1
    have lo (r : ℕ) (hr : r ∈ t) : 16*k^2 ≤ r := by
      obtain ⟨h,h'⟩ := mem_sdiff.mp hr
      exact le_of_not_gt (fun e => h' (mem_filter.mpr ⟨h,e⟩))
    have card : t.card ≤ k := (card_le_card sdiff_subset).trans hk.le
    have loss : 16*k^2*z ≤ k*z+16*k^2*z.totient := by
      rw [(squarefree_products sf.of_mul_right).1, fz]
      exact (two_losses t _ (by positivity) lo).2.2.1.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right z card) _)
    rw [← e] at xy ft dg
    rw [← fd]
    exact small_prefix_count sf hq' qk xy py ft dg loss
  obtain ⟨s, ss, card⟩ := exists_subset_card_eq four
  have sx := ss.trans sub
  have d : ∏ r ∈ s, r ≤ p^5 := by
    have h : ∏ r ∈ s, r ≤ ∏ _ ∈ s, (8*p) := prod_le_prod' fun r hr => by
      have := (mem_filter.mp (ss hr)).2
      omega
    rw [prod_const,card,mul_pow] at h
    rw [pow_succ' p 4]
    exact h.trans (Nat.mul_le_mul_right _ (by omega : 8^4 ≤ p))
  have grow := tangent_growth (Nat.pos_of_ne_zero hs.ne_zero) (pow_pos hp.pos 7)
    (tangent_bound hs hk hk' hp hq pk hq' hj small hy pair) (x.primeFactors \ s)
    (fun r hr => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1)
    (∏ r ∈ s, r) ((mul_comm _ _).trans ((prod_sdiff sx).trans (Nat.prod_primeFactors_of_squarefree hs)))
  rw [card_sdiff_of_subset sx,card,hk] at grow
  have start : p^(i+1) ≤ x := by
    have a := (show 5227 ≤ p^(i+1) from hp'.trans (Nat.le_self_pow (by omega) p))
    have h := Nat.mul_le_mul_left (p^(i+1)) (hq'.trans (Nat.le_self_pow (by omega : j+1 ≠ 0) q))
    rw [← hy] at h
    rcases pair with z|z <;> omega
  have stop := (Nat.pow_le_pow_left start _).trans (grow.trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ d) _))
  rw [← pow_mul, ← pow_add, ← pow_mul, Nat.pow_le_pow_iff_right hp.one_lt] at stop
  rw [show k = k-4+4 by omega, pow_add 2, pow_add 3]
  nlinarith only [stop]

/- Before the partial product reaches the scale of p, use the limiting
ratios for the smaller prime alone. The shifts and the omitted Euler
factor contribute at most M*x/p to each equation. -/
private lemma initial_errors {x y p P Q D F G f g A : ℕ}
    (px : p ≤ x) (xy : y ≤ 2*x) (d : D ≤ A) (pp : P ≤ A) (qq : Q ≤ A)
    (e : p*(P*F)+D*y = p*(D*y))
    (l : D*y ≤ Q*G) (u : p*(Q*G) ≤ p*(D*y)+2*(D*y))
    (pair : (x+12 = y ∧ F = f+12 ∧ G = g+12) ∨
      (y+12 = x ∧ f = F+12 ∧ g = G+12)) :
    (p*(P*f) ≤ p*(D*x)+16*A*x ∧ p*(D*x) ≤ p*(P*f)+16*A*x) ∧
    (p*(Q*g) ≤ p*(D*x)+16*A*x ∧ p*(D*x) ≤ p*(Q*g)+16*A*x) := by
  have m := Nat.mul_le_mul d xy
  have h := Nat.mul_le_mul d px
  have hp := Nat.mul_le_mul pp px
  have hq := Nat.mul_le_mul qq px
  have l' := Nat.mul_le_mul_left p l
  have d0 := Nat.zero_le (D*y)
  rcases pair with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith only [e,l',u,m,h,hp,hq,d0,Nat.zero_le (p*D),Nat.zero_le (p*P),
      Nat.zero_le (p*Q),Nat.zero_le (A*p)]

private lemma initial_bound {x y p q i j k : ℕ} (hs : Squarefree x)
    (hk : x.primeFactors.card = k) (hk' : 13 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hp' : 2*k^2 ≤ p) (hq' : 7 ≤ q)
    (hj : 1 ≤ j) (small : q^j < k) (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    ∀ d z r : ℕ, d*z = x → 0 < r → (∀ t ∈ z.primeFactors, r ≤ t) →
      min p (r^2) ≤ k^8*d := by
  let B := q^(j+1)
  let S := sigma 1 B
  let P := q*S
  let Q := (q-1)*B
  let D := (q-1)*S
  have qk : q < k := (Nat.le_self_pow (by omega : j ≠ 0) q).trans_lt small
  have qp : q < p := by nlinarith
  have cp := ((Nat.coprime_primes hp hq).mpr qp.ne').pow_left (i+1) |>.pow_right (j+1)
  have w : B ≤ k^2 := by rw [show B = q^j*q from pow_succ _ _, sq]; gcongr
  have s : S ≤ 2*k^2 := by
    have := sigma_four_thirds hq (by omega) (j+1)
    unfold S B at *
    omega
  have pp : P ≤ 2*k^3 := by
    unfold P
    nlinarith only [Nat.mul_le_mul qk.le s]
  have qq : Q ≤ 2*k^3 := by
    unfold Q
    nlinarith only [Nat.mul_le_mul (by omega : q-1 ≤ k) w,Nat.zero_le (k^3)]
  have dd : D ≤ 2*k^3 := (Nat.mul_le_mul_right S (Nat.sub_le q 1)).trans pp
  have size : 7*p ≤ y := by
    rw [hy,mul_comm (p^(i+1))]
    exact Nat.mul_le_mul (hq'.trans (Nat.le_self_pow (by omega : j+1 ≠ 0) q))
      (Nat.le_self_pow (by omega : i+1 ≠ 0) p)
  have px : p ≤ x := by rcases pair with z|z <;> omega
  have xy : y ≤ 2*x := by rcases pair with z|z <;> omega
  have eq : p*(P*y.totient)+D*y = p*(D*y) := by
    rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq]
    unfold P D
    rw [pow_succ p i,pow_succ q j]
    nlinarith only [congrArg (fun t => t*(q*S*p^i*p*q^j*(q-1))) (Nat.sub_add_cancel hp.one_le)]
  have l : D*y ≤ Q*sigma 1 y := by
    rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp]
    have : p^(i+1) ≤ sigma 1 (p^(i+1)) := by
      have := sum_lower (v := p^(i+1)) (pow_ne_zero _ hp.ne_zero)
      have := Nat.totient_le (p^(i+1))
      omega
    change (q-1)*S*(p^(i+1)*B) ≤ (q-1)*B*(sigma 1 (p^(i+1))*S)
    nlinarith only [Nat.mul_le_mul_left ((q-1)*S*B) this]
  have u : p*(Q*sigma 1 y) ≤ p*(D*y)+2*(D*y) := by
    have geom := geometric_product hp (i+1)
    rw [pow_succ p (i+1)] at geom
    have a : p*sigma 1 (p^(i+1)) ≤ p*p^(i+1)+2*p^(i+1) := by
      have h := sigma_four_thirds hp (by omega) (i+1)
      nlinarith only [geom,h,congrArg (fun t => t*sigma 1 (p^(i+1))) (Nat.sub_add_cancel hp.one_le),
        Nat.zero_le (p^(i+1))]
    rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp]
    change p*((q-1)*B*(sigma 1 (p^(i+1))*S)) ≤ p*((q-1)*S*(p^(i+1)*B))+2*((q-1)*S*(p^(i+1)*B))
    nlinarith only [Nat.mul_le_mul_left ((q-1)*S*B) a]
  obtain ⟨f,g⟩ := initial_errors px xy dd pp qq eq l u pair
  intro d z r right hr lo
  have ne : P*d.totient+Q*sigma 1 d ≠ 2*(D*d) := by
    intro e
    have qb : q ∣ B := dvd_pow_self q (by omega : j+1 ≠ 0)
    have nd : ¬ q ∣ d := by
      intro bad
      have a : q ∣ x := right ▸ dvd_mul_of_dvd_left bad z
      have b : q ∣ y := hy.symm ▸ dvd_mul_of_dvd_right qb (p^(i+1))
      have h : q ∣ 12 := by
        rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact (Nat.dvd_add_iff_right a).mpr b
        · exact (Nat.dvd_add_iff_right b).mpr a
      rcases hq.dvd_mul.mp (show q ∣ 3*4 from h) with h|h
      · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
      · have := Nat.le_of_dvd (by decide : 0 < 4) h; omega
    have div : q ∣ 2*(D*d) := by
      rw [← e]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right q S) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right qb _) _)
    have a := (hq.dvd_mul.mp ((hq.dvd_mul.mp div).resolve_left
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))).resolve_right nd
    have b := (hq.dvd_mul.mp a).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h : q ∣ S*(q-1)+1 := by rw [show S*(q-1)+1 = q^(j+1+1) from geometric_product hq (j+1)]
                                 exact dvd_pow_self _ (by omega)
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left b _)).mpr h)
  have m : 1 ≤ 16*(2*k^3) := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (pow_pos (by omega) _))
  have err : 8*(16*(2*k^3))*k^2*d < p → 8*(16*(2*k^3)*x) < p*z := by
    intro a
    have b : 8*(16*(2*k^3))*d < p := by
      nlinarith only [a,Nat.mul_le_mul_left (8*(16*(2*k^3))*d) (show 1 ≤ k^2 by nlinarith)]
    have hz := Nat.pos_of_ne_zero (show Squarefree (d*z) from right.symm ▸ hs).of_mul_right.ne_zero
    rw [← right]
    nlinarith only [Nat.mul_lt_mul_of_pos_right b hz]
  have t := tangent_step hs hk (by omega) m (dd.trans (Nat.le_mul_of_pos_left _ (by decide)))
    right hr lo ne err f g
  apply t.trans
  have h : 256 ≤ k^3 := (by decide : 256 ≤ 13^3).trans (Nat.pow_le_pow_left hk' 3)
  nlinarith only [Nat.mul_le_mul_right (k^5*d) h]

private lemma combined_growth {x p C : ℕ} (hx : 0 < x) (hp : 0 < p) (hC : 0 < C)
    (before : ∀ d z r : ℕ, d*z = x → 0 < r → (∀ t ∈ z.primeFactors, r ≤ t) →
      min p (r^2) ≤ C*d)
    (afterP : ∀ d z r : ℕ, d*z = x → 0 < r → (∀ t ∈ z.primeFactors, r ≤ t) →
      min x (r^2) ≤ p^7*d)
    (s : Finset ℕ) (pr : ∀ t ∈ s, t.Prime) (d : ℕ) (eq : d*(∏ t ∈ s, t) = x) :
    x^(2^s.card) ≤ ((C*d)^8)^(3^s.card) := by
  induction s using induction_on_min generalizing d with
  | empty =>
    simp at eq
    simp only [card_empty,pow_zero,pow_one,eq]
    exact (Nat.le_mul_of_pos_left x hC).trans (Nat.le_self_pow (by decide) _)
  | insert r s first ih =>
    have rs : r ∉ s := fun h => (first r h).false
    have rp := (pr r (mem_insert_self _ _)).pos
    have h := before d _ r eq rp (by
      rw [Nat.primeFactors_prod pr]
      intro t ht
      rcases mem_insert.mp ht with e|e
      · exact e.ge
      · exact (first t e).le)
    rcases min_le_iff.mp h with stop|step
    · apply (tangent_growth hx (pow_pos hp _) afterP _ pr d eq).trans
      apply Nat.pow_le_pow_left
      rw [pow_succ (C*d) 7]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left stop _) (Nat.le_mul_of_pos_left d hC)
    rw [prod_insert rs, ← mul_assoc] at eq
    have recBound := ih (fun t ht => pr t (mem_insert_of_mem ht)) (d*r) eq
    rw [card_insert_of_notMem rs, pow_succ 2, pow_succ' 3, pow_mul, pow_mul]
    apply (Nat.pow_le_pow_left recBound 2).trans
    rw [← pow_mul, mul_comm (3^s.card), pow_mul]
    apply Nat.pow_le_pow_left
    rw [← pow_mul, mul_comm (8:ℕ) 2, pow_mul, ← pow_mul (C*d), mul_comm (8:ℕ) 3,pow_mul]
    apply Nat.pow_le_pow_left
    rw [← mul_assoc,mul_pow,pow_succ (C*d) 2]
    exact Nat.mul_le_mul_left _ step

/-- An effective bound depending on k alone. The exponent after taking
the 2^k-th root grows like (3/2)^k. -/
theorem joint_size {x y p q i j k : ℕ} (hs : Squarefree x)
    (hk : x.primeFactors.card = k) (hk' : 13 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hp' : 5227 ≤ p) (hq' : 7 ≤ q)
    (hj : 1 ≤ j) (small : q^j < k) (sep : 2^k < p^2*(q^j)^4)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    x^(2^k) ≤ k^(64*3^k) := by
  have big := gap_square_size hp' small sep
  have h := combined_growth (Nat.pos_of_ne_zero hs.ne_zero) hp.pos (pow_pos (by omega : 0 < k) 8)
    (initial_bound hs hk hk' hp hq big hq' hj small hy pair)
    (tangent_bound hs hk hk' hp hq big hq' hj small hy pair)
    x.primeFactors (fun _ hr => Nat.prime_of_mem_primeFactors hr)
    1 ((one_mul _).trans (Nat.prod_primeFactors_of_squarefree hs))
  rw [hk,mul_one, ← pow_mul, ← pow_mul, ← mul_assoc] at h
  exact h

/- The roots are used only modulo m. Their symmetric sums have small
integer representatives independent of the size of either root. -/
private lemma small_trace {m a b A B D L : ℤ}
    (sum : a+b = -B) (prod : a*b ≡ A*D [ZMOD m])
    (ab : |A|+|B| ≤ L) (db : |D| ≤ L) (n : ℕ) :
    ∃ t : ℤ, a^n+b^n ≡ t [ZMOD m] ∧ |t| ≤ 2*L^n := by
  have l : 0 ≤ L := (abs_nonneg D).trans db
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨2,by norm_num,by norm_num⟩
  | one =>
    refine ⟨-B,by rw [pow_one,pow_one,sum],?_⟩
    rw [abs_neg,pow_one]
    linarith [abs_nonneg A]
  | more n ih₀ ih₁ =>
    obtain ⟨s,cs,hs⟩ := ih₀
    obtain ⟨t,ct,ht⟩ := ih₁
    refine ⟨-B*t-A*D*s,?_,?_⟩
    · rw [show a^(n+2)+b^(n+2) = -B*(a^(n+1)+b^(n+1))-a*b*(a^n+b^n) by
        rw [← sum,pow_succ a (n+1),pow_succ b (n+1),pow_succ,pow_succ]; ring]
      exact (ct.mul_left _).sub (prod.mul cs)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_neg,abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hs (by positivity))).trans
    rw [pow_succ L (n+1),pow_succ L n]
    nlinarith only [mul_le_mul_of_nonneg_right ab (show 0 ≤ 2*L^n*L by positivity),
      mul_le_mul_of_nonneg_left db (show 0 ≤ 2*|A| * L^n by positivity)]

private lemma small_norm {A C D S L h s t : ℤ} {i : ℕ}
    (la : |A| ≤ L) (ld : |D| ≤ L) (lc : 2*|C|^2 ≤ L)
    (lh : |h*S| ≤ L) (lch : 10*|C*h| ≤ L) (lhh : 10*|h|^2 ≤ L)
    (ls : |s| ≤ 2*L^i) (lt : |t| ≤ 2*L^(i+1)) :
    |C^2*D^i*(h*S) + C*h*(t-A*s) + h^2*A^(i+1)| ≤ L^(i+2) := by
  have l : 0 ≤ L := (abs_nonneg A).trans la
  have x : |C^2*D^i*(h*S)| ≤ |C|^2*L^i*L := by
    rw [abs_mul,abs_mul,abs_pow,abs_pow]
    gcongr
  have y : |C*h*(t-A*s)| ≤ |C*h| * (4*L^(i+1)) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply (add_le_add lt (mul_le_mul la ls (by positivity) l)).trans
    rw [pow_succ]
    apply le_of_eq
    ring
  have z : |h^2*A^(i+1)| ≤ |h|^2*L^(i+1) := by
    rw [abs_mul,abs_pow,abs_pow]
    gcongr
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add x y)) z).trans
  rw [pow_succ L (i+1),pow_succ L i]
  have m : 0 ≤ L^i*L := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right lc m,mul_le_mul_of_nonneg_right lch m,
    mul_le_mul_of_nonneg_right lhh m]

/- Put a=Ap, b=−B−Ap. Then p*b ≡ D. Multiplying the second
polynomial by its conjugate eliminates p with no cancellation of A
in the residue ring. In particular, A need not be invertible. -/
private lemma eliminate_root {m p q A B C D S h L : ℤ} {i : ℕ}
    (qC : q ∣ C) (nz : ¬ q ∣ h^2*A^(i+1))
    (first : A*p^2+B*p+D ≡ 0 [ZMOD m]) (second : C*p^i*(p-1)+h ≡ 0 [ZMOD m])
    (val : A+B+D = h*S) (ab : |A|+|B| ≤ L) (ld : |D| ≤ L)
    (lc : 2*|C|^2 ≤ L) (lh : |h*S| ≤ L) (lch : 10*|C*h| ≤ L) (lhh : 10*|h|^2 ≤ L) :
    m ≤ L^(i+2) := by
  let a := A*p
  let b := -B-a
  have sum : a+b = -B := by unfold b; ring
  have pb : p*b ≡ D [ZMOD m] := by
    rw [show p*b = D-(A*p^2+B*p+D) by unfold b a; ring]
    simpa using first.sub_left D
  have prod : a*b ≡ A*D [ZMOD m] := by unfold a; rw [mul_assoc]; exact pb.mul_left _
  have shift : (p-1)*(b-A) ≡ h*S [ZMOD m] := by
    rw [show (p-1)*(b-A) = A+B+p*b by unfold b a; ring, ← val]
    exact pb.add_left _
  obtain ⟨s,cs,ls⟩ := small_trace sum prod ab ld i
  obtain ⟨t,ct,lt⟩ := small_trace sum prod ab ld (i+1)
  let R := C^2*D^i*(h*S) + C*h*(t-A*s) + h^2*A^(i+1)
  have dvd : m ∣ R := by
    rw [← Int.modEq_zero_iff_dvd]
    have tr := ct.sub (cs.mul_left A)
    have pr := (pb.pow i).mul shift
    have eq := (((pr.mul_left (C^2)).add (tr.mul_left (C*h))).add_right (h^2*A^(i+1))).symm
    unfold R
    rw [mul_assoc (C^2)]
    apply eq.trans
    rw [show C^2*((p*b)^i*((p-1)*(b-A)))+
        C*h*(a^(i+1)+b^(i+1)-A*(a^i+b^i))+h^2*A^(i+1) =
        (C*p^i*(p-1)+h)*(C*b^i*(b-A)+h*A^(i+1)) by
      unfold a
      rw [pow_succ (A*p), pow_succ b, pow_succ A, mul_pow, mul_pow]
      ring]
    simpa only [zero_mul] using second.mul_right (C*b^i*(b-A)+h*A^(i+1))
  have ne : R ≠ 0 := by
    intro e
    apply nz
    have d₁ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (qC.trans (dvd_pow_self C
      (by decide : 2 ≠ 0))) (D^i)) (h*S)
    have d₂ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left qC h) (t-A*s)
    unfold R at e
    rw [show h^2*A^(i+1) = -(C^2*D^i*(h*S) + C*h*(t-A*s)) by linarith only [e]]
    exact dvd_neg.mpr (dvd_add d₁ d₂)
  exact (Int.le_abs_of_dvd ne dvd).trans
    (small_norm (by linarith [abs_nonneg B] : |A| ≤ L) ld lc lh lch lhh ls lt)

private lemma norm_estimate {p q h m C S W : ℤ} {i : ℕ}
    (hq : Prime q) (qC : q ∣ C) (qS : ¬ q ∣ S) (qh : ¬ q ∣ h)
    (hw : 49 ≤ W) (hc : 0 ≤ C) (cw : C ≤ W) (ws : W ≤ S) (sw : S ≤ 2*W)
    (cs : C*S ≤ W^2) (hh : |h| = 12)
    (df : C*p^i*(p-1)+h ≡ 0 [ZMOD m])
    (dg : S*p^(i+2)+h*(p-1) ≡ S [ZMOD m]) :
    m ≤ (3*W^2)^(i+2) := by
  let A := h*(S-C)
  let B := C*(S+2*h)
  let D := -(C*(S+h))
  have first : A*p^2+B*p+D ≡ 0 [ZMOD m] := by
    have e := (df.mul_right (p^2*S)).sub (dg.mul_left ((p-1)*C))
    apply Int.modEq_iff_dvd.mpr
    convert e.dvd using 1
    unfold A B D
    rw [pow_add]
    ring
  have nz : ¬ q ∣ h^2*A^(i+1) := by
    intro bad
    have d := hq.dvd_of_dvd_pow ((hq.dvd_or_dvd bad).resolve_left (fun e => qh (hq.dvd_of_dvd_pow e)))
    have r := (hq.dvd_or_dvd d).resolve_left qh
    exact qS (by simpa using dvd_add r qC)
  have hl := (abs_le.mp hh.le).1
  have hr := (abs_le.mp hh.le).2
  have hsw : 0 ≤ S := by omega
  have hb : |B| ≤ W^2+24*W := by
    unfold B
    rw [abs_mul,abs_of_nonneg hc,abs_of_nonneg (by omega : 0 ≤ S+2*h)]
    nlinarith
  have ha : |A| ≤ 24*W := by
    unfold A
    rw [abs_mul,hh,abs_of_nonneg (by omega : 0 ≤ S-C)]
    omega
  apply eliminate_root (S := S) qC nz first df (by unfold A B D; ring) (L := 3*W^2)
  · nlinarith
  · unfold D
    rw [abs_neg,abs_mul,abs_of_nonneg hc,abs_of_nonneg (by omega : 0 ≤ S+h)]
    nlinarith
  · rw [abs_of_nonneg hc]
    nlinarith
  · rw [abs_mul,hh,abs_of_nonneg hsw]
    nlinarith
  · rw [abs_mul,hh,abs_of_nonneg hc]
    nlinarith
  · rw [hh]; nlinarith

/-- A bound independent of the base p, valid for both orders and either
parity of its exponent. It also holds for any common divisor m of the
totient and the divisor sum at the shifted argument. -/
theorem exponent_elimination {x y p q i j m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hq7 : 7 ≤ q) (hj : 1 ≤ j) (hy : y = p^(i+1)*q^(j+1))
    (df : m ∣ x.totient) (dg : m ∣ sigma 1 x)
    (pair : (y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    m ≤ (3*(q^(j+1))^2)^(i+2) := by
  let W := q^(j+1)
  let C := W.totient
  let S := sigma 1 W
  have cp := ((Nat.coprime_primes hp hq).mpr ne).pow_left (i+1) |>.pow_right (j+1)
  have hw : 49 ≤ W := (Nat.pow_le_pow_left hq7 2).trans (Nat.pow_le_pow_right hq.pos (by omega))
  have cw : C ≤ W := Nat.totient_le W
  have ws : W ≤ S := by
    have := sum_lower (v := W) (by omega)
    unfold S
    omega
  have geom : S*(q-1)+1 = q^(j+1+1) := geometric_product hq (j+1)
  have sw : S ≤ 2*W := by
    have eq : S*(q-1)+1 = W*q := geom.trans (pow_succ _ _)
    by_contra! bad
    nlinarith only [eq,Nat.mul_le_mul_right (q-1) bad.le,
      Nat.mul_le_mul_left W (show q ≤ 2*(q-1) by omega)]
  have qC : q ∣ C := by
    unfold C W
    rw [Nat.totient_prime_pow_succ hq]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega : j ≠ 0)) _
  have qS : ¬ q ∣ S := by
    intro d
    have u : q ∣ S*(q-1)+1 := geom.symm ▸ dvd_pow_self q (by omega : j+1+1 ≠ 0)
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left d _)).mpr u)
  have f : (y.totient:ℤ) = (C:ℤ)*p^i*(p-1:ℤ) := by
    rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp]
    push_cast [hp.one_le]
    unfold C W
    ring
  have g : (sigma 1 y : ℤ)*(p-1:ℤ)+S = (S:ℤ)*p^(i+2) := by
    have a : sigma 1 y*(p-1)+S = S*p^(i+2) := by
      rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp]
      change sigma 1 (p^(i+1))*S*(p-1)+S = _
      nlinarith only [congrArg (fun z => S*z) (geometric_product hp (i+1))]
    zify [hp.one_le] at a
    exact a
  obtain ⟨h, hh, fx, gx⟩ : ∃ h : ℤ, |h| = 12 ∧
      (y.totient:ℤ)+h = x.totient ∧ (sigma 1 y:ℤ)+h = sigma 1 x := by
    rcases pair with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨-12,by decide,by omega,by omega⟩
    · exact ⟨12,by decide,by omega,by omega⟩
  have qh : ¬ (q:ℤ) ∣ h := by
    intro d
    have r : (q:ℤ) ∣ 12 := by
      rw [← hh]
      rcases abs_choice h with e|e
      · rwa [e]
      · rwa [e,dvd_neg]
    have t : q ∣ 12 := by exact_mod_cast r
    rcases hq.dvd_mul.mp (show q ∣ 3*4 from t) with l|l
    · have := Nat.le_of_dvd (by decide : 0 < 3) l; omega
    · have := Nat.le_of_dvd (by decide : 0 < 4) l; omega
  have a : (C:ℤ)*p^i*(p-1:ℤ)+h ≡ 0 [ZMOD (m:ℤ)] := by
    rw [← f,fx,Int.modEq_zero_iff_dvd]
    exact_mod_cast df
  have b : (S:ℤ)*p^(i+2)+h*(p-1:ℤ) ≡ S [ZMOD (m:ℤ)] := by
    have d : (m:ℤ) ∣ (sigma 1 x:ℤ) := by exact_mod_cast dg
    rw [← g,show (sigma 1 y:ℤ)*(p-1:ℤ)+S+h*(p-1:ℤ) =
      ((sigma 1 y:ℤ)+h)*(p-1:ℤ)+S by ring,gx]
    simpa only [zero_mul,zero_add] using (d.modEq_zero_int.mul_right (p-1:ℤ)).add_right (S:ℤ)
  have cs : C*S ≤ W^2 := product_upper _
  have bound := norm_estimate (q := (q:ℤ)) (W := (W:ℤ)) (Nat.prime_iff_prime_int.mp hq)
    (by exact_mod_cast qC) (by exact_mod_cast qS) qh (by exact_mod_cast hw) (by positivity)
    (by exact_mod_cast cw) (by exact_mod_cast ws) (by exact_mod_cast sw) (by exact_mod_cast cs) hh a b
  exact_mod_cast bound

private lemma log_estimate (l : ℕ) (hl : 9 ≤ l) :
    (4*l+6)^2 ≤ 4*2^l ∧ 12*(4*l+6) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2]
    constructor <;> nlinarith [ih.1,ih.2]

private lemma exponent_count {k n : ℕ} (hk : 513 ≤ k) (e : 2^k ≤ (3*k^4)^n) :
    12 < n ∧ k < (8*Nat.log 2 n+18)*n := by
  let l := Nat.log 2 k
  have hl : 9 ≤ l := Nat.le_log_of_pow_le (by decide) (by omega)
  have kl : 2^l ≤ k := Nat.pow_log_le_self 2 (by omega)
  have up : k < (4*l+6)*n := by
    have pos : 0 < n := by
      by_contra! zero
      rw [show n = 0 by omega,pow_zero] at e
      exact (not_lt_of_ge e) (one_lt_pow₀ (by decide) (by omega))
    have step : 3*k^4 < 2^(4*l+6) := by
      have high : k ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
      rw [show 4*l+6 = 2+(l+1)*4 by omega,pow_add,pow_mul]
      exact Nat.mul_lt_mul_of_lt_of_le (by decide : 3 < 2^2) (Nat.pow_le_pow_left high 4)
        (by positivity)
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact e.trans_lt (Nat.pow_lt_pow_left step pos.ne')
  obtain ⟨s,t⟩ := log_estimate l hl
  have nt : 12 < n := by nlinarith
  have b : k < 4*n^2 := by
    by_contra! h
    nlinarith only [Nat.pow_lt_pow_left up (by decide : 2 ≠ 0),Nat.mul_le_mul_right (n^2) s,
      Nat.mul_le_mul_right (4*n^2) kl,Nat.mul_le_mul_left k h]
  have ln : l ≤ 2*Nat.log 2 n+3 := by
    have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have w : 2^l < 2^(2*Nat.log 2 n+4) := by
      rw [show 2*Nat.log 2 n+4 = 2+(Nat.log 2 n+1)*2 by omega,pow_add,pow_mul]
      exact (kl.trans_lt b).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high.le 2))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp w
    omega
  exact ⟨nt,up.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

/-- Conversely to `exponent_window`, bounding the exponent of the larger
prime bounds the number of distinct prime factors of the squarefree term. -/
theorem count_window {x y p q i j k : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hk : x.primeFactors.card = k) (hk' : 513 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hq' : 7 ≤ q)
    (hj : 1 ≤ j) (small : q^j < k) (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    2^k ≤ (3*(q^(j+1))^2)^(i+2) ∧ 12 ≤ i+1 ∧ k < (8*Nat.log 2 (i+2)+18)*(i+2) := by
  have df := two_power_totient x
  rw [odd_support_eq ox,hk] at df
  have dg : 2^k ∣ sigma 1 x := by
    rw [← hk,(squarefree_products hs).2]
    apply product_even_power
    intro r hr
    have := (odd_prime (n := x) (p := r) (by rwa [odd_support_eq ox])).2
    omega
  have h := exponent_elimination hp hq hne hq' hj hy df dg
    (pair.imp (fun z => z.2) (fun z => z.2))
  have qk := (Nat.le_self_pow (by omega : j ≠ 0) q).trans small.le
  have base : (q^(j+1))^2 ≤ k^4 := by
    rw [pow_succ q j,show k^4 = (k*k)^2 by ring]
    gcongr
  obtain ⟨l,b⟩ := exponent_count hk' (h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 base) _))
  exact ⟨h,by omega,b⟩

/- The quadratic has a unique odd root modulo 2^(k-1): its linear
coefficient has valuation one, the quadratic term is divisible by four. -/
private lemma root_unique {C S h p P k : ℕ} (hc : C%4 = 2) (hs : S%2 = 1)
    (hh : 4 ∣ h) (hp : 1 ≤ p) (hP : 1 ≤ P)
    (one : (p-1)*C*S+h*(p^2*S) ≡ h*((p-1)^2*C) [MOD 2^k])
    (two : (P-1)*C*S+h*(P^2*S) ≡ h*((P-1)^2*C) [MOD 2^k]) :
    p ≡ P [MOD 2^(k-1)] := by
  induction k with
  | zero => simp [Nat.modEq_one]
  | succ k ih =>
    cases k with
    | zero => exact Nat.modEq_one
    | succ k =>
      have back := Nat.pow_dvd_pow 2 (Nat.le_succ (k+1))
      have prev : p ≡ P [MOD 2^k] := ih (one.of_dvd back) (two.of_dvd back)
      have push {a b : ℕ} (eq : a ≡ b [MOD 2^k]) : h*a ≡ h*b [MOD 2^(k+1+1)] := by
        apply (eq.mul_left' h).of_dvd
        rw [show k+1+1 = 2+k by omega, pow_add]
        exact Nat.mul_dvd_mul hh (dvd_refl _)
      have sqr := push ((prev.pow 2).mul_right S)
      have sub := push (((prev.sub_right hp hP).pow 2).mul_right C)
      have eq := Nat.ModEq.add_right_cancel sqr (one.trans (sub.trans two.symm))
      have half : C = C/2*2 := by omega
      have c : (2^(k+1)).Coprime (C/2*S) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ C/2)).pow_left _ |>.mul_right
          ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ S)).pow_left _)
      have canc : (p-1)*(C/2*S) ≡ (P-1)*(C/2*S) [MOD 2^(k+1)] := by
        apply (Nat.ModEq.mul_right_cancel' (by decide : 2 ≠ 0))
        rw [← pow_succ, show (p-1)*(C/2*S)*2 = (p-1)*C*S by
          nlinarith only [congrArg (fun n => (p-1)*n*S) half],
          show (P-1)*(C/2*S)*2 = (P-1)*C*S by nlinarith only [congrArg (fun n => (P-1)*n*S) half]]
        exact eq
      simpa only [Nat.sub_add_cancel hp,Nat.sub_add_cancel hP,Nat.add_sub_cancel] using
        (Nat.ModEq.cancel_right_of_coprime c.gcd_eq_one canc).add_right 1

private lemma even_power_lift {p P n k : ℕ} (h : p ≡ P [MOD 2^k])
    (even : Even n) (par : 2 ∣ p+P) : p^n ≡ P^n [MOD 2^(k+1)] := by
  have sqr : p^2 ≡ P^2 [MOD 2^(k+1)] := by
    rw [Nat.modEq_iff_dvd,pow_succ]
    push_cast
    rw [sq_sub_sq, mul_comm (↑P + ↑p : ℤ)]
    exact mul_dvd_mul (by simpa using h.dvd) (by exact_mod_cast (show 2 ∣ P+p by omega))
  obtain ⟨m,rfl⟩ := even
  rw [← two_mul, pow_mul, pow_mul]
  exact sqr.pow _

private lemma exponent_period_le {p i m k : ℕ} (hp : p%8 = 3) (hi : Even i)
    (hm : Even m) (order : i ≤ m) (eq : p^(i+2) ≡ p^(m+2) [MOD 2^k]) :
    i ≡ m [MOD 2^(k-2)] := by
  by_cases same : i = m
  · rw [same]
  have lt : 1 < p := by omega
  have even : Even (m-i) := by rw [Nat.even_iff] at hi hm ⊢; omega
  have c : (2^k).Coprime (p^(i+2)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ p)).pow_left _).pow_right _
  have cancel : 1 ≡ p^(m-i) [MOD 2^k] := by
    apply Nat.ModEq.cancel_left_of_coprime c.gcd_eq_one
    rw [mul_one,← pow_add,show i+2+(m-i) = m+2 by omega]
    exact eq
  have lt' : 1 < p^(m-i) := one_lt_pow₀ lt (by omega)
  have vp : padicValNat 2 (p+1) = 2 := by
    have a := Nat.pow_dvd_iff_le_padicValNat (k := 2) (by decide : 2 ≠ 1) (by omega : p+1 ≠ 0)
    have b := Nat.pow_dvd_iff_le_padicValNat (k := 3) (by decide : 2 ≠ 1) (by omega : p+1 ≠ 0)
    omega
  have vm : padicValNat 2 (p-1) = 1 := by
    have a := Nat.pow_dvd_iff_le_padicValNat (k := 1) (by decide : 2 ≠ 1) (by omega : p-1 ≠ 0)
    have b := Nat.pow_dvd_iff_le_padicValNat (k := 2) (by decide : 2 ≠ 1) (by omega : p-1 ≠ 0)
    omega
  have h := padicValNat.pow_two_sub_pow lt (by omega) (by omega) (by omega : m-i ≠ 0) even
  rw [one_pow,vp,vm] at h
  have h₁ := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
    (Nat.sub_ne_zero_of_lt lt')).mp cancel.dvd'
  rw [Nat.modEq_iff_dvd' order,Nat.pow_dvd_iff_le_padicValNat (by decide) (by omega : m-i ≠ 0)]
  omega

theorem exponent_residue {C S h p P i m k : ℕ} (hc : C%4 = 2) (hs : S%2 = 1)
    (hh : 4 ∣ h) (hp : p%8 = 3) (hP : P%8 = 3) (hi : Even i) (hm : Even m)
    (one : (p-1)*C*S+h*(p^2*S) ≡ h*((p-1)^2*C) [MOD 2^k])
    (two : (P-1)*C*S+h*(P^2*S) ≡ h*((P-1)^2*C) [MOD 2^k])
    (a : S*p^(i+2)+h*(p-1) ≡ S [MOD 2^k])
    (b : S*P^(m+2)+h*(P-1) ≡ S [MOD 2^k]) :
    i ≡ m [MOD 2^(k-2)] := by
  have base := root_unique hc hs hh (by omega) (by omega) one two
  have push : 2^k ∣ 2^(k-1+1) := Nat.pow_dvd_pow _ (by omega)
  have lp : p^(m+2) ≡ P^(m+2) [MOD 2^k] :=
    (even_power_lift base (hm.add (by decide)) (by omega)).of_dvd push
  have sub : h*(p-1) ≡ h*(P-1) [MOD 2^k] := by
    apply ((base.sub_right (by omega) (by omega)).mul_left' h).of_dvd
    rw [pow_succ'] at push
    exact push.trans (Nat.mul_dvd_mul (by omega) (dvd_refl _))
  have c := ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ S)).pow_left k)
  have eq := Nat.ModEq.cancel_left_of_coprime c.gcd_eq_one
    (Nat.ModEq.add_right_cancel sub (a.trans b.symm))
  rcases le_total i m with l|l
  · exact exponent_period_le hp hi hm l (eq.trans lp.symm)
  · exact (exponent_period_le hp hm hi l (lp.trans eq.symm)).symm

/- Read the exponent in radix 16. Keeping the intermediate residues small
lets the kernel check powers with several hundred bits in their exponents. -/
private lemma digit_power (p m n e : ℕ) (size : e < 16^n) :
    (List.range n).foldr (fun t a => (a^16 * p^(e/16^t%16)) % m) 1 ≡ p^e [MOD m] := by
  induction n generalizing e with
  | zero =>
    rw [pow_zero] at size
    simp [show e = 0 by omega, Nat.ModEq]
  | succ n ih =>
    have small : e/16 < 16^n := by rw [Nat.div_lt_iff_lt_mul (by decide)]; rwa [pow_succ] at size
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have h := ((ih _ small).pow 16).mul_right (p^(e%16))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod'] at h
    simp only [Nat.div_div_eq_div_mul, ← pow_succ' (16:ℕ), pow_zero, Nat.div_one] at h ⊢
    exact (Nat.mod_modEq _ m).trans h

/- On [a,b] the exponent residue is smallest at a and the upper
bound (64/27)·(3/2)^k is largest at b. -/
private lemma residue_interval {a b k m : ℕ} (lo : a ≤ k) (hi : k ≤ b)
    (test : 64*3^b < 27*(m%2^(a-2)+1)*2^b) :
    64*3^k < 27*(m%2^(k-2)+1)*2^k := by
  have mono : m%2^(a-2) ≤ m%2^(k-2) := by
    rw [← Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right lo 2))]
    exact Nat.mod_le _ _
  by_contra! bad
  have h := Nat.mul_le_mul bad (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (b-k))
  rw [mul_assoc,← pow_add,mul_assoc (64:ℕ),← pow_add,Nat.add_sub_of_le hi] at h
  exact test.not_ge ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 27
    (Nat.add_le_add_right mono 1))).trans h)

/- Index 0 represents 7³; index a > 0 represents 4a+3. Only prime
bases need witnesses. Check the two congruences once modulo 2^512,
then bound the truncated residues on a cover of [13,512]. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma certificate {q j : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hq4 : q%4 = 3) (hj : j = 1 ∨ (q = 7 ∧ j = 3)) (small : q^j ≤ 856) :
    let C := (q-1)*q^j
    let S := (q^(j+2)-1)/(q-1)
    let h := if q%8 = 7 then 12 else 2^512-12
    ∃ P m : ℕ, P%8 = 3 ∧ Even m ∧
      ((P-1)*C*S+h*(P^2*S) ≡ h*((P-1)^2*C) [MOD 2^512]) ∧
      (S*P^(m+2)+h*(P-1) ≡ S [MOD 2^512]) ∧
      5*2^501 ≤ m%2^510 ∧
      ∀ k : ℕ, 13 ≤ k → q^j+2 ≤ k → k ≤ 512 →
        64*3^k < 27*(m%2^(k-2)+1)*2^k := by
  let data : List (ℕ × ℕ) := [
    (2961219473021589570293237199214848516561251897024403710572581246431316211519251994375082461613447595752379194057189576543786338963398613948181636632746803,1896412415012328948529924461771299237460062416695091726403266374334416425371390848609800141765196193222635227229620053000661525245799815058189523202108928),
    (6551818078552015559042628078754493920950274754730807404281334121170919515094085979172013820550545408338652742278337583925422110263870261918264443945257107,2507040567966557757451612643946968465279423018809427377018240733016202613052501316220568573950736197251021468734526773330510754201163701145801614078110592),
    (1521757908143028537097067011228965789301338959160224073918013005501557683666972045654457761705836197561782013752211733476013482337768842385380304231519339,2826169050312185648196732350289010070923639455946175006113722748962553640864557912227482850960871434788128780271478974375310098030994139795257486492190312),
    (0,0),
    (2270568918450788353347991795204275548207390692182284137720583526276454787166832617623923715194396915266084986741896252167706421155562445717924711998109427,389741505243091186065920985446082277288674924920103857669560113634994714801215420272502080140939118946153763410188751708911570254936124758879423649321956),
    (2616614898712224844219006426604763756648056813076837758901324530508752096230041181622155899856456356191541056347349838728460004015707093515121437888670659,469942393120152267229425086698623139796260668063824847158656983444237525488667408504164068141222340137765663823188726846102973850478947842047028822763240),
    (0,0),
    (1377704788219354099056227107160185238536290761079294200093692726866599719866536672366784888432973407715827222914391884768092305840359104989774419595500795,1703369849587042268796154357535256540570214673363182087471320718765215573129314808222400606785718498961459711278070459910069937460700273069989746400151284),
    (0,0),
    (0,0),
    (4015231846903900307805304246889303060448778254622708449278838500600418804523642347174540998784259116655003305013071145741606415044479034810617531117675787,1056634175150901138470125640909171584819182288022243889851511486779031604167634877708680314432450561648527608232967373944976172223508135241108680888748472),
    (5469469234120188711152491511788475724770056123525814039716008956803066638940546352089288861371667832446938428369905700786608389696257555167826188131408811,119206993547544615869854903699929288834127172124697849396410032855890565326263420931544152294110587490943237843645703698506659476558695793780086735322780),
    (0,0),
    (0,0),
    (2434960142110716049101774787627003120485016888003837692296888855821302088196463155664307295836844101849814105248220966536323597281050989807796994993471963,2668172412459682982140403830810306164870270190763122941932472138461251813910677120454420439164482851654545852983540915138164829174197923127836242373319680),
    (0,0),
    (2936716483202647206580313269268739181154295595882953629817630262925312086783384048303029997300291235882670805270844085841941031580233219249133993981568995,991780545763040604313429262958704708031395922416259933650772543711927012581175514430826210053494650034688168147703267821673552256955141429903667734906492),
    (4721694217086338062008962388472120088558525792959294480032033556083038992653374547535629342879295458725047025000592782721750456685392246866994562930530131,1731281082513584468469762508606441042285644985464098046144732580372486656411895014601017443311604151230518128352080153297320897129860650074208800116208544),
    (0,0),
    (3963203618910133235378933470908560829932679416661739800907381472464604421275353987771101003231879622671850347622997948445554306626906544691351745787737611,1752613454244376455293489091044624568982400968041669907583158107658974586951848102642197746575661181994607414745237827644162814334784579848551001597603756),
    (2771727614395675330921716737216297096255531263237726042236612927984573202252994055420309037970038401131856661899374409815029314142684032306334285702010419,1435243072282344784702245861778627646632528310224537149138046424619892518221801671964548810088288827791606695514962417412349889337699522704479645672938628),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (5380405136670125419432931553837742865420042986218235825314224122653404641929499871502452471067378663380344182478207474088593675944161525264076514210402483,3210990428833893534718290398361971562369520564352428764843507616240971039191159917559908187743772945925523590987558142726516909284296862741929258434869296),
    (1735161257802388358427798643692009189613682377936502294131589869124052498541942716578706332238103193185356245210267137780533321430735570461146195857902155,2453218133830158885150451700624007745750157268097998282814097035099999429352517123518270275795390172488873631609550575947504040505318965900533638778845528),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (1430571515481766687702899887055577924026013060493699089204186184871540007927376367844541244202991277672238463703387820487943353662063319629650471781178907,2427283861933462932156294306347440895298164511514295641918642361657640534611985588457664498836163268041652132301794194263503851783143305865407738322365092),
    (5624673406740010294395943155398037877801153765284323288550421631352483075988104619845296493960725451394479347915432180349251320424248166465574160537520931,2529851986820662497948044061338681417370755817871343300144809495715685907987238760181083819840577237706748336351241149733216176937001054043354283567931420),
    (0,0),
    (2704854288877237642293082628606825047907171033795254257946664701558055185824976379102738409067245468035798010444754372987344721054140977314407670629801707,1783610074677587577259174190721239494725752798181844760106749913800556468919386829726858208636753177603743837519528147724692320284700320497731667932059048),
    (0,0),
    (0,0),
    (4518984910584029629373333351607079276805060589102149075726391155358175169924840736252723211825235187460209276314372320980938786410572142449390670669771075,2818797277225909880224937127212491663028942326694476194950324974770417453211106665315852335602579174316108248007979273706386728123238807696789091582219560),
    (0,0),
    (0,0),
    (1770387360739986648860461063588251357381543967620766609885702247795078533610809046240680265523807874734884030822519425320880752619725410030861212593190595,828986635087085709226305292774896698077686649860903851143326935424053400655355993909877902609996360128365860995606376952706597870674103241925250000608364),
    (2401793429904831509012268348314368753850643423983931516776004084616684620074020617149455060252400609391259811148268144252606198066854979643297953114695539,3230386458993171015320436263639829735290137224891791998379168419794280829903755132752678037028294104011213436996466987824820793672955739784869515438455376),
    (0,0),
    (0,0),
    (5674300935829457708460344480047584397387859527648240331797370657980949074300815679048854038648403751520054944770109639249565583853788204294157307619620627,1449242608684805845554868501029251951369775886699373907437982177763748212441374390510075796312663512463827993447967860839946641486908904261730591235655924),
    (0,0),
    (0,0),
    (3645129593531017770862720941003907808234100937912694588709763995097629920094966704599785432448070429774916777073482699041108974212714319251027240496696027,3015499756471443896398198160906090904804335656457389183176659134833731480533865544821668580692932157084569124623733409404202000633855258572136843713632452),
    (0,0),
    (5079593839789474136487157635347413583112063901497275162829523607347856789392913660516283642182194709106674600182077165959233596647048485231204029037053139,2420786363297934908676364397894717970817355056798861703564998190988350750523354019057282753437615435875307389426155210591220583287190011650094219270203360),
    (0,0),
    (0,0),
    (1782495181030928712346793127765125276435299430667585427777289011377624375273701868037917443897702721362407499320628669539130721716342139159421203159164083,138391608209186038886463473501430554695998794398127821593074853404525242553868468759153052560505396908086998554145907927851934604313859374793250448005572),
    (0,0),
    (0,0),
    (3051300659602029915194349403838274026209226727356507735128742468575416328558721090648912556024464716981427316302006573663623471430128879464697611846728507,2256591409461221588896990240686008668231407868690371453829404734022145639427865392167514222275005771750705111159282054843924145189035668563739175384550228),
    (271305016982162039950537360121482422726185202775482880320361183155787309611714885066555767477441324708886680445447215691169564454453989061429385407578627,1177262757363123816989502392057714500397012733770660702399733814671269166902843765485026192612655523601229807952110981064832364725758993028335800638639116),
    (0,0),
    (0,0),
    (3060584090770236629748918706800153757723646715918300754951057517408559582072629419727805884543486942677970248999823268132960910980423789529464164400340459,539128186145127190380627460807240379572097953973128522181658800041851044961388405476600620113527816705176964608128685663574235039052663025228913312687100),
    (0,0),
    (0,0),
    (4377446137437648329347305201524637668666201923485205203170937002453886851137460806032993500880395578258791779879364103531752969249568369719711411780294043,290595164560400082733860946648195845160707261114491560490019724334950260074035266082256097614243714359445063413352174163433045126036396693273752260780512),
    (0,0),
    (0,0),
    (5194798311188834095005254184259759437884972350120398178213525970531075195869109932664177413384564318802268651663637176786741023877393063420260520917001107,1766917821125246647633747984591406778542983584606411406717945358988458908415393329948298080484010862529829802749095702153506325234137914963195082946630656),
    (0,0),
    (37392839888877773103977215515468982934440181243714596297632113507032795684044127287808222259511014794880729466714756742833640781892253923337472788340811,1630138572194168905447444738865139078514174235535856090076901042144904813130000410790241320018136907549429089076058320921216619073340340009873111732675340),
    (0,0),
    (0,0),
    (5097890177239364487622007188085713543138394952460673167802132254068970543587907087848754526676563326552705742123076570917628469253740894279444761495345211,1001124077283651881723633511866052040281584398383635423840463741456773339628020261172834062467138352568826165511542544046072834438473411375812400229971120),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (966428491641781568242293955718150948133820259939848887128620451352783781587137915704646867088488536782736974462818051270508031954056826471172415671211411,499121008281073059422352637513847561536816260890613752146625340005794692601350389139510352654506472066832192733009465315526403890509239513102402918425140),
    (1475541211097377497416968720623987387710407043619126642916936216436616043560368982128799512289052793364965490356277994042136054048571275765781981997987363,2270498894748888556378132439787488253090468649260249771459611067040638088877518216682008297669922869386213141675359558765519986586072056036649416692081784),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (2766931580890046579048449400320346312388210147155292096044774315865175999267404073694373861481031068630874215519039881396852337240727483574346563552261803,964264801687441811772585338169370172141554988530287098078273521255635680701645843561266673870066160118823779811394958846732345080578461970892218046219912),
    (0,0),
    (0,0),
    (0,0),
    (2217469656849659304371154930122065888341960601814070981204591232827136753644724342886367564472988117040020707609567590750801233737675158056253999135834491,685419500583201419274806924764405561964150541522197573733134827265871754353392935904345444485160224356481465120653718929800139680825296513589220117581648),
    (0,0),
    (0,0),
    (6511433354140442991972397020074828942606948660675005231088678455883508639851219568241378381530273176009176067500517023343577074685126910205177230294993843,1547727344929732759700242899598076735670072574338762145533207619542672394170844377858267051210121111352922625790636944580016923525462732376243070138337456),
    (0,0),
    (2353497465474757413647597729910942123619933340344827474170016008638192227776886854917312701461750095709927482496177741727912567433017952621495997111062379,598523326438775190956765481340359641803845618607885248311503852851792874354210704564533522433417610497040505447464245329962920762909230823380885591344700),
    (0,0),
    (0,0),
    (4759875856073036124313301193666899223916451528361815562952924032743754417765966349363909242154242493895027094960709384490624199281044871755178179184846875,287391149889230276628109756128709564758709782432567010387567881217356261052387763732274068108742005201516410143127431332317324957757205136471174631900960),
    (4721891141121517208148837005716329515136174388365406104644129711902990417191774073294529347467282048205001154697152587203472624058492050137770416228659483,3018343345774982105282299771231087240742483136750885161907100049942997339958981367418999379567975260112847292009447948701173726132903498249689305699080996),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (2394963938275596007235670064063255704309411341033945022470869356248476336724094563426585848968505489757555268957727049563301626858379399331647563023860675,36097004679688657452356143622961487776572502988416160210940737638530530461329065971006186733884303260935074106967021934626232433399146804954984424936172),
    (0,0),
    (0,0),
    (822912936366895049161149370992369964301861047313560302688702758480290770299497395172036325013594852422694689251141533321084032826911457167953609969668139,1725119064539360247469943009085928426530014719374462676097440339695297535778585159481101519035916820207391130355125228510225808425596092016150256370208092),
    (0,0),
    (4607209949198130120427184729165287215021553839112086715329202227081862472585213302337453228660285419701497355928945669570384648374716757120780504436485027,3183274346119597515921932189060656085109781245209197410253763045897250851074051601004091248960346550402297418704712599758903592540089494274740166258417336),
    (3672788745529756135665064951504388963774782892755334567429650537176268592081724745653928862267476864912803426762066081345900650544841622871255818470955355,2619180909950604970279350601989501234520365807237394095381224287589579410556126194717338781612097088491994178828905828017454605350726955715399335075455936),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (267131038206936347165270960414216788856059171126640133194886855905877697337831030989700463957724547881772472765384296569302853482799739778966971394488971,1742233069017717450511782385657457070291103921340440083565876324672561393887720835691470463383648281983974014855021076531508259022210572294297660516924012),
    (3712108283746010647226365489605987626792837296686422970212171458880010196699941159059704112164356843673161174198450703306104026408745867412486664810332595,1484221764903729849063193293338471396041738677361619100295289889317830103328839200109778041917027998036496811027403740886811523326634955365828648517764164),
    (0,0),
    (0,0),
    (5655508119311643102839436931565208628023579734723097957182842274667336060204984073045055000705665503600323602661990300154052150738336567565027243418496571,3160808711833647531788725313092871809749430901923309749573643253147558365909941192993234442978877078748483954216901453555251030460506265756973470333146068),
    (0,0),
    (4439791719601527147716829941996612348239509901467440770106604721278290095789100907817929953820266349380974768552909630470422237019246364800055237948713267,672194829319506730027424770414335408225315427663668856047211938797580852579883606942631403103790441925312564273680466581688625399123570352915615690856688),
    (5702863156227035358767630062163691472353948890288244541478937116956364248212731623483261888165178379808265664581169455958853586640774077530204530993387979,1894350682167746180237067704450419101341706568166259398667799368315813869306971574133084987993790108593165017333900073507993494951400615740249312596980504),
    (0,0),
    (1856519192006878652852455524780179342625170728064719646384619042177123818864438724338490588066169725165323413492065940483891541502255777289967226787801939,747130604622601629290528417494597844364817470343492187459423380847350080645908731163543414046958050277368993899852491236658393824565093685630534961792532),
    (223481857543609669276096465428260434628374458124324574926630630198525022626218596284993884333783382447468873606812530701900648255404494708710942372777571,1132421505684309901548208997731765587870611370496183036874172823120976302553752398759462592962329154890173220829555561625455524953126434327653316477634008),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (2847542033100368673427761865433778649353162187232543676277542235714539739414935968259100835928525393249261746441006959550022201058621432085885849157009003,747480531440823966496887257022929940874712412856902032695631096622887919744300374721531797302772975893556071428079176378432017895554750415075578913006440),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (2701179454662067076514751536446176871877025098049119426261841137930799438970914739326838697627869515969605515134882690207255160853689220520934824449100355,1000918115566002074039084698457491530333701619245721529929231173400848739378435664591369704851960452542344477360487581754483797156552648539111395523503660),
    (0,0),
    (0,0),
    (0,0),
    (1719479745211689051909451072065089388698191547250807828160994923264273087475030470814088678386434355708199111980485688325681544708801987466521011607212691,2852117261088187496964127402770502251115298844132641735693205228907274521667703251781162996339267175831094749669432027122560241518266135057257801443247284),
    (0,0),
    (3941807932369744039207785137834908914044304322268999100753587880482947370892453571724392996196507178765221808239966933292236924699724001800156623292730331,908987542538363624968177354746582341697572602629137051758614904598187658667724407277468330848870717279194197326305596347680431247535445920127666059915520),
    (0,0),
    (0,0),
    (0,0),
    (3756296908265795864932823725866913227201874287064688506154346351417241264460891223901836020160910203927273737661677836414855765140451150940283661892897707,907752688548805101244804644662608486539814218010852315390852108190041410928377036449248315796302467079785376498850393229345814083257521609854552880530696),
    (0,0),
    (0,0),
    (1977361717517601139154508413497288662894373415454943841022236559025431248983599118235064545407529475497972971807630027543908156330077041290230067439889539,470885531588121244559405943261172673446411577022352009651167359528508148661406505688346062441398932239397331033813962825763475773965540494551812242110728),
    (0,0),
    (4284797360291559654474082232739755853778204053558884096324128207479941450618069693614097679366269891332139372735336757558095609309197409887270969433933755,499930139517288656861600107435090484256929242483385259352466129443252595616355276973780420206125433493474692054494695285646778632316782573939959968075796),
    (0,0),
    (0,0),
    (6222497267235681245176233107069507919465575772316894759329721015912122612572992327532451425133184259821117796847164870905612518308289619234910976190575691,1863784711676238725004608727517949083543624588698839726725189475824076584168036310911733881502481965971904277190463796865414647058331199705044161054811736),
    (0,0),
    (0,0),
    (5237144922310569679006361625399412449861047350514472899906832853214812684371863548399487202429757594527362094970790980479256784623499827127199228463817699,2238013564632223542658171062500400246975146019247278147717745476759148574161236958869480130243732207176756067591172412587842491330206532116773578880772120),
    (0,0),
    (0,0),
    (1156896327856654977395639871834054875735652120677092484444351883060266874004058136411372011909400724440743354832739739887127263752901152917507935556035875,769357215151169451576078771531687328366903221630886726724045011429164303869945028346461355749072552050018328979095649293955408109986530557493494381608220),
    (4218875435806563778221783544027426444943265034295798754329102752175237948170195272329734253293504391309032229786703890993891300543326315697675292731378707,2357293256369632901307576177958579823454167817802146444031038382662020228139252741342558064968851533362125711941125014894659552908403582635129125676980416),
    (0,0),
    (0,0),
    (779554775169166630465773325017634976814935774433708390659442004130653526489467371312491683017258862615119953650823509972048139143864481603217520574439283,959415326511663712578907621311088381270210585266951899896371888105564825858260290327587635238491847262236128184617666499703864216813112177020012732268068),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (6625828790676299581195695892781645102052369313762291603586156197946226028496673468148002643046728436352679872068018963216250022969011143362243131759069579,2395814397102132328821472391652425081559543806503518196154469964256117606666175548640978344419288999836620609412697587978452466375948193873208146162983416),
    (0,0),
    (4242685165842656234932941088439585116438323794109675510639194461072503027237286865442610166966697969759393370711654450553362715474588699176129372685250835,482184128996168018476774145469719068888428123380239177994161079995152188143754815556688956876674924187757744434533703159579851371398982915522291074207220),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (1487862871011045969562501381561095355695644003442159418018905618130693885753524909571500291594794243625637256915448422523513876681897880926540707801611659,677747289940376413084937368267921563085593869035030216767941931511039101706936203009647816568143311836261169097403437928544193259916183363813684747675372),
    (0,0),
    (38042768314625988258531723310798500628267241535296946245200328364437909753853585713000251350886576208817450406883268543521430357289366180405964579754499,2362662681344722293270955863477201703200725362756584947202982759532244440748659419674945836675421299436738229195403417594497924278297416759725324670639944),
    (0,0),
    (0,0),
    (2941396050768520461215474564430134126650718409441463243459928045327377310266940159835976315009835484646197503369190446610242093891765937949070757374024707,2235740412437846636499702057822407112412432081942469112398202590073032269818750241013747274769270412506801394614554429292546388187147577437807068417448204),
    (4517435342776616782580005665419485084864519028820626724249511704213184874649373431559615465973399100658250103121654482673965718105366717385314369120412723,170299645252807983655372373082598259269786994336015272489195394787156516307600875852139004055364516463813088472291973701013920912584361887530192534030704),
    (0,0),
    (3451427803709521752077228636292604605768814229618525283497278189132058521194526466574992321453698957898416665796423288787811443565518251460911936548430827,411971774325478025471785296098237774184307724796060178744248707854799478242661642183850312481255486117436553653661046059246919711751253957411591396478204),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (5686871642765479086884982555809209223813641686830279867043193852201411841732840323946009672074219798644273407419348812729651339266332641357477351988039155,2637653123063422585986631576419633486892608040092324583205632454727437105969518435289210839063258030776587714185358460527523538764369747967646517282358116),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (0,0),
    (5153827974507656559831077049696975732531685732143966767880366837949982161554363417318766229486369942382946224076417578660427409038708079170448468528153611,977743279812750285289335107319407601680635475419227138350918698955461461154182193926391678419274717176955821916836923056343207981369309437817766331653432),
    (0,0),
    (0,0),
    (4358205029815192036078169202133603538487568932757565132116686557320361435543864107025136828367988044707883896583696087373546070802580065175110804485164067,2007811599226911023999623091893576884956276762408090891711007318691024077999909692491647568919145301683907814961479947332940151512878120042108462984310136),
    (4325183604595180254003655248000445774758559561710409571308200552067144452162245429563312920265603123691144767008311236031648572978982792694220119167217883,164921728558756076861752993322829093111665161403581578777861128900712793357304092759883564001033190877207249586973630236752745192652505736365680023182208),
    (0,0),
    (0,0),
    (711875899903075736013256938348703543221703232957190203412101806887560916818026961034399683861117771546723069541918210897952174674591411437253232025512019,1466694381823924670725396576906956359465892065398271977375859191508280868794201500058272104234647338028603998952206305106632201367480220639265779696368928),
    (0,0),
    (0,0),
    (0,0),
    (0,0)]
  let blocks : List (ℕ × ℕ) :=
    [(13,14), (15,16), (17,20), (21,23), (24,26), (27,37),
     (38,55), (56,85), (86,136), (137,222), (223,363), (364,512)]
  have cover (k : ℕ) (l : 13 ≤ k) (u : k ≤ 512) :
      ∃ s ∈ blocks, s.1 ≤ k ∧ k ≤ s.2 := by
    simp [blocks]
    omega
  let valid (a : ℕ) : Prop :=
      let q := if a = 0 then 7 else 4*a+3
      let j := if a = 0 then 3 else 1
      let C := (q-1)*q^j
      let S := (q^(j+2)-1)/(q-1)
      let h := if q%8 = 7 then 12 else 2^512-12
      let P := (data.getD a (0,0)).1
      let m := (data.getD a (0,0)).2
      let power := (List.range 128).foldr (fun t b => (b^16 * P^((m+2)/16^t%16)) % 2^512) 1
      q.Prime → P%8 = 3 ∧ m%2 = 0 ∧ m+2 < 16^128 ∧
        ((P-1)*C*S+h*(P^2*S) ≡ h*((P-1)^2*C) [MOD 2^512]) ∧
        (S*power+h*(P-1) ≡ S [MOD 2^512]) ∧
        5*2^501 ≤ m%2^510 ∧
        ∀ s ∈ blocks, q^j+2 ≤ s.2 →
          64*3^s.2 < 27*(m%2^(s.1-2)+1)*2^s.2
  -- Separate kernel checks keep the intermediate powers of each batch local.
  have batch (s : ℕ) (hs : s < 8) : ∀ t : Fin 27, 27*s+t.val < 214 → valid (27*s+t.val) := by
    interval_cases s <;> decide +kernel
  have idx : ∃ a : Fin 214, (if a.val = 0 then 7 else 4*a.val+3) = q ∧
      (if a.val = 0 then 3 else 1) = j := by
    rcases hj with rfl | ⟨rfl,rfl⟩
    · rw [pow_one] at small
      exact ⟨⟨q/4,by omega⟩,by simp [show q/4 ≠ 0 by omega]; omega,by simp [show q/4 ≠ 0 by omega]⟩
    · exact ⟨0,rfl,rfl⟩
  obtain ⟨a, qa, ja⟩ := idx
  have row : valid a.val := by
    have r := batch (a.val/27) (by omega) ⟨a.val%27,by omega⟩
    dsimp only at r
    rw [show 27*(a.val/27)+a.val%27 = a.val by omega] at r
    exact r a.isLt
  unfold valid at row
  rw [qa,ja] at row
  obtain ⟨p8,even,sz,one,two,low,tests⟩ := row hq
  let P := (data.getD a.val (0,0)).1
  let m := (data.getD a.val (0,0)).2
  refine ⟨P,m,p8,Nat.even_iff.mpr even,one,?_,low,?_⟩
  · exact (((digit_power P (2^512) 128 (m+2) sz).symm.mul_left _).add_right _).trans two
  intro k l r t
  obtain ⟨s,mem,lo,hi⟩ := cover k l t
  exact residue_interval lo hi (tests s mem (r.trans hi))

private lemma shifted_equalities {f g x y k l : ℕ} (hk : 4 ≤ k) (kt : k ≤ l)
    (df : 2^k ∣ x) (dg : 2^k ∣ y)
    (pair : (x+12 = f ∧ y+12 = g) ∨ (f+12 = x ∧ g+12 = y)) :
    let h := if f%16 = 4 then 12 else 2^l-12
    (f+h ≡ 0 [MOD 2^k]) ∧ (g+h ≡ 0 [MOD 2^k]) := by
  have x16 : 16 ∣ x := (Nat.pow_dvd_pow 2 hk).trans df
  dsimp only
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [if_neg (by omega : ¬(x+12)%16 = 4)]
    have d := Nat.pow_dvd_pow 2 kt
    have lim : 12 ≤ 2^l := (by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) (hk.trans kt))
    rw [add_assoc,add_assoc y, Nat.add_sub_of_le lim]
    exact ⟨(dvd_add df d).modEq_zero_nat, (dvd_add dg d).modEq_zero_nat⟩
  · rw [if_pos (by omega : f%16 = 4)]
    exact ⟨df.modEq_zero_nat,dg.modEq_zero_nat⟩

private lemma orient_even_power {p q i j : ℕ} (hp : p%8 = 3) (hq : q%4 = 3)
    (hi : Even i) (hj : Odd j) :
    let C := (q-1)*q^j
    C%4 = 2 ∧ ((p^i*(p-1)*C)%16 = 4 ↔ q%8 = 7) := by
  obtain ⟨n,en⟩ := hi
  have pi : p^i % 8 = 1 := by
    have sqr : p^2 % 8 = 1 := by rw [Nat.pow_mod,hp]
    rw [en,← two_mul,pow_mul,Nat.pow_mod,sqr,one_pow]
    decide
  have qj := odd_power_mod_eight (show q%2 = 1 by omega) hj
  have p8 : p^i*(p-1)%8 = 2 := by
    rw [Nat.mul_mod,pi,show (p-1)%8 = 2 by omega]
  obtain ⟨a,ea⟩ : ∃ a : ℕ, p^i*(p-1) = 8*a+2 := ⟨p^i*(p-1)/8, by omega⟩
  dsimp only
  rw [ea]
  rcases (show q%8 = 7 ∨ q%8 = 3 by omega) with h|h
  · have : (q-1)*q^j%8 = 2 := by rw [Nat.mul_mod,qj,h,show (q-1)%8 = 6 by omega]
    obtain ⟨b,eb⟩ : ∃ b : ℕ, (q-1)*q^j = 8*b+2 := ⟨(q-1)*q^j/8,by omega⟩
    rw [eb,show (8*a+2)*(8*b+2) = 16*(4*a*b+a+b)+4 by ring]
    omega
  · have : (q-1)*q^j%8 = 6 := by rw [Nat.mul_mod,qj,h,show (q-1)%8 = 2 by omega]
    obtain ⟨b,eb⟩ : ∃ b : ℕ, (q-1)*q^j = 8*b+6 := ⟨(q-1)*q^j/8,by omega⟩
    rw [eb,show (8*a+2)*(8*b+6) = 16*(4*a*b+3*a+b)+12 by ring]
    omega

private lemma same_root {x y p q i j k l : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hp8 : p%8 = 3) (hq4 : q%4 = 3)
    (hi : Even i) (hj : Odd j)
    (hk : k ≤ x.primeFactors.card) (hk' : 13 ≤ k) (kt : k ≤ l)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    let C := (q-1)*q^j
    let S := (q^(j+2)-1)/(q-1)
    let h := if q%8 = 7 then 12 else 2^l-12
    C%4 = 2 ∧ S%2 = 1 ∧ 4 ∣ h ∧
      ((p-1)*C*S+h*(p^2*S) ≡ h*((p-1)^2*C) [MOD 2^k]) ∧
      (S*p^(i+2)+h*(p-1) ≡ S [MOD 2^k]) := by
  let C := (q-1)*q^j
  let S := sigma 1 (q^(j+1))
  let h := if q%8 = 7 then 12 else 2^l-12
  have cp := ((Nat.coprime_primes hp hq).mpr ne).pow_left (i+1) |>.pow_right (j+1)
  have s : S = (q^(j+2)-1)/(q-1) := by
    have pos := hq.two_le
    apply Nat.eq_div_of_mul_eq_left (by omega)
    have e : S*(q-1)+1 = q^(j+2) := geometric_product hq (j+1)
    omega
  have odd : S%2 = 1 := by
    obtain ⟨a,e⟩ := hj
    have eq : j+1 = 2*(a+1) := by omega
    unfold S
    rw [eq]
    exact Nat.odd_iff.mp ((odd_sigma_prime_pow hq).mpr (fun _ => ⟨a+1,by omega⟩))
  have df := two_power_totient x
  rw [odd_support_eq ox] at df
  have df := (Nat.pow_dvd_pow 2 hk).trans df
  have dg : 2^k ∣ sigma 1 x := by
    apply (Nat.pow_dvd_pow 2 hk).trans
    rw [(squarefree_products hs).2]
    apply product_even_power
    intro r hr
    have := (odd_prime (n := x) (p := r) (by rwa [odd_support_eq ox])).2
    omega
  have f : y.totient = p^i*(p-1)*C := by
    rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq]
    unfold C
    ring
  have g : sigma 1 y*(p-1)+S = S*p^(i+2) := by
    rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp]
    change sigma 1 (p^(i+1))*S*(p-1)+S = _
    nlinarith only [congrArg (fun t => S*t) (geometric_product hp (i+1))]
  obtain ⟨c,sign⟩ := orient_even_power hp8 hq4 hi hj
  have data := shifted_equalities (f := y.totient) (g := sigma 1 y) (by omega) kt df dg
    (pair.imp (fun z => ⟨z.2.1.symm,z.2.2.symm⟩) (fun z => ⟨z.2.1.symm,z.2.2.symm⟩))
  dsimp only at data ⊢
  rw [f, if_congr sign rfl rfl] at data
  rw [← s]
  have a : p^i*(p-1)*C+h ≡ 0 [MOD 2^k] := data.1
  have b : S*p^(i+2)+h*(p-1) ≡ S [MOD 2^k] := by
    rw [← g,show sigma 1 y*(p-1)+S+h*(p-1) = (sigma 1 y+h)*(p-1)+S by ring]
    simpa only [zero_mul,zero_add] using (data.2.mul_right (p-1)).add_right S
  have hh : 4 ∣ h := by
    unfold h
    split
    · decide
    exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega : 2 ≤ l)) (by decide)
  refine ⟨c,odd,hh,?_,b⟩
  calc
    _ ≡ (p-1)*C*(S*p^(i+2)+h*(p-1))+h*(p^2*S) [MOD 2^k] :=
      (b.symm.mul_left ((p-1)*C)).add_right _
    _ = (p^i*(p-1)*C+h)*(p^2*S)+h*((p-1)^2*C) := by rw [pow_add]; ring
    _ ≡ _ [MOD 2^k] := by simpa only [zero_mul,zero_add] using
        (a.mul_right (p^2*S)).add_right (h*((p-1)^2*C))

private lemma extend_cutoff {i k : ℕ} (cap : 27*(i+1)*2^k ≤ 64*3^k)
    (hi : 5*2^501 ≤ i) : 859 ≤ k := by
  by_contra! bad
  have a := Nat.mul_le_mul cap (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (858-k))
  rw [mul_assoc,← pow_add,mul_assoc (64:ℕ),← pow_add,show k+(858-k) = 858 by omega] at a
  have b := Nat.mul_le_mul_right (2^858) (Nat.mul_le_mul_left 27 (hi.trans (Nat.le_succ i)))
  exact (not_le_of_gt (by decide +kernel : 64*3^858 < 27*(5*2^501)*2^858)) (b.trans a)

/-- The low 510 bits of the exponent suffice even when k exceeds 512.
For every smaller power with q^j ≤ 856 this also excludes i < 5·2^501,
without any upper bound on the number of prime factors. -/
theorem cutoff_859 {x y p q i j k : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hp8 : p%8 = 3) (hq4 : q%4 = 3)
    (hq7 : 7 ≤ q) (hi : Even i) (hj : Odd j) (hk : x.primeFactors.card = k) (hk' : 13 ≤ k)
    (small : q^j+2 ≤ k) (cap : 27*(i+1)*2^k ≤ 64*3^k)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    859 ≤ k ∧ (q^j ≤ 856 → 5*2^501 ≤ i) := by
  by_cases lim : 856 < q^j
  · exact ⟨by omega,fun h => (not_le_of_gt lim h).elim⟩
  suffices hi' : 5*2^501 ≤ i from ⟨extend_cutoff cap hi',fun _ => hi'⟩
  have shape : j = 1 ∨ (q = 7 ∧ j = 3) := by
    by_cases big : 5 ≤ j
    · have := (Nat.pow_le_pow_left hq7 5).trans (Nat.pow_le_pow_right hq.pos big)
      omega
    obtain ⟨n,hn⟩ := hj
    rcases (show j = 1 ∨ j = 3 by omega) with e|e
    · exact .inl e
    by_cases le : 11 ≤ q
    · rw [e] at small
      rw [e] at lim
      have := Nat.pow_le_pow_left le 3
      omega
    exact .inr ⟨by omega,e⟩
  obtain ⟨P,m,p8,hm,c,d,large,test⟩ := certificate hq hq7 hq4 shape (le_of_not_gt lim)
  have kt : min k 512 ≤ 512 := min_le_right _ _
  obtain ⟨cc,ss,hh,a,b⟩ := same_root hs ox hp hq ne hp8 hq4 hi hj
    ((min_le_left k 512).trans hk.ge) (by omega) kt hy pair
  have eq := exponent_residue cc ss hh hp8 p8 hi hm a (c.of_dvd (Nat.pow_dvd_pow 2 kt))
    b (d.of_dvd (Nat.pow_dvd_pow 2 kt))
  unfold Nat.ModEq at eq
  rcases le_total k 512 with l|l
  · have low := test k hk' small l
    rw [min_eq_left l] at eq
    rw [← eq] at low
    exact ((not_lt_of_ge ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 27
      (Nat.add_le_add_right (Nat.mod_le i (2^(k-2))) 1))).trans cap)) low).elim
  rw [min_eq_right l,show 512-2 = 510 by decide] at eq
  rw [← eq] at large
  exact large.trans (Nat.mod_le _ _)

private lemma gain_bit {k u v t : ℕ} (e : u ≡ v [MOD 2^k]) (ev : 2 ∣ t) :
    t*u ≡ t*v [MOD 2^(k+1)] := by
  rw [pow_succ']
  exact (e.mul_left' t).of_dvd (Nat.mul_dvd_mul ev (dvd_refl _))

private lemma lose_bit {k u v t : ℕ} (t2 : t%4 = 2)
    (e : t*u ≡ t*v [MOD 2^(k+1)]) : u ≡ v [MOD 2^k] := by
  have cp := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ t/2)).pow_left k
  apply Nat.ModEq.cancel_left_of_coprime cp.gcd_eq_one
  apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
  rw [← pow_succ',← mul_assoc,← mul_assoc,show 2*(t/2) = t by omega]
  exact e

private lemma geo_mod {u v m : ℕ} (e : u ≡ v [MOD m]) (n : ℕ) :
    (∑ i ∈ range n, u^i) ≡ (∑ i ∈ range n, v^i) [MOD m] := by
  induction n with
  | zero => rw [sum_range_zero,sum_range_zero]
  | succ n ih => rw [sum_range_succ,sum_range_succ]; exact ih.add (e.pow n)

private lemma geo_odd {u n : ℕ} (hu : u%2 = 1) (hn : n%2 = 1) :
    (∑ i ∈ range n, u^i)%2 = 1 := by
  have e : u ≡ 1 [MOD 2] := hu
  have c := geo_mod e n
  simpa [Nat.ModEq, hn] using c

private lemma pair_geo (u a : ℕ) :
    (∑ i ∈ range (2*a), u^i) = (u+1)*(∑ i ∈ range a, (u^2)^i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2*(a+1) = 2*a+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,pow_succ u (2*a),pow_mul]
    ring

private lemma lift_even_base {p q P Q a b k : ℕ}
    (p4 : p%4 = 3) (q4 : q%4 = 3) (P4 : P%4 = 3) (Q4 : Q%4 = 3)
    (hp : p ≡ P [MOD 2^(k+1)]) (hq : q ≡ Q [MOD 2^k])
    (f : p^(2*a)*(p-1)*(q^(2*b+1)*(q-1)) ≡
      P^(2*a)*(P-1)*(Q^(2*b+1)*(Q-1)) [MOD 2^(k+1+1)]) :
    q ≡ Q [MOD 2^(k+1)] := by
  have P2 : P^(2*a)*(P-1)%4 = 2 := by
    have t : P^(2*a)%4 = 1 := by
      rw [pow_mul,Nat.pow_mod,show P^2%4 = 1 by rw [Nat.pow_mod,P4],one_pow]
      decide
    rw [Nat.mul_mod,t,show (P-1)%4 = 2 by omega]
  have moved := gain_bit ((hp.pow (2*a)).mul (hp.sub_right (by omega : 1 ≤ p) (by omega : 1 ≤ P)))
    (dvd_mul_of_dvd_right (by omega : 2 ∣ q-1) (q^(2*b+1)))
  rw [mul_comm (q^(2*b+1)*(q-1)),mul_comm (q^(2*b+1)*(q-1))] at moved
  have same := lose_bit P2 (moved.symm.trans f)
  have g := gain_bit (hq.pow (2*b+1)) (by omega : 2 ∣ Q-1)
  rw [mul_comm (Q-1),mul_comm (Q-1)] at g
  have cp := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ q)).pow_left (k+1)
    |>.pow_right (2*b+1)
  have e := Nat.ModEq.cancel_left_of_coprime cp.gcd_eq_one (same.trans g.symm)
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q),Nat.sub_add_cancel (by omega : 1 ≤ Q)]
    using e.add_right 1

private lemma lift_odd_base {p q P Q a b k : ℕ}
    (p4 : p%4 = 3) (P4 : P%4 = 3) (Q4 : Q%4 = 3) (ha : a%2 = 0)
    (hp : p ≡ P [MOD 2^k]) (hq : q ≡ Q [MOD 2^k])
    (g : (∑ i ∈ range (2*a+2), p^i)*(∑ i ∈ range (2*b+3), q^i) ≡
      (∑ i ∈ range (2*a+2), P^i)*(∑ i ∈ range (2*b+3), Q^i) [MOD 2^(k+1)]) :
    p ≡ P [MOD 2^(k+1)] := by
  rw [show 2*a+2 = 2*(a+1) by omega,pair_geo,pair_geo] at g
  have odd := geo_odd (by omega : Q%2 = 1) (by omega : (2*b+3)%2 = 1)
  have cp := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by omega : ¬ 2 ∣ ∑ i ∈ range (2*b+3), Q^i)).pow_left (k+1)
  have moved := gain_bit (geo_mod hq (2*b+3)) (dvd_mul_of_dvd_left
    (by omega : 2 ∣ p+1) (∑ i ∈ range (a+1), (p^2)^i))
  have same := Nat.ModEq.cancel_right_of_coprime cp.gcd_eq_one (moved.symm.trans g)
  have sqr : p^2 ≡ P^2 [MOD 2^k] := hp.pow 2
  have t := gain_bit (geo_mod sqr (a+1)) (by omega : 2 ∣ p+1)
  have po : P^2%2 = 1 := by rw [Nat.pow_mod,show P%2 = 1 by omega]
  have bit := geo_odd po (by omega : (a+1)%2 = 1)
  have c := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by omega : ¬2 ∣ ∑ i ∈ range (a+1), (P^2)^i)).pow_left (k+1)
  exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_right_of_coprime c.gcd_eq_one
    (t.symm.trans same))

/-- In the reverse direction, the two exponents and the common jumps
determine the two prime residues. The comparison bases need not be prime. -/
theorem unique_bases {p q P Q a b k : ℕ}
    (p4 : p%4 = 3) (q4 : q%4 = 3) (P4 : P%4 = 3) (Q4 : Q%4 = 3) (ha : a%2 = 0)
    (f : p^(2*a)*(p-1)*(q^(2*b+1)*(q-1)) ≡
      P^(2*a)*(P-1)*(Q^(2*b+1)*(Q-1)) [MOD 2^(k+1)])
    (g : (∑ i ∈ range (2*a+2), p^i)*(∑ i ∈ range (2*b+3), q^i) ≡
      (∑ i ∈ range (2*a+2), P^i)*(∑ i ∈ range (2*b+3), Q^i) [MOD 2^(k+1)]) :
    p ≡ P [MOD 2^(k+1)] ∧ q ≡ Q [MOD 2^k] := by
  induction k with
  | zero =>
    exact ⟨by change p%2 = P%2; omega,Nat.modEq_one⟩
  | succ k ih =>
    have d := Nat.pow_dvd_pow 2 (Nat.le_succ (k+1))
    obtain ⟨hp,hq⟩ := ih (f.of_dvd d) (g.of_dvd d)
    have hq' := lift_even_base p4 q4 P4 Q4 hp hq f
    exact ⟨lift_odd_base p4 P4 Q4 ha hp hq' g,hq'⟩

private lemma geo_eval {p : ℕ} (hp : 1 < p) (e : ℕ) :
    (∑ i ∈ range e, p^i) = (p^e-1)/(p-1) := by
  have h : (∑ i ∈ range e, p^i)*(p-1)+1 = p^e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ,pow_succ p e]
      nlinarith only [ih,congrArg (fun t => p^e*t) (Nat.sub_add_cancel hp.le)]
  exact Nat.eq_div_of_mul_eq_left (by omega) (by omega)

/- Reverse the search: for exponents 4c+1 and 2b+2 the columns are
indexed by 2b (negative shift) and 2b+1 (positive shift). Neither
coordinate of a witness is assumed prime. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma base_certificate {a b h : ℕ} (ha : a%2 = 0) (ea : 2*a+1 ≤ 512)
    (eb : b ≤ 2) (hh : h = 12 ∨ h = 2^32-12) :
    ∃ P Q : ℕ, P%4 = 3 ∧ Q%4 = 3 ∧ 46170 < Q ∧ Q < 2^31 ∧
      (P^(2*a)*(P-1)*(Q^(2*b+1)*(Q-1))+h ≡ 0 [MOD 2^32]) ∧
      ((∑ i ∈ range (2*a+2), P^i)*(∑ i ∈ range (2*b+3), Q^i)+h ≡ 0 [MOD 2^32]) := by
  let data : List (List (ℕ × ℕ)) := [
    [(859245019,883992635),(2023730067,1629935879),(278301355,640916731),(2210649907,1725137927),(3959335547,370802747),(617016019,648229127)],
    [(1069315379,831384403),(1863511643,1794023231),(717423491,995718515),(832258395,1463657791),(870709203,348018195),(2234639451,1044630335)],
    [(3206353323,1662758987),(348837507,1453293655),(2723762171,907855819),(758764771,761245911),(2424872779,639653323),(1738307395,1119699799)],
    [(2961123843,756779235),(2114403915,581896975),(3717612755,1591507651),(2244760843,1949147023),(671391651,229081891),(84637643,1994654735)],
    [(2333864699,626214107),(3863346675,276610087),(3218667723,879444763),(3157201683,182075431),(227447195,345604059),(1644517427,1597322791)],
    [(373784403,1725621747),(3915442107,1629020767),(528627875,285910931),(1199176251,592436063),(2607946739,278339507),(33637563,1238443103)],
    [(1757873099,1586447339),(3745362915,105558647),(1804831515,1784263915),(3903425475,196331511),(3167827819,1053043819),(7352227,2046447479)],
    [(790547235,893862019),(2229075115,843180847),(2504664307,765313507),(4116474603,295980719),(2971247299,369408451),(795733291,230134319)],
    [(3273341467,338127739),(4074990163,63859015),(549727467,1232708411),(2652575987,316030535),(833742523,1620633979),(2698411923,372618567)],
    [(2364949363,185726611),(1437740827,586812287),(953462723,1380560819),(2572779803,1564577663),(2121091603,1044512595),(3270882075,1226232703)],
    [(1871490027,1422317963),(1998189379,2047297175),(2041881659,687928331),(3601331363,1526364439),(3319272843,1074898187),(832383491,336850327)],
    [(2955705923,369231395),(3839185163,273729871),(990732051,255719171),(3020633803,1670796239),(2616428515,591281763),(458160267,417271375)],
    [(2538606395,2014546971),(2304114867,2032439399),(2992297739,1118530907),(3040950483,1419882087),(2276645339,35990811),(812183795,1700945511)],
    [(23523731,1904184627),(4294562939,1776732831),(3622443235,1368604115),(2990679547,417788319),(2655564339,1014359283),(1556529019,1849329823)],
    [(1771059723,1857675563),(2638390435,1352592567),(2003979099,1566586155),(3965935491,291697719),(3733350827,2078715819),(1945564771,422628791)],
    [(1668248419,1388005827),(1339968363,909858159),(683975475,2144651811),(1448347819,1203166959),(1531215619,1836974339),(3868273131,666052719)],
    [(3242173019,416028347),(3384398099,10871175),(3829507883,30101883),(3712533171,1664925831),(565549819,809056955),(4194909267,1990648199)],
    [(4089821619,375527891),(3832866779,1243991999),(2537038851,47579635),(956709083,13513151),(754156627,429637779),(1039530459,1004794815)],
    [(456515115,1852164811),(1050728451,1309758679),(4215025787,991635531),(3244301411,77228375),(2197251019,1619475531),(3900122307,356360151)],
    [(2794773123,1909226339),(2037906379,2125152143),(548577619,788785987),(3353620619,1720393743),(1779742755,1893200291),(3999863115,367431823)],
    [(1665737595,1954773851),(1278798707,671550631),(2276412747,68288411),(1574373011,1136501927),(1160272411,1693319771),(1316090291,1317858983)],
    [(2025638867,2073693299),(4294605115,39832287),(3773464867,1952623635),(819071419,405766111),(3385520243,1560183347),(664728123,632079583)],
    [(2165557323,1040057963),(1249090915,1686384375),(1890321307,1453030763),(4144528195,171706487),(2338862059,642595563),(3104654627,1272779767)],
    [(3097486243,162073347),(730100267,1837381551),(392694131,627509859),(3165322859,333072175),(506618691,1056571459),(3568123563,1081472687)],
    [(1729479323,1452943867),(1021009875,1727709639),(1465678187,571877307),(933188723,1866500807),(1446201147,1386902523),(471572755,262944199)],
    [(610555891,1146737939),(2605422747,1108306943),(3528646723,1188817971),(1958471835,803015679),(2139760275,1325078995),(3242670235,2140187647)],
    [(4175571051,740033547),(94373059,1244867351),(620065979,1921049739),(1161612323,289472919),(3324512779,2052627339),(2792286083,1901582871)],
    [(307871427,151939235),(4195860107,986967503),(1454607251,1963186051),(3504980555,236815439),(1738649699,735845603),(1680228875,362285775)],
    [(2802364347,391025307),(408370739,1688318183),(779344779,280787419),(175307859,2044175079),(3056112219,1918074779),(2525813363,1327130343)],
    [(1177718291,131457971),(1499682299,2129748767),(72937827,1009152595),(3595838843,1714619935),(456808115,942700403),(1336827131,1415403807)],
    [(1634414219,1290744747),(2734759459,878704951),(240530395,437325227),(2481151747,208700599),(1887966763,1581207083),(3404176355,9216567)],
    [(1002544099,842269763),(1581773035,952242671),(2442254259,213516963),(3225668651,1961887599),(3574386563,225458051),(1541319531,397245679)],
    [(3132037851,2087527739),(3521156755,771394055),(2256675755,992454139),(4233186867,914038023),(3975441275,1652299067),(1453993427,299577863)],
    [(1307287091,1391765587),(3502686555,1903452223),(3505022083,1968762483),(1194659931,168271423),(874688723,1336904467),(2526932827,992115775)],
    [(159058603,2020410699),(3904371075,1329744215),(3867537659,547858635),(2306376675,97501655),(3872098379,1958560459),(2586374723,1172315223)],
    [(4135365379,1090211299),(4294777163,746607631),(2166201811,1186151363),(466512907,1316946063),(892596387,1179795491),(695405259,1798372623)],
    [(1043346427,855658971),(704215283,1968307495),(3563454923,229137435),(158833171,804858151),(1972175515,1335174363),(4228262707,189810471)],
    [(831633491,1358861043),(2010442427,1344869215),(2909464995,2007765139),(1972566331,949683295),(1018717427,271271091),(3988357051,1134675295)],
    [(1171254475,1568729323),(2860230371,184011639),(807820315,505832939),(4137585347,856811767),(3809972331,1935960427),(639269539,925694071)],
    [(2504399907,874493315),(4139861931,842687535),(2726268403,1238577891),(3877695979,1945739183),(761086915,1400383171),(2590109739,128400175)],
    [(1824336667,1509984379),(4265735507,1924315719),(1547707883,1236094011),(628174835,1323693895),(2237827003,488480379),(1462854291,883512903)],
    [(2891254899,323883923),(2887180827,1647455359),(841232579,275417267),(1137455131,243755135),(4102988563,740856915),(2421071387,297723007)],
    [(2248803563,574377611),(3773380163,1433677719),(3207800123,6616331),(2259534755,1661479447),(2741198475,1900851723),(2963916035,817096343)],
    [(1482628931,828812067),(3381693451,1141240399),(2917029907,1445435395),(2221190603,1023481039),(482670819,350346083),(2354834315,596567887)],
    [(3858837563,369375515),(1514675123,2102751591),(342048779,2058561115),(2502385619,76265319),(651111131,131232283),(621437939,1431572327)],
    [(780389011,1879022131),(2626664315,11819935),(1723197923,803276499),(2197357819,1135671967),(2470878003,1496214003),(807721595,1072662943)],
    [(3231417099,151430699),(634632099,1500587447),(1550974043,1235289643),(491028099,470922551),(1315447467,1254362283),(2459591011,789288631)],
    [(2801722467,2093981379),(4121491051,2077404783),(1582214195,341318435),(1466232747,1108905967),(2769108995,155799043),(2761133291,1934668143)],
    [(1989243739,636474299),(290978835,1980813959),(792985643,607427195),(3924916659,1390057863),(4270267387,2027851707),(1661845331,342631047)],
    [(1450844851,1872860883),(3742137051,524701887),(3951412483,1397635827),(1484507099,171305663),(75464019,703968659),(3545089243,548103359)],
    [(230201131,315449291),(1569995523,1516133847),(467833211,334383435),(1222052707,1133230679),(4019260619,1375627595),(2136334275,504412375)],
    [(4257389443,2059665507),(3294271179,677005455),(583219795,1469507),(2275346315,236273935),(799951139,886206115),(369976395,1395607951)],
    [(3143443579,1889912923),(2840307315,449416615),(3832092235,1083857051),(94686611,156814759),(336104219,1108010843),(1151730867,724254631)],
    [(3398583507,1105492339),(2020883515,1935719391),(2553246243,366138643),(3062941883,140404959),(2361817459,798582579),(83160379,1994139103)],
    [(1229418827,372501355),(1431949411,1162971127),(4264465563,1906732651),(843037251,641821047),(1642810603,80066539),(767283235,1423310071)],
    [(1780315299,893861891),(936869163,1292923055),(1341960819,93207395),(1230128491,378427439),(3362145347,1790651715),(2129658283,1949786031)],
    [(2015196059,62293755),(1583033043,1524781767),(274412139,690688187),(2409933683,252871623),(4111181883,2062444795),(3514549267,1348015815)],
    [(1276403955,826978835),(538446747,1389251839),(653566275,6391091),(1339971483,1166845183),(797360019,432434899),(1630528411,1028488447)],
    [(2479898987,1136900363),(511281091,251024407),(1964619195,1121527179),(1900993315,970715799),(2182484747,2133452939),(1844560515,1452544791)],
    [(1791532995,1546046883),(3607345547,621991631),(1803142291,1775581315),(361757003,1397556559),(2762563939,839612899),(3839096075,607101903)],
    [(2026213563,2064678811),(132946227,1152111079),(1133839499,2130408155),(1123181395,294251495),(2347934555,924714139),(885362035,1958434791)],
    [(3676743443,232304819),(2248341755,1629205535),(2234319459,816773971),(1845806203,1647103775),(771325875,233553011),(2211330043,354228767)],
    [(2322413451,253507755),(4005458211,1987998263),(1660003547,398204587),(777698819,1867679159),(4281503531,1664150315),(3023259363,1889119031)],
    [(221465827,942283075),(541416427,1092168431),(661070003,375067555),(961245995,1287420015),(2953957507,2101691523),(3625176683,1216923119)],
    [(3589450715,1236279867),(2791571859,601144071),(3631430827,752758523),(2101167411,1890006535),(20556923,1297918523),(3315069139,1753592583)],
    [(3283961651,113567059),(1682576475,604479807),(1622558083,1864492915),(321806171,1923422015),(4145408467,1835679763),(1646885467,1932176703)],
    [(230327211,1965218379),(1304009859,1167168087),(754848251,941296075),(4174361315,1851413207),(584315211,1837543371),(547482947,1295742295)],
    [(535997443,155357923),(1800696907,1483021583),(2811197139,1599700163),(594150155,2035933583),(1976549795,1830059299),(3323731403,609056271)],
    [(1952183547,1531961051),(1643344883,1759100455),(2820967115,441709851),(1995612435,1068012071),(4293325723,1741375963),(3493166643,30005287)],
    [(1804235091,1797767155),(593259963,385008735),(2321816227,1271069075),(3466557499,1430629727),(3766562291,1120201139),(401947323,612886111)],
    [(1875269067,389221867),(1460804067,624780407),(2029038875,1741133547),(3133147587,299272695),(3891226987,1865229931),(202720675,331620727)],
    [(1379003683,1203481219),(34280107,1689410863),(2806740723,1564746723),(3654482155,1109684399),(3206112451,1442780099),(2193322795,17982511)],
    [(2537724955,119022971),(3261792339,1903528775),(4137262827,662402363),(2353907443,856830023),(3036326075,353948539),(677299603,1541896007)],
    [(3102627187,1235988627),(3646100763,1431293311),(3312464323,1512890803),(2890293019,1530446207),(8289299,231778643),(789514523,1105753471)],
    [(3774930411,592331659),(3654613315,535140503),(760555067,620043),(829690531,2101893911),(3100387211,1680621323),(569040899,761552791)],
    [(404897859,1080741923),(943015691,556178255),(410112275,1899542787),(4253000907,101537231),(1050339811,1091893347),(275930763,1390821455)],
    [(1575080251,1263494683),(3892885171,1242616423),(762652939,167862107),(4285007571,1402880103),(3789487067,313669403),(2359449331,1207713895)],
    [(3941016467,1732060979),(1816205947,1947430047),(2615818979,612126675),(2806735867,477266847),(2162099251,652504819),(1783526779,705825439)],
    [(4096543755,21752619),(482691747,1748229815),(1291922779,1980651307),(1392123267,591328823),(737369003,1598155179),(248925283,1193467831)],
    [(745198947,64975811),(1247879531,71403375),(3544659251,208596003),(3314243243,1952956655),(2699460867,530586371),(2948820971,1866578543)],
    [(64930907,1242173627),(2370348819,3294087),(4261140779,588276603),(2605232307,1311568519),(1507335419,133326011),(3802972755,106161031)],
    [(3120630707,79336403),(2676198875,572805567),(3492275715,1832907763),(127981275,1319183295),(3270637139,1896426131),(458559451,457987519)],
    [(290246699,1024029899),(262938115,2097669847),(1166307963,1717168715),(146176611,348621655),(404764107,43128395),(3434158787,684478935)],
    [(2258164867,546506083),(3417223627,1288491407),(4016984915,1386769731),(1497587339,374923791),(1508137507,1775528867),(1032009547,1861714575)],
    [(3166217595,2128254299),(2578768243,502173351),(2181324619,1715548571),(2683638931,951350951),(1114913819,1783778395),(1419286451,1624772775)],
    [(2588294611,1805936243),(3557916475,667626719),(53797667,1483243027),(311625659,1998377439),(2893316723,321506355),(190736443,64030431)],
    [(2946013771,630870123),(2980610915,1114071287),(1217963419,1026940779),(2800974147,1910327927),(1462756843,1029092587),(2471156515,2028168695)],
    [(2660205987,538506499),(1788872747,969681327),(1574427507,799075427),(4046916715,1598548271),(2269291843,1618991683),(3894953131,1394886831)],
    [(37266587,629236731),(229995987,1717068743),(4092029803,1770682811),(1602257523,607190215),(1861978427,1117314555),(1463707411,1048606663)],
    [(4130269683,969740051),(1137442459,1562553855),(675471939,322477619),(1985496731,1339538943),(1971443859,1883456467),(4279242395,557567487)],
    [(778558059,427290123),(1954515651,661519639),(1217492667,337766027),(2305911331,1389978519),(2417073163,110081419),(1983454595,93375511)],
    [(3573022915,1062122147),(3572053131,91045839),(1538424211,2004752771),(659009611,474875471),(1072009827,700077795),(1142630411,85900495)],
    [(769782203,1235020955),(257979443,1794142951),(2507124107,909175771),(4095494739,1402254567),(786445403,185272731),(2709831795,1203947751)],
    [(982597651,1678310835),(2144214011,797410591),(1561957219,322241619),(3634422651,927864863),(1333995699,378831219),(3712586491,117070623)],
    [(623165579,2008137131),(1693205539,1899850551),(801936859,1547939755),(1022795011,48432823),(1605797931,1286801451),(3081204195,714290231)],
    [(3635510755,1502326339),(2185250539,989316079),(1448798643,708813987),(3719862827,447113583),(2824294787,9818499),(3339088235,1231523567)],
    [(895597787,2002362171),(3762941075,303393799),(1573508523,1924610043),(1999092787,1874317063),(3878579579,1587265339),(481309651,872592391)],
    [(2341564467,1742643795),(4189906779,1309172287),(3213272707,68444275),(4029099611,58069055),(1025483475,1573811475),(2163508571,599547455)],
    [(37452971,773664587),(3757031299,1122851671),(3944854267,1842801355),(2648662499,1667195863),(956422731,1381801163),(3626461251,1815039575)],
    [(3779144963,2127648739),(774721355,2143118863),(3628847059,1915698627),(624892427,1562264207),(607654563,802044451),(2988880075,1033465615)],
    [(1644115451,86109147),(2220093171,645136167),(108303307,2110656027),(557852691,273185575),(3472647323,823914203),(3585298739,1476520231)],
    [(4203850323,607546611),(1612148923,349566303),(3620588451,2091868819),(2436855611,263181919),(1932293875,1816399539),(1037333947,1575192415)],
    [(3507109579,1552265963),(2636188899,2054913399),(3746725403,345851883),(1403914435,1348578039),(1404617323,805200747),(1803587747,1595918967)],
    [(2520923683,754655107),(3369754027,1728697903),(386785267,1968215267),(2316468203,948224431),(4239263171,259621059),(1939502635,2035879215)],
    [(3674967323,1850622587),(3783166803,125230151),(254842859,306454075),(3142639091,1908074823),(651839931,1214941307),(4152273043,223352903)],
    [(354557555,1359662483),(2508638235,1337126527),(806924995,317766323),(359140891,1572182655),(2593969427,1528446547),(542569499,1593017983)],
    [(4275123947,81574027),(3590143043,2059108759),(1635428155,827225867),(295362979,1578830871),(41054347,848317451),(3128982275,1971673239)],
    [(2077614403,602830115),(2799927819,1762837583),(3123169811,298932739),(805051339,790304463),(3553975011,1035441507),(2259833227,1782913359)],
    [(3679580731,919933723),(548917683,313963367),(1357943307,200677467),(3366137299,809060711),(1128418523,782531611),(3595618803,180023655)],
    [(2767256723,236467251),(187563387,1801715103),(2967931875,1724192979),(2245608187,562793631),(1265757491,829944819),(4033056891,637668255)],
    [(4137850123,1080668203),(1379360163,2051479479),(3397377627,134752299),(69483651,1196078903),(3347584171,1329612459),(969586531,1222027447)],
    [(3155379811,1288358083),(3089550443,350740591),(1930313267,494484771),(627522987,1661235695),(1026572803,1247963139),(3678458603,48644975)],
    [(1770493275,1341836731),(397136403,1584018567),(3083416107,1706994811),(3522062259,1603521415),(3255344635,1431615931),(335955283,1170089095)],
    [(2025485491,9244883),(1174020315,773837503),(1518241539,1007365363),(4044711387,275766463),(413855571,1857429395),(4281064155,2032584383)],
    [(1817348395,1912211915),(554205443,1869475799),(3179402107,1404963659),(3550374243,1689115735),(2164580043,1679967051),(3718829507,2026924759)],
    [(628596099,739871331),(2375306443,358800015),(4262718547,1075441219),(1433482635,2008417039),(3541494563,230549667),(3421145675,1419721615)],
    [(1807459963,1979834971),(2207554675,1557532583),(3152095307,140937883),(963107731,1479581607),(1120627995,564408667),(3848907443,1962107303)],
    [(238597843,2008666995),(1458717243,251600351),(4082816035,998483731),(1400424123,1254800095),(2234846067,1536143667),(3355140923,1307273183)],
    [(778519371,1829844331),(3347035747,824556023),(961164955,917098603),(2747512899,91204471),(60161771,2111844843),(1390044707,929386231)],
    [(911611555,1459497475),(4127068971,555180719),(609846387,16719203),(2163823467,979827247),(556238403,1646790467),(2876639147,748466607)],
    [(3989263771,2128265467),(3708436691,12383431),(828449899,43279035),(4292008307,284947911),(4200786491,428462843),(2156104211,1266833607)],
    [(4111725299,281078803),(243757467,1147965183),(1134404419,1925265203),(2060039579,958289663),(970682771,1515296979),(1812445595,1086037759)],
    [(1460204395,169386763),(2882670019,1694115351),(213694395,532359051),(2017753379,10048663),(2088412427,1516896907),(610596995,430834967)],
    [(222814659,1667635107),(4192743307,1833117903),(1455273619,526285443),(2796611403,1770030927),(3149284195,2026419171),(4045134603,1271223759)],
    [(1925042875,299096475),(2362625843,2060424167),(123983499,1102898395),(3801133395,1582824935),(2035369307,1778028187),(3152704371,93370855)],
    [(3268565267,1363593907),(3001335547,563402271),(1971233891,723029331),(1288209019,871817503),(3560395187,1846199923),(289435131,861215775)],
    [(3018967435,529515179),(2242549539,1375527991),(1179059931,1023918251),(1716976643,1468139447),(4067688747,1621468459),(3596885219,1171864887)],
    [(379334371,1262011203),(4267225579,1002298607),(2043490995,1304933795),(1110130987,1930287727),(3695006339,21094019),(198612075,1370085359)]]
  have rows : ∀ c : Fin 128, ∀ d : Fin 3, ∀ s : Fin 2,
      let a := 2*c.val
      let b := d.val
      let h := if s.val = 1 then 12 else 2^32-12
      let pair := (data.getD c.val []).getD (2*b+s.val) (0,0)
      let P := pair.1
      let Q := pair.2
      P%4 = 3 ∧ Q%4 = 3 ∧ 46170 < Q ∧ Q < 2^31 ∧
        (P^(2*a)*(P-1)*(Q^(2*b+1)*(Q-1))+h ≡ 0 [MOD 2^32]) ∧
        ((P^(2*a+2)-1)/(P-1)*((Q^(2*b+3)-1)/(Q-1))+h ≡ 0 [MOD 2^32]) := by
    decide +kernel
  obtain ⟨s,es⟩ : ∃ s : Fin 2, (if s.val = 1 then 12 else 2^32-12) = h := by
    rcases hh with rfl | rfl
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  let c : Fin 128 := ⟨a/2,by omega⟩
  let d : Fin 3 := ⟨b,by omega⟩
  let row := (data.getD c.val []).getD (2*b+s.val) (0,0)
  have hc : 2*c.val = a := by change 2*(a/2) = a; omega
  have val := rows c d s
  rw [hc,es] at val
  obtain ⟨p4,q4,lo,up,f,g⟩ := val
  refine ⟨row.1,row.2,p4,q4,lo,up,f,?_⟩
  have h1 : row.1%4 = 3 := p4
  have h2 : 46170 < row.2 := lo
  rw [geo_eval (by omega : 1 < row.1),geo_eval (by omega : 1 < row.2)]
  exact g

private lemma dyadic_values {x y p q a b t : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (ht : 4 ≤ t) (hk : t ≤ x.primeFactors.card)
    (hy : y = p^(2*a+1)*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    ∃ h : ℕ, (h = 12 ∨ h = 2^t-12) ∧
      (p^(2*a)*(p-1)*(q^(2*b+1)*(q-1))+h ≡ 0 [MOD 2^t]) ∧
      ((∑ i ∈ range (2*a+2), p^i)*(∑ i ∈ range (2*b+3), q^i)+h ≡ 0 [MOD 2^t]) := by
  have df := two_power_totient x
  rw [odd_support_eq ox] at df
  have dg : 2^x.primeFactors.card ∣ sigma 1 x := by
    rw [(squarefree_products hs).2]
    apply product_even_power
    intro r hr
    have := (odd_prime (n := x) (p := r) (by rwa [odd_support_eq ox])).2
    omega
  have d := Nat.pow_dvd_pow 2 hk
  have val := shifted_equalities (f := y.totient) (g := sigma 1 y) ht (le_refl _)
    (d.trans df) (d.trans dg)
    (pair.imp (fun z => ⟨z.2.1.symm,z.2.2.symm⟩) (fun z => ⟨z.2.1.symm,z.2.2.symm⟩))
  have cp := ((Nat.coprime_primes hp hq).mpr ne).pow_left (2*a+1) |>.pow_right (2*b+2)
  refine ⟨if y.totient%16 = 4 then 12 else 2^t-12, by split <;> simp, ?_⟩
  rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,
    Nat.totient_prime_pow_succ hq,isMultiplicative_sigma.map_mul_of_coprime cp,
    sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hq] at val
  rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq]
  exact val

private lemma short_count {k n : ℕ} (cap : k < (8*Nat.log 2 (n+1)+18)*(n+1)) (hn : n ≤ 512) :
    k < 46170 := by
  have h : Nat.log 2 (n+1) ≤ 9 :=
    (Nat.log_mono_right (by omega : n+1 ≤ 513)).trans (by decide)
  exact cap.trans_le (Nat.mul_le_mul (by omega : 8*Nat.log 2 (n+1)+18 ≤ 90) (by omega : n+1 ≤ 513))

private lemma no_short_odd {x y p q a b : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hp8 : p%8 = 3) (hq4 : q%4 = 3)
    (hq7 : 7 ≤ q) (ha : a%2 = 0)
    (hk : 513 ≤ x.primeFactors.card) (small : q^(2*b+1)+2 ≤ x.primeFactors.card)
    (cap : x.primeFactors.card < (8*Nat.log 2 (2*a+2)+18)*(2*a+2))
    (hy : y = p^(2*a+1)*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    513 ≤ 2*a+1 := by
  by_contra! bad
  have ea : 2*a+1 ≤ 512 := by omega
  have kt := short_count cap ea
  have eb : b ≤ 2 := by
    by_contra! high
    have := (Nat.pow_le_pow_left hq7 7).trans
      (Nat.pow_le_pow_right hq.pos (by omega : 7 ≤ 2*b+1))
    omega
  obtain ⟨h,hh,f,g⟩ := dyadic_values hs ox hp hq ne (by decide : 4 ≤ 32) (by omega) hy pair
  obtain ⟨P,Q,p4,q4,lo,up,f',g'⟩ := base_certificate ha ea eb hh
  have eq := (unique_bases (k := 31) (by omega : p%4 = 3) hq4 p4 q4 ha
    (Nat.ModEq.add_right_cancel' h (f.trans f'.symm))
    (Nat.ModEq.add_right_cancel' h (g.trans g'.symm))).2
  have lt := Nat.le_self_pow (by omega : 2*b+1 ≠ 0) q
  unfold Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt (by omega : q < 2^31),Nat.mod_eq_of_lt up] at eq
  omega

private lemma incompatible_32 {F h z : ℕ} (d : 4 ∣ z) (more : F%16 = 4 → 8 ∣ z)
    (hh : h = 12 ∨ h = 20) (f : F+h ≡ 0 [MOD 32]) (g : 177156*(1+z)+h ≡ 0 [MOD 32]) :
    False := by
  have small := (((show 4 ≡ 177156 [MOD 32] by decide).mul_right (1+z)).add_right h).trans g
  unfold Nat.ModEq at f small
  omega

/- If y = 11^5 q^(2b+2), its divisor sum forces the positive shift
modulo 16. Then q ≡ 7 modulo 8, making the same shift impossible modulo 32. -/
private lemma eleven_fifth {x y q b : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hq : q.Prime) (ne : 11 ≠ q) (hq4 : q%4 = 3) (hk : 5 ≤ x.primeFactors.card)
    (hy : y = 11^5*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) : False := by
  obtain ⟨h,hh,f,g⟩ := dyadic_values (a := 2) hs ox (by decide : Nat.Prime 11)
    hq ne (by decide : 4 ≤ 5) hk hy pair
  have eq : (∑ i ∈ range (2*b+3), q^i) =
      1+q*((q+1)*(∑ i ∈ range (b+1), (q^2)^i)) := by
    rw [sum_range_succ',pow_zero,add_comm,← pair_geo,show 2*(b+1) = 2*b+2 by omega]
    simp only [pow_succ',Finset.mul_sum]
  rw [eq,show (∑ i ∈ range (2*2+2), (11:ℕ)^i) = 177156 by decide] at g
  have ti := (orient_even_power (i := 4) (by decide : 11%8 = 3) hq4 (by decide)
    (show Odd (2*b+1) from ⟨b,rfl⟩)).2
  rw [mul_comm (q-1)] at ti
  let t := q*(∑ i ∈ range (b+1), (q^2)^i)
  rw [show q*((q+1)*(∑ i ∈ range (b+1), (q^2)^i)) = (q+1)*t by unfold t; ring] at g
  have d : 4 ∣ (q+1)*t := dvd_mul_of_dvd_left (by omega) _
  refine incompatible_32 d ?_ hh f g
  intro e
  have := ti.mp e
  exact dvd_mul_of_dvd_left (by omega) _

private lemma even_floor {x y p q a b : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hq : q.Prime) (ne : p ≠ q) (hp8 : p%8 = 3) (hq4 : q%4 = 3)
    (hp11 : 11 ≤ p) (ha : 2 ≤ a)
    (small : p^(2*a)+2 ≤ x.primeFactors.card)
    (cap : x.primeFactors.card < (8*Nat.log 2 (2*b+3)+18)*(2*b+3))
    (hy : y = p^(2*a+1)*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    130323 ≤ x.primeFactors.card ∧ 1025 ≤ 2*b+2 := by
  have l : 130323 ≤ x.primeFactors.card := by
    by_contra! low
    by_cases large : 19 ≤ p
    · have := (Nat.pow_le_pow_left large 4).trans
        (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 2*a))
      omega
    by_cases deep : 5 ≤ 2*a
    · have := (Nat.pow_le_pow_left hp11 5).trans (Nat.pow_le_pow_right (by omega) deep)
      omega
    have eq : p = 11 := by omega
    have ea : a = 2 := by omega
    subst p a
    have : 5 ≤ x.primeFactors.card := by omega
    exact eleven_fifth hs ox hq ne hq4 this hy pair
  refine ⟨l,?_⟩
  by_contra! low
  have h : Nat.log 2 (2*b+3) ≤ 10 :=
    (Nat.log_mono_right (by omega : 2*b+3 ≤ 1025)).trans (by decide)
  nlinarith

private lemma sigma_strict {q j : ℕ} (hq : q.Prime) (hj : 1 ≤ j) :
    q^j < sigma 1 (q^j) := by
  have h := geometric_product hq j
  rw [pow_succ] at h
  have lt := one_lt_pow₀ hq.one_lt (by omega : j ≠ 0)
  by_contra! bad
  nlinarith only [h,lt,Nat.mul_le_mul_right (q-1) bad,
    congrArg (fun n => q^j*n) (Nat.sub_add_cancel hq.one_le)]

/-- The bounds hold in either orientation. In each disjunct, the prime
with the large lower bound has exponent n, and k is bounded in terms of n. -/
theorem two_sided {x y p q a b : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 3 ≤ x.primeFactors.card) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp11 : 11 ≤ p) (hq7 : 7 ≤ q) (hp8 : p%8 = 3) (hq4 : q%4 = 3)
    (ha : 2 ≤ a) (hy : y = p^(2*a+1)*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    let k := x.primeFactors.card
    let u := p^(2*a)
    let v := q^(2*b+1)
    (859 ≤ k ∧ 2^410 < p ∧ 2*k^2 ≤ p ∧ v+2 ≤ k ∧
      (v+sigma 1 v)^2 < 4*k*v ∧ 2^k < p^2*v^4 ∧
      2^k ≤ (3*(q^(2*b+2))^2)^(2*a+2) ∧ 513 ≤ 2*a+1 ∧
      k < (8*Nat.log 2 (2*a+2)+18)*(2*a+2) ∧
      27*(2*a+1)*2^k ≤ 64*3^k ∧ x^(2^k) ≤ k^(64*3^k) ∧
      (v ≤ 856 → 5*2^501 ≤ 2*a) ∧
      (b = 0 → q = 7 → p%256 = 147 ∧ 64 ∣ a ∧ y+12 = x)) ∨
    (130323 ≤ k ∧ 2^65127 < q ∧ 2*k^2 ≤ q ∧ u+2 ≤ k ∧
      (u+sigma 1 u)^2 < 4*k*u ∧ 2^k < q^2*u^4 ∧
      2^k ≤ (3*(p^(2*a+1))^2)^(2*b+3) ∧ 1025 ≤ 2*b+2 ∧
      k < (8*Nat.log 2 (2*b+3)+18)*(2*b+3) ∧
      27*(2*b+2)*2^k ≤ 64*3^k ∧ x^(2^k) ≤ k^(64*3^k)) := by
  rcases alternatives hs ox hc hp hq hne hp11 hq7 hp8 hq4 ha hy pair with
    ⟨hk, _, _, cut, l, moment, sep, _, _, _, seven⟩ | ⟨hk, _, _, cut, l, moment, sep, _⟩
  · left
    have small : q^(2*b+1)+2 ≤ x.primeFactors.card := by
      have := sigma_strict hq (by omega : 1 ≤ 2*b+1)
      omega
    have cap := exponent_window (i := 2*a) hs rfl hk hp hq cut hq7 (by omega) (by omega) sep hy pair
    obtain ⟨lo,huge⟩ := cutoff_859 hs ox hp hq hne hp8 hq4 hq7 (even_two_mul a) ⟨b,rfl⟩
      rfl hk small cap hy pair
    have high := exponential_gap sep (by omega) lo (by decide)
      (by decide : 859^4 ≤ 2^39) (by decide : 410*2+39 = 859)
    have sz := joint_size hs rfl hk hp hq cut hq7 (by omega) (by omega) sep hy pair
    have prev : 513 ≤ x.primeFactors.card := by omega
    obtain ⟨e,_,bnd⟩ := count_window (i := 2*a) (j := 2*b+1)
      hs ox rfl prev hp hq hne hq7 (by omega) (by omega) hy pair
    have ea := (OMA.R_oeis_a056777_R1_H2_R1_H2_R1.mixed_dyadic
      (Nat.odd_iff.mpr ox) hs hc hp hq hne hy pair).2.2.1
    have n := no_short_odd hs ox hp hq hne hp8 hq4 hq7 ea prev small bnd hy pair
    exact ⟨lo,high,gap_square_size cut (by omega) sep,small,moment,sep,e,n,bnd,cap,sz,huge,seven⟩
  · right
    have small : p^(2*a)+2 ≤ x.primeFactors.card := by
      have := sigma_strict hp (by omega : 1 ≤ 2*a)
      omega
    have swap : y = q^((2*b+1)+1)*p^(2*a+1) := hy.trans (mul_comm _ _)
    have large := (lower_gap cut (by decide)).1
    have cap := exponent_window hs rfl (by omega) hq hp large (by omega) (by omega) (by omega) sep swap pair
    have sz := joint_size hs rfl (by omega) hq hp large (by omega) (by omega) (by omega) sep swap pair
    obtain ⟨e,_,bnd⟩ := count_window hs ox rfl (by omega) hq hp hne.symm
      (by omega) (by omega) (by omega) swap pair
    obtain ⟨lo,n⟩ := even_floor hs ox hq hne hp8 hq4 hp11 ha small bnd hy pair
    have high := exponential_gap sep (by omega) lo (by decide)
      (by decide : 130323^4 ≤ 2^69) (by decide : 65127*2+69 = 130323)
    exact ⟨lo,high,gap_square_size large (by omega) sep,small,moment,sep,e,n,bnd,cap,sz⟩

private lemma pack_power {x y p q i j k : ℕ} (hq : q.Prime) (hj : 1 ≤ j)
    (hy : y = p^(i+1)*q^(j+1)) (pk : 2*k^2 ≤ p)
    (s : q^j+2 ≤ k) (sep : 2^k < p^2*(q^j)^4)
    (cap : 27*(i+1)*2^k ≤ 64*3^k) (b : k < (8*Nat.log 2 (i+2)+18)*(i+2))
    (n : 513 ≤ i+1) (sz : x^(2^k) ≤ k^(64*3^k)) :
    ∃ N W : ℕ, y = p^N*W ∧ 0 < W ∧ W < p ∧ 513 ≤ N ∧ N ≤ p^4 ∧
      k < (8*Nat.log 2 (N+1)+18)*(N+1) ∧ x^(2^k) ≤ k^(64*3^k) := by
  have qk : q < k := (Nat.le_self_pow (by omega : j ≠ 0) q).trans_lt (by omega)
  have sq : q^(j+1) ≤ k^2 := by rw [pow_succ,sq]; gcongr; omega
  have kp : 0 < k^2 := pow_pos (by omega : 0 < k) _
  have c : i+1 ≤ 3*2^k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 27*2^k by positivity)
    have h := Nat.pow_le_pow_left (by decide : 3 ≤ 2*2) k
    rw [mul_pow] at h
    nlinarith only [cap,h,Nat.zero_le (2^k*2^k)]
  have v : 3*(q^j)^4 ≤ p^2 := by
    nlinarith only [Nat.pow_le_pow_left pk 2,Nat.pow_le_pow_left (by omega : q^j ≤ k) 4,
      Nat.zero_le (k^4)]
  exact ⟨i+1,_,hy,pow_pos hq.pos _,by omega,n,
    by nlinarith only [c,sep,Nat.mul_le_mul_left (p^2) v],b,sz⟩

/-- The hypotheses refer just to the jumps and the two factorization
types. The displayed p is the largest prime divisor of y since W < p. -/
theorem powerful_profile {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (hs : Squarefree x)
    (full : ∀ r : ℕ, r.Prime → r ∣ y → r^2 ∣ y)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    let k := x.primeFactors.card
    859 ≤ k ∧ ∃ p N W : ℕ, p.Prime ∧ 2^410 < p ∧ y = p^N*W ∧ 0 < W ∧ W < p ∧
      513 ≤ N ∧ N ≤ p^4 ∧ k < (8*Nat.log 2 (N+1)+18)*(N+1) ∧ x^(2^k) ≤ k^(64*3^k) := by
  obtain ⟨ox,hc,p,q,a,b,hp,hq,ne,hp11,hq7,p8,q4,ha,eq⟩ := powerful_shape hx hy hs full pair
  rcases two_sided hs ox hc hp hq ne hp11 hq7 p8 q4 ha eq pair with
    ⟨hk,lg,pk,s,_,sep,_,n,bnd,cap,sz,_⟩ | ⟨hk,_,pk,s,_,sep,_,n,bnd,cap,sz⟩
  · obtain ⟨N,W,h⟩ := pack_power (i := 2*a) (j := 2*b+1) hq (by omega) eq pk s sep cap bnd n sz
    exact ⟨hk,p,N,W,hp,lg,h⟩
  · have l := exponential_gap sep (by omega) (by omega : 859 ≤ x.primeFactors.card) (by decide)
      (by decide : 859^4 ≤ 2^39) (by decide : 410*2+39 = 859)
    have swap : y = q^((2*b+1)+1)*p^(2*a+1) := eq.trans (mul_comm _ _)
    obtain ⟨N,W,h⟩ := pack_power hp (by omega) swap pk s sep cap bnd (by omega) sz
    exact ⟨by omega,q,N,W,hq,l,h⟩

private lemma bounded_exponent_size {x k N B : ℕ} (hk : 859 ≤ k)
    (h : k < (8*Nat.log 2 (N+1)+18)*(N+1)) (sz : x^(2^k) ≤ k^(64*3^k)) (bn : N ≤ B) :
    let K := (8*Nat.log 2 (B+1)+18)*(B+1)
    x ≤ K^(64*3^K) := by
  let K := (8*Nat.log 2 (B+1)+18)*(B+1)
  have up : k ≤ K := by
    apply h.le.trans
    unfold K
    gcongr
  have pos : 0 < K := by omega
  apply (Nat.le_self_pow (by positivity : 2^k ≠ 0) x).trans
  apply sz.trans
  change k^(64*3^k) ≤ K^(64*3^K)
  gcongr; decide

/-- Fix a bound only on the multiplicity of the largest prime of y.
The other multiplicities and both numbers are then bounded as well. -/
theorem finite_largest_exponent (B : ℕ) :
    Set.Finite {y : ℕ | 1 < y ∧ (∀ r : ℕ, r.Prime → r ∣ y → r^2 ∣ y) ∧
      (∀ p : ℕ, p.Prime → p ∣ y → (∀ q : ℕ, q.Prime → q ∣ y → q ≤ p) → ¬p^(B+1) ∣ y) ∧
      ∃ x : ℕ, 1 < x ∧ Squarefree x ∧
        ((x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
          (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12))} := by
  let K := (8*Nat.log 2 (B+1)+18)*(B+1)
  apply (Set.finite_Iic (K^(64*3^K)+12)).subset
  rintro y ⟨hy,full,bound,x,hx,hs,pair⟩
  obtain ⟨hk,p,N,W,hp,_,e,pw,wp,n,_,k,s⟩ := powerful_profile hx hy hs full pair
  have d : p ∣ y := by rw [e]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have bn : N ≤ B := by
    by_contra! low
    apply bound p hp d
    · intro q hq dq
      rw [e] at dq
      rcases hq.dvd_mul.mp dq with a|a
      · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow a)).le
      · exact (Nat.le_of_dvd pw a).trans wp.le
    · rw [e]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p low) _
  have up : x ≤ K^(64*3^K) := bounded_exponent_size hk k s bn
  change y ≤ K^(64*3^K)+12
  rcases pair with a|a <;> omega

/- Each triple p,N,W is assigned to the interval [p^6,(p+1)^6).
Inside the interval, division with remainder by p recovers N and W. -/
private lemma code_interval {p N W : ℕ} (wp : W < p) (np : N ≤ p^4) :
    p^6+N*p+W < (p+1)^6 := by
  have h : p ≤ p^5 := Nat.le_self_pow (by decide) _
  nlinarith only [Nat.mul_le_mul_right p np,wp,h,Nat.zero_le (p^5),
    Nat.zero_le (p^4),Nat.zero_le (p^3),Nat.zero_le (p^2),Nat.zero_le p]

private lemma code_unique {p N W q M V : ℕ} (wp : W < p) (np : N ≤ p^4)
    (vq : V < q) (mq : M ≤ q^4) (eq : p^6+N*p+W = q^6+M*q+V) :
    p^N*W = q^M*V := by
  have pe : p = q := by
    rcases lt_trichotomy p q with h|h|h
    · have := (code_interval wp np).trans_le (Nat.pow_le_pow_left h 6)
      omega
    · exact h
    have := (code_interval vq mq).trans_le (Nat.pow_le_pow_left h 6)
    omega
  subst q
  have d : N*p+W = M*p+V := by omega
  have w := congrArg (· % p) d
  rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt wp,
    Nat.mod_eq_of_lt vq] at w
  have : N = M := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega)
  rw [this,w]

/-- The number of possible powerful endpoints up to X^A is at most X
for all sufficiently large X, for every positive integer A. -/
theorem powerful_counting (A : ℕ) (ha : 0 < A) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ s : Finset ℕ,
      (∀ y ∈ s, 1 < y ∧ y ≤ X^A ∧ (∀ r : ℕ, r.Prime → r ∣ y → r^2 ∣ y) ∧
        ∃ x : ℕ, 1 < x ∧ Squarefree x ∧
          ((x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
            (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12))) → s.card ≤ X := by
  let K := (8*Nat.log 2 (7*A+1)+18)*(7*A+1)
  refine ⟨K^(64*3^K)+12,?_⟩
  intro X start s h
  have enc (z : s) : ∃ p N W : ℕ, z.val = p^N*W ∧ W < p ∧ N ≤ p^4 ∧ p^6+N*p+W < X := by
    obtain ⟨hy,up,full,x,hx,hs,pair⟩ := h z z.property
    obtain ⟨hk,p,N,W,hp,lg,e,pw,wp,n,np,k,sz⟩ := powerful_profile hx hy hs full pair
    have pw' : p^N ≤ z.val := e.symm ▸ Nat.le_mul_of_pos_right _ pw
    have px : p^7 ≤ X := by
      rcases le_total N (7*A) with b|b
      · have u : x ≤ K^(64*3^K) := bounded_exponent_size hk k sz b
        have := (Nat.pow_le_pow_right hp.pos (show 7 ≤ N by omega)).trans pw'
        rcases pair with a|a <;> omega
      apply Nat.le_of_not_gt
      intro gt
      have bad := Nat.pow_lt_pow_left gt ha.ne'
      rw [← pow_mul] at bad
      exact (not_lt_of_ge ((Nat.pow_le_pow_right hp.pos b).trans (pw'.trans up))) bad
    refine ⟨p,N,W,e,wp,np,(code_interval wp np).trans_le (le_trans ?_ px)⟩
    have l : 64 ≤ p := (by decide +kernel : 64 ≤ 2^410).trans lg.le
    apply (Nat.pow_le_pow_left (show p+1 ≤ 2*p by omega) 6).trans
    rw [mul_pow,pow_succ' p 6]
    exact Nat.mul_le_mul_right _ l
  choose p N W data using enc
  let f (z : s) : Fin X := ⟨(p z)^6+N z*p z+W z,(data z).2.2.2⟩
  have inj : Function.Injective f := by
    intro z t eq
    apply Subtype.ext
    rw [(data z).1,(data t).1]
    exact code_unique (data z).2.1 (data z).2.2.1 (data t).2.1 (data t).2.2.1 (congrArg Fin.val eq)
  simpa using Fintype.card_le_of_injective f inj

private lemma factor_data {x y p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq7 : 7 ≤ q) (lt : q < p) (hi : 1 ≤ i) (hj : 1 ≤ j) (hs : Squarefree x)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    let k := x.primeFactors.card
    let C := (q^(j+1)).totient
    let S := sigma 1 (q^(j+1))
    513 ≤ k ∧ q^j < k ∧ 27*(i+1)*2^k ≤ 64*3^k ∧ p%4 = 3 ∧
    C%4 = 2 ∧ ¬8 ∣ S ∧ 4 ∣ sigma 1 y ∧ ¬8 ∣ sigma 1 y ∧
    y.totient = p^i*(p-1)*C ∧ sigma 1 y = sigma 1 (p^(i+1))*S ∧
    2^k ∣ x.totient ∧ 2^k ∣ sigma 1 x := by
  have big : 49 ≤ y := by
    rw [hy]
    exact Nat.mul_le_mul ((hq7.trans lt.le).trans (Nat.le_self_pow (by omega) _))
      (hq7.trans (Nat.le_self_pow (by omega) _))
  have ox : x%2 = 1 := by
    have oy := Nat.odd_iff.mp (show Odd (p^(i+1)*q^(j+1)) from
      (hp.odd_of_ne_two (by omega)).pow.mul (hq.odd_of_ne_two (by omega)).pow)
    rw [← hy] at oy
    rcases pair with a|a <;> omega
  have full (r : ℕ) (hr : r.Prime) (d : r ∣ y) : r^2 ∣ y := by
    rw [hy] at d ⊢
    rcases hr.dvd_mul.mp d with d|d
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow d)]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _
    rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow d)]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (by omega)) _
  have hx : 1 < x := by rcases pair with a|a <;> omega
  have hk := le_trans (by decide : 513 ≤ 859) (powerful_profile hx (by omega) hs full pair).1
  have small : q^j < x.primeFactors.card := by
    have u := small_power hp.two_le hq.two_le (exponent_bound hs ox (by omega) hp hq lt.ne' hy pair)
    rcases min_lt_iff.mp u with h|h
    · have sw := hy.trans (mul_comm _ _)
      have sep := (prime_separation hs ox hq hp lt.ne hq7 (by omega) hi sw pair).1
      have l := exponential_gap sep h.le hk (by decide)
        (by decide : 513^4 ≤ 2^37) (by decide : 238*2+37 = 513)
      have l' := gap_square_size (lower_gap l (by decide)).1 h sep
      have := Nat.le_self_pow (by omega : i ≠ 0) p
      nlinarith
    exact h
  have sep := (prime_separation hs ox hp hq lt.ne' (by omega) hq7 hj hy pair).1
  have l := exponential_gap sep small.le hk (by decide)
    (by decide : 513^4 ≤ 2^37) (by decide : 238*2+37 = 513)
  have cap := exponent_window hs rfl (by omega) hp hq (lower_gap l (by decide)).1 hq7 hj small sep hy pair
  have cp := ((Nat.coprime_primes hp hq).mpr lt.ne').pow_left (i+1) |>.pow_right (j+1)
  have f : y.totient = p^i*(p-1)*(q^(j+1)).totient := by
    rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp]
  have g : sigma 1 y = sigma 1 (p^(i+1))*sigma 1 (q^(j+1)) := by
    rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp]
  obtain ⟨df,dg⟩ := dyadic_pair hs ox
  have df' : 8 ∣ x.totient := (Nat.pow_dvd_pow 2 (by omega : 3 ≤ x.primeFactors.card)).trans df
  have dg' : 8 ∣ sigma 1 x := (Nat.pow_dvd_pow 2 (by omega : 3 ≤ x.primeFactors.card)).trans dg
  have nf : ¬8 ∣ y.totient := by rcases pair with a|a <;> omega
  have ng : ¬8 ∣ sigma 1 y := by rcases pair with a|a <;> omega
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have qo := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have c : 2 ∣ (q^(j+1)).totient := by
    rw [Nat.totient_prime_pow_succ hq]
    exact dvd_mul_of_dvd_right (by omega) _
  refine ⟨hk,small,cap,?_,?_,?_,by rcases pair with a|a <;> omega,ng,f,g,df,dg⟩
  · by_contra bad
    apply nf
    rw [f]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (by omega : 4 ∣ p-1) _) c
  · by_contra bad
    apply nf
    rw [f]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (by omega : 2 ∣ p-1) _) (by omega : 4 ∣ (q^(j+1)).totient)
  · intro d
    apply ng
    rw [g]; exact dvd_mul_of_dvd_right d _

/- Removing the least prime r leaves factors at least r+1.
The factor r+1 cancels exactly against the one in r²-1. -/
private lemma least_product (s : Finset ℕ) (lo : ∀ r ∈ s, 1 ≤ r)
    (m : ℕ) (cut : ∀ r ∈ s, m ≤ r) :
    let n := ∏ r ∈ s, r
    let f := ∏ r ∈ s, (r-1)
    let g := ∏ r ∈ s, (r+1)
    f ≤ n ∧ f*g ≤ n^2 ∧ m*n^2+n*f ≤ n^2+m*(f*g) := by
  induction s using induction_on_min generalizing m with
  | empty => simp
  | insert r s first ih =>
    have le := cut r (mem_insert_self _ _)
    have hr := lo r (mem_insert_self _ _)
    have rs : r ∉ s := fun h => (first r h).false
    obtain ⟨fn,fg,h⟩ := ih (fun t ht => lo t (mem_insert_of_mem ht)) (r+1) first
    let n := ∏ t ∈ s, t
    let f := ∏ t ∈ s, (t-1)
    let g := ∏ t ∈ s, (t+1)
    change f*g ≤ n^2 at fg
    change (r+1)*n^2+n*f ≤ n^2+(r+1)*(f*g) at h
    have a : r-1+1 = r := Nat.sub_add_cancel hr
    have b : (r-1)*(r+1)+1 = r^2 := by nlinarith
    have up : (r-1)*f*((r+1)*g) ≤ (r*n)^2 := by
      nlinarith only [Nat.mul_le_mul (show (r-1)*(r+1) ≤ r^2 by omega) fg]
    simp only [prod_insert rs]
    refine ⟨Nat.mul_le_mul (Nat.sub_le _ _) fn,up,?_⟩
    change m*(r*n)^2+r*n*((r-1)*f) ≤ (r*n)^2+m*((r-1)*f*((r+1)*g))
    have strong : r*(r*n)^2+r*n*((r-1)*f) ≤ (r*n)^2+r*((r-1)*f*((r+1)*g)) := by
      nlinarith only [Nat.mul_le_mul_left (r*(r-1)) h,
        congrArg (fun t => t*r^2*n^2) a]
    nlinarith only [strong,Nat.mul_le_mul_right ((r*n)^2-(r-1)*f*((r+1)*g)) le,
      congrArg (fun t => m*t) (Nat.sub_add_cancel up),congrArg (fun t => r*t) (Nat.sub_add_cancel up)]

/-- A bound on the product defect with just a lower bound on the primes.
Equality holds for a single prime at the cutoff. -/
theorem least_defect {x m : ℕ} (hs : Squarefree x) (lo : ∀ r ∈ x.primeFactors, m ≤ r) :
    m*(x^2-x.totient*sigma 1 x) ≤ x*(x-x.totient) := by
  have h := (least_product x.primeFactors (fun _ h => (Nat.prime_of_mem_primeFactors h).one_le) m lo).2.2
  rw [Nat.prod_primeFactors_of_squarefree hs,← (squarefree_products hs).1,← (squarefree_products hs).2] at h
  rw [Nat.mul_sub,Nat.mul_sub,← sq x]
  omega

private lemma factor_defect {r d x : ℕ} (hr : r.Prime) (hs : Squarefree x) (hx : x = r*d) :
    x^2-x.totient*sigma 1 x = d^2+(r^2-1)*(d^2-d.totient*sigma 1 d) ∧
    x-x.totient = d+(r-1)*(d-d.totient) := by
  subst x
  have cp := Nat.coprime_of_squarefree_mul hs
  rw [Nat.totient_mul cp,isMultiplicative_sigma.map_mul_of_coprime cp,
    Nat.totient_prime hr,show sigma 1 r = r+1 by
      simpa only [pow_one,add_comm] using (show sigma 1 (r^1) = 1+r by
        rw [sigma_one_apply_prime_pow hr]; simp [add_comm])]
  have r1 := Nat.sub_add_cancel hr.one_le
  have r2 := Nat.sub_add_cancel (show 1 ≤ r^2 from Nat.one_le_pow _ _ hr.pos)
  have a := Nat.sub_add_cancel (product_upper d)
  have b := Nat.sub_add_cancel (Nat.totient_le d)
  constructor
  · apply Nat.sub_eq_of_eq_add
    nlinarith only [congrArg (fun t => (r^2-1)*t) a,congrArg (fun t => t*d^2) r2,
      congrArg (fun t => t*(d.totient*sigma 1 d)) r2,
      congrArg (fun t => t*((r+1)*d.totient*sigma 1 d)) r1]
  apply Nat.sub_eq_of_eq_add
  nlinarith only [congrArg (fun t => (r-1)*t) b,congrArg (fun t => t*d) r1]

private lemma high_base {p k q j : ℕ} (hk : 513 ≤ k) (hj : 1 ≤ j)
    (small : q^j < k) (sep : 2^k < p^2*(q^j)^4) : 10000*(q^(j+2))^2 < p := by
  have growth (a : ℕ) (ha : 513 ≤ a) : 10000^2*a^16 ≤ 2^a := by
    induction a,ha using Nat.le_induction with
    | base => decide +kernel
    | succ a ha ih =>
      have u := Nat.pow_le_pow_left (show 513*(a+1) ≤ 514*a by omega) 16
      rw [mul_pow,mul_pow] at u
      rw [pow_succ 2]
      nlinarith only [u,ih,Nat.zero_le (a^16)]
  have qk := (Nat.le_self_pow (by omega : j ≠ 0) q).trans small.le
  have q3 : q^(j+2) ≤ k^3 := by rw [pow_add,pow_succ' k 2]; gcongr
  by_contra! bad
  have e : 10000*(q^(j+2))^2 ≤ 10000*(k^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q3 2)
  have t := Nat.mul_le_mul (Nat.pow_le_pow_left (bad.trans e) 2) (Nat.pow_le_pow_left small.le 4)
  nlinarith only [t,sep,growth k hk]

private lemma ratio_close {x y F G f g q Q : ℕ}
    (large : 10000*Q^2 ≤ y) (hq : 1 ≤ q) (qQ : q ≤ Q)
    (fy : F ≤ y) (gy : G ≤ 2*y) (fg : f*g ≤ x^2)
    (loss : 1000*Q*(q*(y-F)) ≤ 1000*Q*y+y)
    (d : y^2 ≤ Q*(y^2-F*G)) (u : Q*(y^2-F*G) ≤ y^2+Q*y)
    (pair : (x+12 = y ∧ F = f+12 ∧ G = g+12) ∨
      (y+12 = x ∧ f = F+12 ∧ g = G+12)) :
    let D := x^2-f*g
    (Q-1)*D < x^2 ∧ x^2 < (Q+1)*D ∧ 100*Q*(q*(x-f)) ≤ (100*Q+1)*x := by
  have l : 10000*Q ≤ y := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) Q)) large
  have ll : 0 < y := by omega
  have t : x-f = y-F := by rcases pair with a|a <;> omega
  have le : y ≤ x+12 := by rcases pair with a|a <;> omega
  have near : x^2 ≤ y^2+25*y ∧ y^2 ≤ x^2+25*y := by
    rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> constructor <;> nlinarith
  have width : x^2-f*g ≤ y^2-F*G+24*y ∧ y^2-F*G ≤ x^2-f*g+24*y := by
    have fgy : F*G ≤ y^2 := by
      by_contra! bad
      rw [Nat.sub_eq_zero_of_le bad.le,mul_zero] at d
      nlinarith
    rcases pair with ⟨a,b,c⟩|⟨a,b,c⟩ <;>
      zify [fgy,fg] <;> zify at a b c fy gy <;> constructor <;> nlinarith only [a,b,c,fy,gy,
        Nat.cast_nonneg (α := ℤ) F,Nat.cast_nonneg (α := ℤ) G]
  have need : 60*Q*y < x^2-f*g := by
    apply Nat.lt_of_mul_lt_mul_left (a := Q)
    nlinarith only [d,Nat.mul_le_mul_left Q width.2,Nat.mul_le_mul_right y large,
      Nat.mul_pos (pow_pos (by omega : 0 < Q) 2) ll]
  dsimp only
  rw [t]
  refine ⟨?_,?_,?_⟩
  · have v := Nat.mul_le_mul_right y (show 1 ≤ Q by omega)
    nlinarith only [near.2,need,Nat.mul_le_mul_left Q width.1,u,v,Nat.zero_le (Q*y),
      congrArg (fun n => n*(x^2-f*g)) (Nat.sub_add_cancel (by omega : 1 ≤ Q))]
  · nlinarith only [near.1,need,Nat.mul_le_mul_left Q width.2,d,
      Nat.mul_le_mul_right y (show 1 ≤ Q by omega),Nat.zero_le (Q*y)]
  · nlinarith only [loss,l,le,Nat.mul_le_mul_left Q le,show 1 ≤ Q by omega]

private lemma ratio_data {x y p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq7 : 7 ≤ q) (pq : q < p) (large : 10000*(q^(j+2))^2 < p)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    let Q := q^(j+2)
    let D := x^2-x.totient*sigma 1 x
    (Q-1)*D < x^2 ∧ x^2 < (Q+1)*D ∧ 100*Q*(q*(x-x.totient)) ≤ (100*Q+1)*x := by
  let A := p^(i+1)
  let B := q^(j+1)
  let Q := q^(j+2)
  have cp := ((Nat.coprime_primes hp hq).mpr pq.ne').pow_left (i+1) |>.pow_right (j+1)
  have bq : B ≤ Q := Nat.pow_le_pow_right hq.pos (by omega)
  have qq : q ≤ Q := Nat.le_self_pow (by omega) _
  have bp : B ≤ p := by
    have l : Q ≤ Q^2 := Nat.le_self_pow (by decide) _
    change 10000*Q^2 < p at large
    omega
  have py : p ≤ y := by
    rw [hy]
    exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have g : sigma 1 y ≤ 2*y := by
    rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp]
    nlinarith only [Nat.mul_le_mul (sigma_four_thirds hp (by omega) (i+1))
      (sigma_four_thirds hq (by omega) (j+1)),Nat.zero_le (p^(i+1)*q^(j+1))]
  have loss : q*(y-y.totient) = y+(q-1)*B*p^i := by
    have f : q*y.totient+(y+(q-1)*B*p^i) = q*y := by
      rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq]
      unfold B
      rw [pow_succ p i,pow_succ q j]
      nlinarith only [congrArg (fun t => q*(q-1)*p^i*q^j*t) (Nat.sub_add_cancel hp.one_le),
        congrArg (fun t => q*p^i*p*q^j*t) (Nat.sub_add_cancel hq.one_le)]
    rw [Nat.mul_sub]
    omega
  have d : y^2+p^i*q^j = y.totient*sigma 1 y + A^2*q^j+B^2*p^i := by
    have a : A.totient*sigma 1 A + p^i = A^2 := power_product hp i
    have b : B.totient*sigma 1 B + q^j = B^2 := power_product hq j
    rw [hy,Nat.totient_mul cp,isMultiplicative_sigma.map_mul_of_coprime cp,mul_pow]
    change A^2*B^2+_ = A.totient*B.totient*(sigma 1 A*sigma 1 B)+_+_
    rw [← a,← b]; ring
  have e : Q*(A^2*q^j) = y^2 := by
    rw [hy,mul_pow,mul_left_comm,← pow_add,show j+2+j = (j+1)*2 by omega,pow_mul q]
  have a : B^2*p^i ≤ y := by
    rw [hy,pow_succ p i]
    change B^2*p^i ≤ p^i*p*B
    nlinarith only [Nat.mul_le_mul_left (B*p^i) bp]
  have b : p^i*q^j ≤ B^2*p^i := by
    have h : q^j ≤ B := Nat.pow_le_pow_right hq.pos (by omega)
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (h.trans (Nat.le_self_pow (by decide) _))
  have s := Nat.sub_add_cancel (product_upper y)
  apply ratio_close (Q := Q) (large.le.trans py) hq.one_le qq (Nat.totient_le y) g (product_upper x)
    _ _ _ pair
  · rw [loss]
    have h : 1000*Q*(q-1) ≤ p := by
      have t := Nat.mul_le_mul_left (1000*Q) (show q-1 ≤ Q by omega)
      change 10000*Q^2 < p at large
      nlinarith only [large,t,Nat.zero_le (Q^2)]
    have ay : y = p^i*p*B := by rw [hy,pow_succ p i]
    nlinarith only [ay,Nat.mul_le_mul_right (B*p^i) h]
  · nlinarith only [e,congrArg (fun t => Q*t) d,congrArg (fun t => Q*t) s,Nat.mul_le_mul_left Q b]
  · nlinarith only [e,congrArg (fun t => Q*t) d,congrArg (fun t => Q*t) s,
      Nat.mul_le_mul_left Q a,Nat.zero_le (Q*p^i*q^j)]

private lemma ratio_upper {x D T q B Q : ℕ} (hq : 7 ≤ q) (e : Q = B*q) (pos : 0 < Q)
    (d : x^2 < (Q+1)*D) (ft : 100*Q*(q*T) ≤ (100*Q+1)*x) :
    x*T < (B+1)*D := by
  have a : (100*Q+1)*(Q+1) ≤ 100*Q*q*(B+1) := by
    nlinarith only [Nat.mul_le_mul_left Q hq,congrArg (fun t => Q*t) e,pos]
  by_contra! bad
  nlinarith only [Nat.mul_le_mul_left x ft,Nat.mul_lt_mul_of_pos_left d (show 0 < 100*Q+1 by omega),
    Nat.mul_le_mul_right D a,Nat.mul_le_mul_left (100*Q*q) bad]

/-- The least prime of the squarefree endpoint is confined to a finite
interval determined by the smaller prime power alone. -/
theorem least_prime_window {x y p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq7 : 7 ≤ q) (pq : q < p) (hi : 1 ≤ i) (hj : 1 ≤ j) (hs : Squarefree x)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    q^(j+2) < x.minFac^2 ∧ x.minFac < q^(j+1) := by
  obtain ⟨hk,small,_⟩ := factor_data hp hq hq7 pq hi hj hs hy pair
  have ox : x%2 = 1 := by
    have oy := Nat.odd_iff.mp (show Odd (p^(i+1)*q^(j+1)) from
      (hp.odd_of_ne_two (by omega)).pow.mul (hq.odd_of_ne_two (by omega)).pow)
    rw [← hy] at oy
    rcases pair with a|a <;> omega
  have sep := (prime_separation hs ox hp hq pq.ne' (by omega) hq7 hj hy pair).1
  have high := high_base hk hj small sep
  obtain ⟨d,u,f⟩ := ratio_data hp hq hq7 pq high hy pair
  have e : q^(j+2) = q^(j+1)*q := pow_succ _ _
  have upper := ratio_upper hq7 e (pow_pos hq.pos _) u f
  have hx : x ≠ 1 := by
    rintro rfl
    simp at hk
  have hr := Nat.minFac_prime hx
  have least := least_defect (m := x.minFac) hs (fun r h =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors h).two_le (Nat.dvd_of_mem_primeFactors h))
  have hi' : x.minFac ≤ q^(j+1) := by
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_right _ bad)) (least.trans_lt upper)
  obtain ⟨z,hz⟩ := Nat.minFac_dvd x
  have low : q^(j+2) ≤ x.minFac^2 := by
    by_contra! bad
    have l : z^2 ≤ x^2-x.totient*sigma 1 x := (factor_defect hr hs hz).1.symm ▸ Nat.le_add_right _ _
    have a := Nat.mul_le_mul (by omega : x.minFac^2 ≤ q^(j+2)-1) l
    have eq : x.minFac^2*z^2 = x^2 := by rw [← mul_pow,← hz]
    omega
  have gt : q < x.minFac := by
    by_contra! bad
    have e' := Nat.pow_lt_pow_right hq.one_lt (show 2 < j+2 by omega)
    exact (not_lt_of_ge (low.trans (Nat.pow_le_pow_left bad 2))) e'
  have nd (n : ℕ) : ¬ x.minFac ∣ q^n := fun h =>
    gt.ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)).symm
  exact ⟨low.lt_of_ne (fun h => nd _ (h.symm ▸ dvd_pow_self _ (by decide : 2 ≠ 0))),
    hi'.lt_of_ne (fun h => nd _ (dvd_of_eq h))⟩

/- After peeling off the first prime, use the same defect estimate on
the remaining squarefree part to get an explicit second prime cutoff. -/
private lemma next_factor_test {x r q Q s : ℕ} (hs : Squarefree x) (hr : r.Prime)
    (e : x.minFac = r) (qs : 0 < q) (pos : 0 < Q) (sp : 0 < s)
    (u : x^2 < (Q+1)*(x^2-x.totient*sigma 1 x))
    (ft : 100*Q*(q*(x-x.totient)) ≤ (100*Q+1)*x)
    (test : (Q+1)*(100*Q*q*s+(r+1)*((100*Q+1)*r)) ≤
      100*Q*q*s*r^2+(Q+1)*(r+1)*(100*Q*q)) :
    ∃ t ∈ x.primeFactors, r < t ∧ t < s := by
  obtain ⟨z,hz⟩ : r ∣ x := e ▸ Nat.minFac_dvd x
  have sf : Squarefree (r*z) := hz ▸ hs
  by_contra! none
  have lo (t : ℕ) (ht : t ∈ z.primeFactors) : s ≤ t := by
    have rp := Nat.prime_of_mem_primeFactors ht
    have d := Nat.dvd_of_mem_primeFactors ht
    have dx : t ∣ x := by rw [hz]; exact dvd_mul_of_dvd_right d _
    have le := Nat.minFac_le_of_dvd rp.two_le dx
    have ne : t ≠ r := by
      rintro rfl
      exact (Nat.squarefree_iff_prime_squarefree.mp sf _ rp) (Nat.mul_dvd_mul_left t d)
    exact none t (Nat.mem_primeFactors.mpr ⟨rp,dx,hs.ne_zero⟩) (by omega)
  have a := least_defect sf.of_mul_right lo
  obtain ⟨dd,tt⟩ := factor_defect hr hs hz
  rw [dd,hz] at u
  rw [tt,hz] at ft
  have eq : (r-1)*(r+1) = r^2-1 := by
    have := Nat.sub_add_cancel hr.one_le
    apply Nat.eq_sub_of_add_eq
    nlinarith
  rw [← eq] at u
  nlinarith only [Nat.mul_lt_mul_of_pos_left u (show 0 < 100*Q*q*s by positivity),
    Nat.mul_le_mul_left ((Q+1)*(r+1)*z) ft, Nat.mul_le_mul_left (100*Q*q*(Q+1)*(r-1)*(r+1)) a,
    Nat.mul_le_mul_right (z^2) test]

private lemma seven_avoid {x p a : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (ea : a%2 = 0)
    (f : x.totient = (p^(2*a+1)*7^2).totient+12)
    (g : sigma 1 x = sigma 1 (p^(2*a+1)*7^2)+12) :
    ¬ 5 ∣ x.totient ∧ ¬ 7 ∣ x.totient ∧ ¬ 19 ∣ sigma 1 x := by
  have h7 : Nat.Prime 7 := by decide
  have cp := ((Nat.coprime_primes hp h7).mpr (by omega)).pow_left (2*a+1) |>.pow_right 2
  rw [Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,show (7^2 : ℕ).totient = 42 by decide] at f
  have g7 : sigma 1 (7^2) = 57 := by rw [sigma_one_apply_prime_pow h7]; norm_num [sum_range_succ]
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,g7] at g
  have np : ¬5 ∣ p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).not.mpr (by omega)
  have pow : p^4 ≡ 1 [MOD 5] := by
    exact Nat.ModEq.pow_card_sub_one_eq_one (by decide : Nat.Prime 5)
      ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr np).symm
  have e : p^(2*a) ≡ 1 [MOD 5] := by
    rw [show 2*a = 4*(a/2) by omega,pow_mul]
    simpa only [one_pow] using pow.pow (a/2)
  have h := ((e.mul_right (p-1)).mul_right 42).add_right 12
  rw [← f,one_mul] at h
  unfold Nat.ModEq at h
  exact ⟨by omega,by omega,by omega⟩

private lemma not_forty_seven {x : ℕ} (hs : Squarefree x)
    (u : x^2 < (343+1)*(x^2-x.totient*sigma 1 x))
    (ft : 100*343*(7*(x-x.totient)) ≤ (100*343+1)*x) : x.minFac ≠ 47 := by
  intro e
  obtain ⟨t,ht,l,h⟩ := next_factor_test hs (by decide : Nat.Prime 47) e (by decide : 0 < 7)
    (by decide : 0 < 343) (by decide : 0 < 53) u ft (by decide)
  have prime := Nat.prime_of_mem_primeFactors ht
  revert prime
  interval_cases t <;> decide

private lemma seven_factor {x p a : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (ha : 2 ≤ a)
    (ea : a%2 = 0) (hs : Squarefree x)
    (e : p^(2*a+1)*7^2+12 = x)
    (f : x.totient = (p^(2*a+1)*7^2).totient+12)
    (g : sigma 1 x = sigma 1 (p^(2*a+1)*7^2)+12) :
    x.minFac = 19 ∨ x.minFac = 23 := by
  have h7 : Nat.Prime 7 := by decide
  have pair : (x+12 = p^(2*a+1)*7^2 ∧ (p^(2*a+1)*7^2).totient = x.totient+12 ∧
      sigma 1 (p^(2*a+1)*7^2) = sigma 1 x+12) ∨
      (p^(2*a+1)*7^2+12 = x ∧ x.totient = (p^(2*a+1)*7^2).totient+12 ∧
        sigma 1 x = sigma 1 (p^(2*a+1)*7^2)+12) := .inr ⟨e,f,g⟩
  obtain ⟨l,u⟩ := least_prime_window (i := 2*a) (j := 1) hp h7 (by decide) (by omega)
    (by omega) (by decide) hs rfl pair
  have rp := Nat.minFac_prime (by omega : x ≠ 1)
  have mem := Nat.mem_primeFactors.mpr ⟨rp,Nat.minFac_dvd x,hs.ne_zero⟩
  have df : x.minFac-1 ∣ x.totient := by
    rw [(squarefree_products hs).1]
    exact dvd_prod_of_mem (fun r => r-1) mem
  have dg : x.minFac+1 ∣ sigma 1 x := by
    rw [(squarefree_products hs).2]
    exact dvd_prod_of_mem (fun r => r+1) mem
  obtain ⟨n5,n7,n19⟩ := seven_avoid hp hp11 ea f g
  have table : ∀ r : Fin 49, r.val.Prime → 343 < r.val^2 → ¬5 ∣ r.val-1 → ¬7 ∣ r.val-1 →
      ¬19 ∣ r.val+1 → r.val = 19 ∨ r.val = 23 ∨ r.val = 47 := by decide +kernel
  rcases table ⟨x.minFac,u⟩ rp l (fun h => n5 (h.trans df)) (fun h => n7 (h.trans df))
      (fun h => n19 (h.trans dg)) with a|b|r
  · exact .inl a
  · exact .inr b
  have hk := (factor_data (i := 2*a) (j := 1) hp h7 (by decide) (by omega) (by omega)
    (by decide) hs rfl pair).1
  have ox : x%2 = 1 := by
    have h := Nat.odd_iff.mp (show Odd (p^(2*a+1)*7^2) from
      (hp.odd_of_ne_two (by omega)).pow.mul (by decide : Odd 7).pow)
    omega
  have sep := (prime_separation (i := 2*a) (j := 1) hs ox hp h7 (by omega) (by omega)
    (by decide) (by decide) rfl pair).1
  have high := high_base hk (by decide : 1 ≤ 1) (by omega) sep
  obtain ⟨_,d,t⟩ := ratio_data (i := 2*a) hp h7 (by decide) (by omega) high rfl pair
  exact (not_forty_seven hs d t r).elim

/-- No upper bound on the number of factors of x. In this subfamily
the two possible least primes exclude a whole progression of exponents. -/
theorem seven_progression {x y p a : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 9 ≤ x.primeFactors.card) (hp : p.Prime) (hp11 : 11 ≤ p) (hp8 : p%8 = 3)
    (ha : 2 ≤ a) (hy : y = p^(2*a+1)*7^2)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    (x.minFac = 19 ∧ ¬9 ∣ 2*a+1) ∨ (x.minFac = 23 ∧ ¬11 ∣ 2*a+1) := by
  obtain ⟨_,ea,orient⟩ := seven_square hs ox hc hp hp11 hp8 hy pair
  subst y
  obtain ⟨e,f,g⟩ := pair.resolve_left (by rintro ⟨e,_⟩; omega)
  rcases seven_factor hp hp11 ha (by omega) hs e f g with r|r
  · refine .inl ⟨r,?_⟩
    intro bad
    have dx : 19 ∣ x := r ▸ Nat.minFac_dvd x
    obtain ⟨t,ht⟩ := bad
    rw [← e,ht,mul_comm 9 t,pow_mul] at dx
    have tab : ∀ t : Fin 19, ¬19 ∣ t.val^9*7^2+12 := by decide +kernel
    exact tab ⟨p^t%19,by omega⟩ (((((Nat.mod_modEq (p^t) 19).pow 9).mul_right (7^2)).add_right 12).dvd_iff
      (dvd_refl 19) |>.mpr dx)
  refine .inr ⟨r,?_⟩
  intro bad
  have dx : 23 ∣ x := r ▸ Nat.minFac_dvd x
  obtain ⟨t,ht⟩ := bad
  rw [← e,ht,mul_comm 11 t,pow_mul] at dx
  have tab : ∀ t : Fin 23, ¬23 ∣ t.val^11*7^2+12 := by decide +kernel
  exact tab ⟨p^t%23,by omega⟩ (((((Nat.mod_modEq (p^t) 23).pow 11).mul_right (7^2)).add_right 12).dvd_iff
    (dvd_refl 23) |>.mpr dx)

private lemma prime_profile {p P i t m : ℕ} (hp : p.Prime) (pe : P ≡ p [MOD m]) (pp : 1 ≤ P)
    (per : P^t ≡ 1 [MOD m] ∧ (∑ j ∈ range t, P^j) ≡ 0 [MOD m]) :
    let n := i%t
    P^(n+1) ≡ p^(i+1) [MOD m] ∧ P^n*(P-1) ≡ (p^(i+1)).totient [MOD m] ∧
      (∑ j ∈ range (n+2), P^j) ≡ sigma 1 (p^(i+1)) [MOD m] := by
  have red (a b : ℕ) :
      (∑ j ∈ range a, P^j) ≡ (∑ j ∈ range (a+t*b), P^j) [MOD m] := by
    induction b with
    | zero => simp [Nat.ModEq]
    | succ b ih =>
      rw [Nat.mul_succ,← add_assoc,sum_range_add]
      simp only [pow_add P (a+t*b),← mul_sum]
      simpa only [mul_zero,add_zero] using ih.add (per.2.symm.mul_left (P^(a+t*b)))
  have pn : P^(i%t) ≡ p^i [MOD m] := by
    have h := (per.1.pow (i/t)).symm.mul_left (P^(i%t))
    rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at h
    exact h.trans (pe.pow i)
  rw [Nat.totient_prime_pow_succ hp,sigma_one_apply_prime_pow hp]
  dsimp only
  refine ⟨by rw [pow_succ,pow_succ p]; exact pn.mul pe, pn.mul (pe.sub_right pp hp.one_le),?_⟩
  have h := red (i%t+2) (i/t)
  rw [add_right_comm,Nat.mod_add_div] at h
  exact h.trans (geo_mod pe _)

private lemma squarefree_dvd {x r : ℕ} (hs : Squarefree x) (mem : r ∈ x.primeFactors) :
    r-1 ∣ x.totient ∧ r+1 ∣ sigma 1 x := by
  rw [(squarefree_products hs).1,(squarefree_products hs).2]
  exact ⟨dvd_prod_of_mem (fun t => t-1) mem,dvd_prod_of_mem (fun t => t+1) mem⟩

/-- If neither product has a factor 5, every prime contributes
`r-1 ≡ r(r+1)` modulo 5. -/
theorem squarefree_five {x : ℕ} (hs : Squarefree x) (nx : ¬5 ∣ x) :
    5 ∣ x.totient ∨ 5 ∣ sigma 1 x ∨ x.totient ≡ x*sigma 1 x [MOD 5] := by
  by_cases hf : 5 ∣ x.totient
  · exact .inl hf
  by_cases hg : 5 ∣ sigma 1 x
  · exact .inr (.inl hg)
  right; right
  have h (r : ℕ) (mem : r ∈ x.primeFactors) : r-1 ≡ r*(r+1) [MOD 5] := by
    obtain ⟨f,g⟩ := squarefree_dvd hs mem
    have d := Nat.dvd_of_mem_primeFactors mem
    have a : ¬ 5 ∣ r := fun e => nx (e.trans d)
    have b : ¬ 5 ∣ r-1 := fun e => hf (e.trans f)
    have c : ¬ 5 ∣ r+1 := fun e => hg (e.trans g)
    rw [Nat.ModEq,Nat.mul_mod]
    rcases (show r%5 = 2 ∨ r%5 = 3 by omega) with e|e <;> rw [e] <;> omega
  have c := Nat.ModEq.prod (f := fun r => r-1) (g := fun r => r*(r+1)) h
  rw [prod_mul_distrib,Nat.prod_primeFactors_of_squarefree hs,← (squarefree_products hs).1,
    ← (squarefree_products hs).2] at c
  exact c

private lemma free_three {x : ℕ} (hs : Squarefree x) (nx : ¬3 ∣ x) :
    x.totient%3 ≠ 2 ∧ 3^x.primeFactors.card ∣ x.totient*sigma 1 x := by
  have nz (r : ℕ) (mem : r ∈ x.primeFactors) : ¬3 ∣ r :=
    fun e => nx (e.trans (Nat.dvd_of_mem_primeFactors mem))
  constructor
  · by_cases hf : 3 ∣ x.totient
    · omega
    have h (r : ℕ) (mem : r ∈ x.primeFactors) : r-1 ≡ 1 [MOD 3] := by
      have d := nz r mem
      have a : ¬3 ∣ r-1 := fun e => hf (e.trans (squarefree_dvd hs mem).1)
      unfold Nat.ModEq; omega
    have c := Nat.ModEq.prod_one (f := fun r => r-1) h
    rw [← (squarefree_products hs).1,Nat.ModEq] at c
    omega
  rw [(squarefree_products hs).1,(squarefree_products hs).2,← prod_mul_distrib,← prod_const]
  apply prod_dvd_prod_of_dvd
  intro r mem
  have := nz r mem
  rcases (show 3 ∣ r-1 ∨ 3 ∣ r+1 by omega) with h|h
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right h _

private lemma coprime_three {p : ℕ} (hp : p.Prime) (lo : 7 ≤ p) : ¬3 ∣ p :=
  (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).not.mpr (by omega)

/-- In either orientation at least one prime base is 1 modulo 3. -/
theorem base_three {x y p q a b : ℕ} (hs : Squarefree x) (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (pl : 7 ≤ p) (ql : 7 ≤ q) (hy : y = p^(2*a+1)*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    (p%3 = 1 ∨ q%3 = 1) ∧ 3^x.primeFactors.card ∣ x.totient*sigma 1 x := by
  have np := coprime_three hp pl
  have nq := coprime_three hq ql
  have th : Nat.Prime 3 := by decide
  have ny : ¬3 ∣ y := by
    rw [hy]; intro bad
    exact (th.dvd_mul.mp bad).elim (fun d => np (th.dvd_of_dvd_pow d)) (fun d => nq (th.dvd_of_dvd_pow d))
  obtain ⟨f,g⟩ := free_three hs (by rcases pair with e|e <;> omega)
  refine ⟨?_,g⟩
  by_contra! bad
  have sqp : p^2 ≡ 1 [MOD 3] := by rw [Nat.ModEq,Nat.pow_mod,show p%3 = 2 by omega]
  have sqq : q^2 ≡ 1 [MOD 3] := by rw [Nat.ModEq,Nat.pow_mod,show q%3 = 2 by omega]
  have h : y.totient ≡ 2 [MOD 3] := by
    have cp := ((Nat.coprime_primes hp hq).mpr ne).pow_left (2*a+1) |>.pow_right (2*b+2)
    rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq,
      pow_succ q (2*b),pow_mul,pow_mul]
    have c := ((sqp.pow a).mul (show p-1 ≡ 1 [MOD 3] by unfold Nat.ModEq; omega)).mul
      (((sqq.pow b).mul (show q ≡ 2 [MOD 3] by unfold Nat.ModEq; omega)).mul
        (show q-1 ≡ 1 [MOD 3] by unfold Nat.ModEq; omega))
    simpa only [one_pow,one_mul,mul_one] using c
  unfold Nat.ModEq at h
  rcases pair with e|e <;> omega

private lemma fifth_profile {p q b Q t m : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (eq : Q ≡ q [MOD m]) (pos : 1 ≤ Q)
    (per : Q^t ≡ 1 [MOD m] ∧ (∑ j ∈ range t, Q^j) ≡ 0 [MOD m]) :
    let n := (2*b+1)%t
    let y := p^5*q^(2*b+2)
    p^5*Q^(n+1) ≡ y [MOD m] ∧ p^4*(p-1)*(Q^n*(Q-1)) ≡ y.totient [MOD m] ∧
      (∑ i ∈ range 6, p^i)*(∑ i ∈ range (n+2), Q^i) ≡ sigma 1 y [MOD m] := by
  have cp := ((Nat.coprime_primes hp hq).mpr ne).pow_left 5 |>.pow_right (2*b+2)
  obtain ⟨e,f,g⟩ := prime_profile (i := 2*b+1) hq eq pos per
  dsimp only
  rw [Nat.totient_mul cp,isMultiplicative_sigma.map_mul_of_coprime cp,
    Nat.totient_prime_pow_succ hp,sigma_one_apply_prime_pow hp]
  exact ⟨e.mul_left _,f.mul_left _,g.mul_left _⟩

set_option maxHeartbeats 800000 in
private lemma fifth_table :
    ∀ z : Fin 9, let p := 8*z.val+11
    p.Prime → ∀ r b : Fin 16, let Q := 4*r.val+3
      let n := 2*b.val+1
      let f := p^4*(p-1)*(Q^n*(Q-1))
      let g := (∑ i ∈ range 6, p^i)*(∑ i ∈ range (n+2), Q^i)
      ((f%64 = 12 ∧ g%64 = 12) ∨ ((f+12)%64 = 0 ∧ (g+12)%64 = 0)) →
        f%64 = 12 ∧ ((p = 19 ∧ b.val%2 = 0) ∨ (p = 67 ∧ b.val%2 = 1)) := by
  decide +kernel

private lemma fifth_dyadic {x y p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (lo : 11 ≤ p) (hi : p < 83) (p8 : p%8 = 3) (q4 : q%4 = 3)
    (dy : 64 ∣ x.totient) (dg : 64 ∣ sigma 1 x) (hy : y = p^5*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∧
      ((p = 19 ∧ b%2 = 0) ∨ (p = 67 ∧ b%2 = 1)) := by
  have per : ∀ r : Fin 16, let Q := 4*r.val+3
      Q^32 ≡ 1 [MOD 64] ∧ (∑ j ∈ range 32, Q^j) ≡ 0 [MOD 64] := by decide +kernel
  let r : Fin 16 := ⟨q%64/4,by omega⟩
  have eq : 4*r.val+3 ≡ q [MOD 64] := by unfold Nat.ModEq r; dsimp; omega
  obtain ⟨_,f,g⟩ := fifth_profile (b := b) hp hq ne eq (by omega) (per r)
  have tab := fifth_table ⟨(p-11)/8,by omega⟩
  dsimp only at tab
  rw [show 8*((p-11)/8)+11 = p by omega] at tab
  have ck := tab hp r ⟨b%16,by omega⟩
  dsimp only at ck
  rw [show (2*b+1)%32 = 2*(b%16)+1 by omega,← hy,Nat.ModEq] at f g
  obtain ⟨d,c⟩ := ck (by rcases pair with h|h <;> omega)
  exact ⟨pair.resolve_right (by rintro ⟨_,a,_⟩; omega),by omega⟩

private lemma fifth_five {x y p q b : ℕ} (hs : Squarefree x) (nx : ¬5 ∣ x)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (ql : 7 ≤ q)
    (hy : y = p^5*q^(2*b+2)) (jump : x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12)
    (c : (p = 19 ∧ b%2 = 0) ∨ (p = 67 ∧ b%2 = 1)) : False := by
  have per : ∀ r : Fin 5, r.val ≠ 0 →
      r.val^20 ≡ 1 [MOD 5] ∧ (∑ j ∈ range 20, r.val^j) ≡ 0 [MOD 5] := by decide +kernel
  have tab : ∀ p : Fin 68, p.val = 19 ∨ p.val = 67 → ∀ b : Fin 10,
      ((p.val = 19 ∧ b.val%2 = 0) ∨ (p.val = 67 ∧ b.val%2 = 1)) → ∀ r : Fin 5, r.val ≠ 0 →
      let n := 2*b.val+1
      let u := p.val^5*r.val^(n+1)+3
      let f := p.val^4*(p.val-1)*(r.val^n*(r.val-1))+3
      let g := (∑ i ∈ range 6, p.val^i)*(∑ i ∈ range (n+2), r.val^i)+3
      u%5 ≠ 0 → f%5 ≠ 0 ∧ g%5 ≠ 0 ∧ f%5 ≠ u%5*(g%5)%5 := by decide +kernel
  have h : ¬5 ∣ q := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).not.mpr (by omega)
  have l : q%5 ≠ 0 := by omega
  obtain ⟨e,f,g⟩ := fifth_profile (b := b) hp hq ne (Nat.mod_modEq q 5) (by omega)
    (per ⟨q%5,by omega⟩ l)
  have a := e.add_right 3
  have z := f.add_right 3
  have w := g.add_right 3
  rw [show (2*b+1)%20 = 2*(b%10)+1 by omega,← hy,Nat.ModEq] at a z w
  have test := tab ⟨p,by omega⟩ (by dsimp; omega) ⟨b%10,by omega⟩ (by dsimp; omega) ⟨q%5,by omega⟩ l
  dsimp only at test
  obtain ⟨hf,hg,hh⟩ := test (by omega)
  have r := squarefree_five hs nx
  rw [Nat.ModEq,Nat.mul_mod] at r
  rw [show (p^5*(q%5)^(2*(b%10)+1+1)+3)%5 = x%5 by omega,
    show ((∑ i ∈ range 6, p^i)*(∑ i ∈ range (2*(b%10)+1+2), (q%5)^i)+3)%5 = sigma 1 x%5 by omega] at hh
  omega

/-- For the odd exponent five, combining the two jumps modulo 64 and 5
excludes all bases below 83, with no upper bound on the other exponent. -/
theorem fifth_power_base {x y p q b : ℕ} (hs : Squarefree x) (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (pl : 11 ≤ p) (ql : 7 ≤ q) (p8 : p%8 = 3) (q4 : q%4 = 3)
    (hy : y = p^5*q^(2*b+2))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) : 83 ≤ p := by
  have data : 6 ≤ x.primeFactors.card ∧ 25 < x.minFac^2 := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · have sw : y = q^((2*b+1)+1)*p^(4+1) := hy.trans (mul_comm _ _)
      have k := (factor_data hq hp (by omega) lt (by omega) (by decide) hs sw pair).1
      have e := (least_prime_window hq hp (by omega) lt (by omega) (by decide) hs sw pair).1
      exact ⟨by omega,lt_trans ((by decide : 25 < 11^6).trans_le (Nat.pow_le_pow_left pl 6)) e⟩
    have k := (factor_data (i := 4) (j := 2*b+1) hp hq ql lt (by decide) (by omega) hs hy pair).1
    have e := (least_prime_window (i := 4) (j := 2*b+1) hp hq ql lt (by decide) (by omega) hs hy pair).1
    have t := (Nat.pow_le_pow_left ql 3).trans (Nat.pow_le_pow_right hq.pos (by omega : 3 ≤ 2*b+1+2))
    exact ⟨by omega,by omega⟩
  have ox : x%2 = 1 := by
    have oy := Nat.odd_iff.mp (show Odd (p^5*q^(2*b+2)) from
      (hp.odd_of_ne_two (by omega)).pow.mul (hq.odd_of_ne_two (by omega)).pow)
    rcases pair with h|h <;> omega
  obtain ⟨df,dg⟩ := dyadic_pair hs ox
  have d : 64 ∣ 2^x.primeFactors.card := Nat.pow_dvd_pow 2 data.1
  have nx : ¬5 ∣ x := fun h => (not_lt_of_ge
    (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) h) 2)) data.2
  by_contra! small
  obtain ⟨e,c⟩ := fifth_dyadic hp hq ne pl small p8 q4 (d.trans df) (d.trans dg) hy pair
  exact fifth_five hs nx hp hq ne ql hy e c

/-- Bounds in the order where the smaller prime has odd exponent.
The borderline power 83⁵ is handled by the centered moment estimate. -/
theorem even_large {p q a b k : ℕ} (hp : p.Prime) (pl : 11 ≤ p) (p8 : p%8 = 3)
    (ha : 2 ≤ a) (ea : a%2 = 0) (five : a = 2 → 83 ≤ p)
    (small : p^(2*a)+2 ≤ k) (moment : (p^(2*a)+sigma 1 (p^(2*a)))^2 < 4*k*p^(2*a))
    (sep : 2^k < q^2*(p^(2*a))^4) (elim : 2^k ≤ (3*(p^(2*a+1))^2)^(2*b+3))
    (cap : k < (8*Nat.log 2 (2*b+3)+18)*(2*b+3)) :
    48038846 ≤ k ∧ 2^24019371 < q ∧ 727862 ≤ 2*b+2 := by
  have boundary (u : k < 125000000) : a = 2 ∧ p = 83 := by
    have a2 : a = 2 := by
      by_contra ne
      have := (Nat.pow_le_pow_left pl 8).trans (Nat.pow_le_pow_right hp.pos (by omega : 8 ≤ 2*a))
      omega
    have lo := five a2
    have hi : p < 107 := by
      by_contra! l
      have := (Nat.pow_le_pow_left l 4).trans (Nat.pow_le_pow_right hp.pos (by omega : 4 ≤ 2*a))
      omega
    have := (show ∀ t : Fin 107, t.val.Prime → t.val%8 = 3 → 83 ≤ t.val → t.val = 83 by
      decide +kernel) ⟨p,hi⟩ hp p8 lo
    exact ⟨a2,this⟩
  have l : 48038846 ≤ k := by
    by_contra! bad
    obtain ⟨rfl,rfl⟩ := boundary (by omega)
    rw [sigma_one_apply_prime_pow hp,show (∑ i ∈ range (2*2+1), (83:ℕ)^i) = 48037081 by decide] at moment
    omega
  refine ⟨l,exponential_gap sep (by omega) l (by decide)
    (by decide : 48038846^4 ≤ 2^104) (by decide : 24019371*2+104 = 48038846),?_⟩
  by_contra! low
  have lg : Nat.log 2 (2*b+3) ≤ 19 := (Nat.log_mono_right (by omega : 2*b+3 ≤ 727862)).trans (by decide)
  have up := cap.trans_le (Nat.mul_le_mul (by omega : 8*Nat.log 2 (2*b+3)+18 ≤ 170)
    (by omega : 2*b+3 ≤ 727862))
  obtain ⟨rfl,rfl⟩ := boundary (by omega)
  have e := elim.trans (Nat.pow_le_pow_left (by decide : 3*(83^(2*2+1))^2 ≤ 2^66) _)
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at e
  omega

private lemma cube_factor {x y p q n r : ℕ} (hr : r.Prime) (lo : 5 ≤ r)
    (d : r ∣ x) (hy : y = p^n*q^2) (shift : x+12 = y ∨ y+12 = x)
    (cube : 3 ∣ n) (one : r%3 = 1) :
    144^((r-1)/3) ≡ (q^4)^((r-1)/3) [MOD r] := by
  have nd : ¬r ∣ y := by
    intro bad
    have div : r ∣ 12 := by
      rcases shift with h|h
      · rw [← h] at bad
        exact (Nat.dvd_add_iff_right d).mpr bad
      rw [← h] at d
      exact (Nat.dvd_add_iff_right bad).mpr d
    rcases hr.dvd_mul.mp (show r ∣ 3*4 from div) with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    have := Nat.le_of_dvd (by decide : 0 < 4) h; omega
  have sq : 144 ≡ y^2 [MOD r] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    obtain ⟨a,ha⟩ := d
    rcases shift with h|h
    · refine ⟨a*((x:ℤ)+24),?_⟩
      rw [← h,ha]; push_cast; ring
    refine ⟨a*((y:ℤ)-12),?_⟩
    have u : (r:ℤ)*a = y+12 := by exact_mod_cast (ha.symm.trans h.symm)
    rw [← mul_assoc,u]; ring
  obtain ⟨t,ht⟩ := cube
  have cp : (p^t).Coprime r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro bad
    apply nd
    rw [hy,ht,mul_comm 3 t,pow_mul]
    exact dvd_mul_of_dvd_left (bad.trans (dvd_pow_self _ (by decide : 3 ≠ 0))) _
  have f := Nat.ModEq.pow_card_sub_one_eq_one hr cp
  have h := sq.pow ((r-1)/3)
  rw [hy,ht,mul_comm 3 t,pow_mul,mul_pow,← pow_mul q,mul_pow,← pow_mul ((p^t)^3) 2,
    ← pow_mul (p^t),show 3*(2*((r-1)/3)) = (r-1)*2 by omega,pow_mul (p^t)] at h
  exact h.trans (by simpa only [one_pow,one_mul] using (f.pow 2).mul_right ((q^4)^((r-1)/3)))

private lemma square_ratios {x y p q a : ℕ} (hs : Squarefree x)
    (hp : p.Prime) (hq : q.Prime) (ql : 7 ≤ q) (lt : q < p) (ha : 2 ≤ a)
    (hy : y = p^(2*a+1)*q^2)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    x^2 < (q^3+1)*(x^2-x.totient*sigma 1 x) ∧
    100*q^3*(q*(x-x.totient)) ≤ (100*q^3+1)*x := by
  obtain ⟨hk,sm,_⟩ := factor_data (i := 2*a) (j := 1) hp hq ql lt (by omega) (by decide) hs hy pair
  have ox : x%2 = 1 := by
    have h := Nat.odd_iff.mp (show Odd (p^(2*a+1)*q^2) from
      (hp.odd_of_ne_two (by omega)).pow.mul (hq.odd_of_ne_two (by omega)).pow)
    rcases pair with h|h <;> omega
  have sep := (prime_separation (i := 2*a) (j := 1) hs ox hp hq lt.ne' (by omega)
    ql (by decide) hy pair).1
  have high := high_base hk (by decide : 1 ≤ 1) sm sep
  exact (ratio_data (i := 2*a) hp hq ql lt high hy pair).2

/-- If the smaller prime power is 11², an exponent divisible by three
would force the first two primes of x to lie in the same singleton. -/
theorem eleven_square {x y p a : ℕ} (hs : Squarefree x) (hp : p.Prime) (lt : 11 < p)
    (ha : 2 ≤ a) (hy : y = p^(2*a+1)*11^2)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    ¬3 ∣ 2*a+1 := by
  intro cube
  have hq : Nat.Prime 11 := by decide
  have p3 : p%3 = 1 := ((base_three (b := 0) hs hp hq lt.ne' (by omega)
    (by decide) hy pair).1).resolve_right (by decide)
  have ng : ¬3 ∣ sigma 1 x := by
    have cp := ((Nat.coprime_primes hp hq).mpr lt.ne').pow_left (2*a+1) |>.pow_right 2
    have g : sigma 1 y ≡ 1 [MOD 3] := by
      rw [hy,isMultiplicative_sigma.map_mul_of_coprime cp,sigma_one_apply_prime_pow hp,
        sigma_one_apply_prime_pow hq]
      have a' : (∑ i ∈ range (2*a+1+1), p^i) ≡ 1 [MOD 3] := by
        apply (geo_mod (show p ≡ 1 [MOD 3] from p3) _).trans
        simp [Nat.ModEq]; omega
      simpa only [mul_one] using a'.mul (by decide : (∑ i ∈ range 3, 11^i) ≡ 1 [MOD 3])
    unfold Nat.ModEq at g
    rcases pair with z|z <;> omega
  have table : ∀ r : Fin 124, r.val.Prime → 1331 < r.val^2 → r.val%3 = 1 →
      144^((r.val-1)/3) ≡ (11^4)^((r.val-1)/3) [MOD r.val] → r.val = 109 := by decide +kernel
  have single (r : ℕ) (mem : r ∈ x.primeFactors) (l : 1331 < r^2) (u : r < 124) : r = 109 := by
    have hr := Nat.prime_of_mem_primeFactors mem
    have lo : 5 ≤ r := by nlinarith
    have r3 : r%3 = 1 := by
      have n : ¬3 ∣ r := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).not.mpr (by omega)
      have : ¬3 ∣ r+1 := fun h => ng (h.trans (squarefree_dvd hs mem).2)
      omega
    exact table ⟨r,u⟩ hr l r3 (cube_factor hr lo (Nat.dvd_of_mem_primeFactors mem) hy
      (pair.imp (fun h => h.1) (fun h => h.1)) cube r3)
  obtain ⟨l,u⟩ := least_prime_window (i := 2*a) (j := 1) hp hq (by decide) lt
    (by omega) (by decide) hs hy pair
  have ne : x ≠ 1 := by rintro rfl; simp at l
  have e := single _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ne,Nat.minFac_dvd x,hs.ne_zero⟩)
    l (by omega)
  obtain ⟨d,t⟩ := square_ratios hs hp hq (by decide) lt ha hy pair
  obtain ⟨r,mem,low,high⟩ := next_factor_test hs (by decide : Nat.Prime 109) e
    (by decide : 0 < 11) (by decide : 0 < 1331) (by decide : 0 < 124) d t (by decide)
  exact low.ne (single r mem (by nlinarith) high).symm

private lemma high_three {f g : ℕ} (e : 3^5 ∣ f*g) : 27 ∣ f ∨ 27 ∣ g := by
  by_cases z : f = 0
  · exact .inl (z ▸ dvd_zero _)
  by_cases w : g = 0
  · exact .inr (w ▸ dvd_zero _)
  change 3^3 ∣ f ∨ 3^3 ∣ g
  rw [Nat.pow_dvd_iff_le_padicValNat (by decide) z,Nat.pow_dvd_iff_le_padicValNat (by decide) w]
  rw [Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.mul_ne_zero z w),padicValNat.mul z w] at e
  omega

private lemma seven_three {x p a : ℕ} (hp : p.Prime) (pl : 11 ≤ p)
    (f : x.totient = (p^(2*a+1)*7^2).totient+12) (g : sigma 1 x = sigma 1 (p^(2*a+1)*7^2)+12)
    (h : 3^5 ∣ x.totient*sigma 1 x) :
    ((2*a+1)%3 = 1 ∧ (p%9 = 2 ∨ x.totient%9 = 3)) ∨
      (3 ∣ 2*a+1 ∧ p%9 = 5 ∧ sigma 1 x%9 = 3) := by
  have tab : ∀ p a : Fin 9, ¬3 ∣ p.val →
      let f := p.val^(2*a.val)*(p.val-1)*42+12
      let g := (∑ j ∈ range (2*a.val+2), p.val^j)*57+12
      (27 ∣ f ∨ 27 ∣ g) →
        ((2*a.val+1)%3 = 1 ∧ (p.val = 2 ∨ f%9 = 3)) ∨
        (3 ∣ 2*a.val+1 ∧ p.val = 5 ∧ g%9 = 3) := by decide +kernel
  have per : ∀ p : Fin 9, ¬3 ∣ p.val →
      p.val^18 ≡ 1 [MOD 9] ∧ (∑ j ∈ range 18, p.val^j) ≡ 0 [MOD 9] := by decide +kernel
  have np := coprime_three hp (by omega)
  have n : ¬3 ∣ p%9 := by omega
  obtain ⟨_,ff,gg⟩ := prime_profile (i := 2*a) hp (Nat.mod_modEq p 9) (by omega)
    (per ⟨p%9,by omega⟩ n)
  have h7 : Nat.Prime 7 := by decide
  have cp := ((Nat.coprime_primes hp h7).mpr (by omega)).pow_left (2*a+1) |>.pow_right 2
  rw [Nat.totient_mul cp,show (7^2 : ℕ).totient = 42 by decide] at f
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,show sigma 1 (7^2) = 57 by
      rw [sigma_one_apply_prime_pow h7]; decide] at g
  have fc := ((ff.mul_right' 42).of_dvd (by decide : 27 ∣ 9*42)).add_right 12
  have gc := ((gg.mul_right' 57).of_dvd (by decide : 27 ∣ 9*57)).add_right 12
  rw [← f,show 2*a%18 = 2*(a%9) by omega,Nat.ModEq] at fc
  rw [← g,show 2*a%18 = 2*(a%9) by omega,Nat.ModEq] at gc
  have d := high_three h
  have test := tab ⟨p%9,by omega⟩ ⟨a%9,by omega⟩ n
  dsimp only at test
  have conclusion := test (by omega)
  omega

private lemma seven_cube {x p a : ℕ} (hs : Squarefree x) (hp : p.Prime) (pl : 11 ≤ p)
    (ha : 2 ≤ a) (ea : a%2 = 0) (e : p^(2*a+1)*7^2+12 = x)
    (f : x.totient = (p^(2*a+1)*7^2).totient+12) (g : sigma 1 x = sigma 1 (p^(2*a+1)*7^2)+12)
    (cube : 3 ∣ 2*a+1) (g9 : sigma 1 x%9 = 3) (least : x.minFac = 23) : False := by
  obtain ⟨d,t⟩ := square_ratios (a := a) hs hp (by decide : Nat.Prime 7)
    (by decide) (by omega) ha rfl (.inr ⟨e,f,g⟩)
  obtain ⟨r,mem,rl,ru⟩ := next_factor_test hs (by decide : Nat.Prime 23) least
    (by decide : 0 < 7) (by decide : 0 < 343) (by decide : 0 < 103) d t (by decide)
  have rp := Nat.prime_of_mem_primeFactors mem
  have r3 : r%3 = 1 := by
    have n : ¬3 ∣ r := coprime_three rp (by omega)
    by_contra bad
    have m : 23 ∈ x.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide,least ▸ Nat.minFac_dvd x,hs.ne_zero⟩
    have div : 9 ∣ sigma 1 x := by
      rw [(squarefree_products hs).2,← mul_prod_erase _ _ m]
      exact Nat.mul_dvd_mul (by decide : 3 ∣ 23+1)
        ((show 3 ∣ r+1 by omega).trans (dvd_prod_of_mem (fun j => j+1)
          (mem_erase.mpr ⟨rl.ne',mem⟩)))
    omega
  have test := cube_factor (p := p) (q := 7) rp (by omega) (Nat.dvd_of_mem_primeFactors mem) rfl
    (.inr e) cube r3
  have table : ∀ r : Fin 103, 23 < r.val → r.val.Prime → r.val%3 = 1 →
      144^((r.val-1)/3) ≡ (7^4)^((r.val-1)/3) [MOD r.val] →
        5 ∣ r.val-1 ∨ 7 ∣ r.val-1 ∨ 19 ∣ r.val+1 := by decide +kernel
  obtain ⟨n5,n7,n19⟩ := seven_avoid hp pl ea f g
  obtain ⟨df,dg⟩ := squarefree_dvd hs mem
  rcases table ⟨r,ru⟩ rl rp r3 test with h|h|h
  · exact n5 (h.trans df)
  · exact n7 (h.trans df)
  exact n19 (h.trans dg)

/-- For the 7² factor the odd exponent is 1 modulo 3, except possibly
for multiples of three with least prime 19 and base 5 modulo 9. -/
theorem seven_classes {x y p a : ℕ} (hs : Squarefree x) (ox : x%2 = 1)
    (hc : 9 ≤ x.primeFactors.card) (hp : p.Prime) (pl : 11 ≤ p) (p8 : p%8 = 3)
    (ha : 2 ≤ a) (hy : y = p^(2*a+1)*7^2)
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    (x.minFac = 19 ∧ ¬9 ∣ 2*a+1 ∧
      (((2*a+1)%3 = 1 ∧ p%9 = 2) ∨ (3 ∣ 2*a+1 ∧ p%9 = 5))) ∨
    (x.minFac = 23 ∧ ¬11 ∣ 2*a+1 ∧ (2*a+1)%3 = 1) := by
  have c := seven_progression hs ox hc hp pl p8 ha hy pair
  obtain ⟨_,ea,jump⟩ := seven_square hs ox hc hp pl p8 hy pair
  have d := (base_three (b := 0) hs hp (by decide : Nat.Prime 7) (by omega)
    (by omega) (by decide) hy pair).2
  subst y
  obtain ⟨e,f,g⟩ := pair.resolve_left (by rintro ⟨h,_⟩; omega)
  have t := seven_three hp pl f g ((Nat.pow_dvd_pow 3 (by omega : 5 ≤ x.primeFactors.card)).trans d)
  rcases c with ⟨l,n⟩|⟨l,n⟩
  · have m : 19 ∈ x.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide,l ▸ Nat.minFac_dvd x,hs.ne_zero⟩
    have := (squarefree_dvd hs m).1
    exact .inl ⟨l,n,by omega⟩
  refine .inr ⟨l,n,?_⟩
  exact (t.resolve_right fun z => seven_cube hs hp pl ha (by omega) e f g z.1 z.2.2 l).1

/- The two linear combinations have no term of size p^N. They
control factors shared by x and either shifted arithmetic function. -/
private lemma overlap_bound {p q W S h : ℤ} (ql : 7 ≤ q) (qp : q < p) (w : 1 ≤ W)
    (s : W < S) (u : S ≤ 2*W) (big : 10000*W^2 < p) (hh : |h| = 12) :
    let A := h*(p+q-1)
    let B := W*S+h*(p*(S-W)+W)
    A*B ≠ 0 ∧ |A*B| < p^3 := by
  let A := h*(p+q-1)
  let B := W*S+h*(p*(S-W)+W)
  let V := p*(S-W)+W
  have pw : 10000*W < p := by nlinarith
  have pp : 0 < p := by omega
  have sw : W*S < p := by nlinarith
  have low : p ≤ V := by unfold V; nlinarith
  have high : V ≤ 2*p*W := by unfold V; nlinarith
  have ab : |A| = 12*(p+q-1) := by
    unfold A; rw [abs_mul,hh,abs_of_pos (by omega : 0 < p+q-1)]
  have vb : |h*V| = 12*V := by rw [abs_mul,hh,abs_of_pos (by omega : 0 < V)]
  have bn : B ≠ 0 := by
    intro e
    have r : h*V = -(W*S) := by change W*S+h*V = 0 at e; omega
    rw [r,abs_neg,abs_of_pos (by nlinarith : 0 < W*S)] at vb
    omega
  have ub : |B| < 25*p*W := by
    apply (abs_add_le (W*S) (h*V)).trans_lt
    rw [vb,abs_of_pos (by nlinarith : 0 < W*S)]
    nlinarith
  refine ⟨mul_ne_zero (abs_pos.mp (show 0 < |A| by omega)) bn,?_⟩
  change |A*B| < p^3
  rw [abs_mul]
  have a : |A| ≤ 24*p := by omega
  nlinarith only [mul_le_mul a ub.le (abs_nonneg _) (by omega),
    mul_lt_mul_of_pos_right (show 600*W < p by omega) (show 0 < p^2 by positivity)]

private lemma overlap_dvd {x f g p q W S h : ℤ}
    (f₀ : p*q*f-(p-1)*(q-1)*x = h*(p+q-1))
    (g₀ : p*S*x-W*(p-1)*g = W*S+h*(p*(S-W)+W))
    (geom : S*(q-1)+1 = W*q) :
    (∀ m : ℤ, m ∣ x → m ∣ f*g → m ∣ h*(p+q-1)*(W*S+h*(p*(S-W)+W))) ∧
    (∀ m : ℤ, m ∣ x → m ∣ f → m ∣ g → m ∣ W*S+h) := by
  constructor
  · intro m mx mfg
    rw [← f₀,← g₀,mul_sub,sub_mul (p*q*f) _ (W*(p-1)*g),mul_assoc (p*q) f,show f*(W*(p-1)*g) =
      W*(p-1)*(f*g) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right mx _) _)
      (dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right mfg _) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right mx _) _))
  intro m mx mf mg
  have a : m ∣ h*(p+q-1) := f₀ ▸ dvd_sub (dvd_mul_of_dvd_right mf (p*q))
    (dvd_mul_of_dvd_right mx ((p-1)*(q-1)))
  have b : m ∣ W*S+h*(p*(S-W)+W) := g₀ ▸ dvd_sub (dvd_mul_of_dvd_right mx (p*S))
    (dvd_mul_of_dvd_right mg (W*(p-1)))
  convert! dvd_sub b (dvd_mul_of_dvd_right a (S-W)) using 1
  linear_combination h*geom

/-- The common divisor of x with the product φ(x)σ(x) is smaller
than p³. A factor shared by all three integers must already divide
Wσ(W)+h, where W is the smaller prime power and h=x−y. -/
theorem shared_factors {x y p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ql : 7 ≤ q) (qp : q < p) (hi : 1 ≤ i) (hj : 1 ≤ j) (hs : Squarefree x)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    let W := q^(j+1)
    x.gcd (x.totient*sigma 1 x) < p^3 ∧
    ((x.gcd (x.totient.gcd (sigma 1 x)) : ℕ):ℤ) ∣ (W:ℤ)*sigma 1 W + ((x:ℤ)-y) := by
  let W := q^(j+1)
  let S := sigma 1 W
  let h := (x:ℤ)-y
  obtain ⟨hk,sm,_,_,_,_,_,_,_,g,_⟩ := factor_data hp hq ql qp hi hj hs hy pair
  have ox : x%2 = 1 := by
    have := Nat.odd_iff.mp (show Odd (p^(i+1)*q^(j+1)) from
      (hp.odd_of_ne_two (by omega)).pow.mul (hq.odd_of_ne_two (by omega)).pow)
    rcases pair with a|a <;> omega
  have sep := (prime_separation hs ox hp hq qp.ne' (by omega) ql hj hy pair).1
  have big : 10000*W^2 < p := by
    apply lt_of_le_of_lt _ (high_base hk hj sm sep)
    unfold W; gcongr <;> omega
  have s : W < S := sigma_strict hq (by omega)
  have u : S ≤ 2*W := by
    have r := sigma_four_thirds hq (by omega) (j+1)
    change 3*S ≤ 4*W at r; omega
  have geom : S*(q-1)+1 = W*q := (geometric_product hq (j+1)).trans (pow_succ _ _)
  have f' : p*q*y.totient = (p-1)*(q-1)*y := by
    have cp := ((Nat.coprime_primes hp hq).mpr qp.ne').pow_left (i+1) |>.pow_right (j+1)
    rw [hy,Nat.totient_mul cp,Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq,
      pow_succ p i,pow_succ q j]
    ring
  have g' : p*S*y = W*(p-1)*sigma 1 y+W*S := by
    rw [g,hy]
    change p*S*(p^(i+1)*W) = W*(p-1)*(sigma 1 (p^(i+1))*S)+W*S
    have e := geometric_product hp (i+1)
    rw [pow_succ p (i+1)] at e
    nlinarith only [congrArg (fun n => W*S*n) e]
  have hh : |h| = 12 := by
    unfold h
    rcases pair with a|a
    · rw [show (x:ℤ)-y = -12 by omega]; decide
    rw [show (x:ℤ)-y = 12 by omega]; decide
  have a : (x.totient:ℤ) = y.totient+h := by unfold h; rcases pair with z|z <;> omega
  have b : (sigma 1 x:ℤ) = sigma 1 y+h := by unfold h; rcases pair with z|z <;> omega
  zify [hp.one_le,hq.one_le] at f' g' geom
  have f₀ : (p:ℤ)*q*x.totient-(p-1:ℤ)*(q-1:ℤ)*x = h*(p+q-1:ℤ) := by
    rw [a]; unfold h; linear_combination f'
  have g₀ : (p:ℤ)*S*x-W*(p-1:ℤ)*sigma 1 x = (W:ℤ)*S+h*(p*(S-W:ℤ)+W) := by
    rw [b]; unfold h; linear_combination g'
  obtain ⟨f₁,g₁⟩ := overlap_dvd f₀ g₀ geom
  have pos : 0 < W := pow_pos hq.pos _
  obtain ⟨ne,top⟩ := overlap_bound (by exact_mod_cast ql : (7:ℤ) ≤ q) (by exact_mod_cast qp : (q:ℤ) < p)
    (by omega : (1:ℤ) ≤ W) (by exact_mod_cast s : (W:ℤ) < S) (by exact_mod_cast u)
    (by exact_mod_cast big) hh
  let m := x.gcd (x.totient*sigma 1 x)
  have d := f₁ m (by exact_mod_cast Nat.gcd_dvd_left _ _) (by exact_mod_cast Nat.gcd_dvd_right _ _)
  constructor
  · exact_mod_cast (Int.le_abs_of_dvd ne d).trans_lt top
  apply g₁
  · exact_mod_cast Nat.gcd_dvd_left _ _
  · exact_mod_cast (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  exact_mod_cast (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

private lemma triple_count {x y W S q : ℕ} (ql : 7 ≤ q) (low : W*q < x.minFac^2)
    (wl : 7 ≤ W) (ws : W ≤ S) (sw : S ≤ 2*W)
    (hh : x+12 = y ∨ y+12 = x) (hs : Squarefree x)
    (d : ((x.gcd (x.totient.gcd (sigma 1 x)) : ℕ):ℤ) ∣ (W:ℤ)*S+((x:ℤ)-y)) :
    (x.gcd (x.totient.gcd (sigma 1 x))).primeFactors.card ≤ 3 := by
  let m := x.gcd (x.totient.gcd (sigma 1 x))
  have mx : m ∣ x := Nat.gcd_dvd_left _ _
  have a : 12 < W*S := by nlinarith
  have b : W*S+12 < (W*q)^2 := by
    nlinarith only [Nat.pow_le_pow_left (Nat.mul_le_mul_left W ql) 2,
      Nat.mul_le_mul_left W sw,Nat.pow_le_pow_left wl 2]
  have h : (m:ℤ) ≤ (W:ℤ)*S+((x:ℤ)-y) := by
    zify at a; exact Int.le_of_dvd (by omega) d
  have up : m < (W*q)^2 := by zify at b ⊢; omega
  have minp : x.minFac^m.primeFactors.card ≤ m := by
    have u (r : ℕ) (hr : r ∈ m.primeFactors) : x.minFac ≤ r :=
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hr).two_le
        ((Nat.dvd_of_mem_primeFactors hr).trans mx)
    have v : (∏ _r ∈ m.primeFactors, x.minFac) ≤ ∏ r ∈ m.primeFactors, r := prod_le_prod' u
    rwa [prod_const,Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd mx)] at v
  by_contra! big
  have e := (Nat.pow_le_pow_right (Nat.minFac_pos x) (show 4 ≤ m.primeFactors.card from big)).trans minp
  have u := Nat.pow_le_pow_left low.le 2
  rw [← pow_mul] at u
  exact (up.trans_le (u.trans e)).false

/-- Let d be the product of primes of x that divide φ(x) or σ(x).
All other primes r of x avoid both divisibilities, so no prime of x
is ±1 modulo r. The number of these r grows with the large exponent.
At most three primes of x can divide both functions. -/
theorem unshared_primes {x y p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ql : 7 ≤ q) (qp : q < p) (hn : 513 ≤ i+1) (hj : 1 ≤ j) (hs : Squarefree x)
    (hy : y = p^(i+1)*q^(j+1))
    (pair : (x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
      (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) :
    let d := x.gcd (x.totient*sigma 1 x)
    let w := (x.primeFactors \ d.primeFactors).card
    d^171 < x ∧ (i+1)*2^w ≤ 10*3^w ∧ 10 ≤ w ∧
      (x.gcd (x.totient.gcd (sigma 1 x))).primeFactors.card ≤ 3 := by
  let d := x.gcd (x.totient*sigma 1 x)
  let r := x.primeFactors \ d.primeFactors
  have dx : d ∣ x := Nat.gcd_dvd_left _ _
  obtain ⟨bd,div⟩ := shared_factors hp hq ql qp (by omega) hj hs hy pair
  obtain ⟨hk,sm,_⟩ := factor_data hp hq ql qp (by omega) hj hs hy pair
  have ox : x%2 = 1 := by
    have := Nat.odd_iff.mp (show Odd (p^(i+1)*q^(j+1)) from
      (hp.odd_of_ne_two (by omega)).pow.mul (hq.odd_of_ne_two (by omega)).pow)
    rcases pair with a|a <;> omega
  have sep := (prime_separation hs ox hp hq qp.ne' (by omega) ql hj hy pair).1
  have pl := (lower_gap (exponential_gap sep sm.le hk (by decide)
    (by decide : 513^4 ≤ 2^37) (by decide : 238*2+37 = 513)) (by decide)).1
  have pk := gap_square_size pl sm sep
  have eq : d*(∏ t ∈ r, t) = x := by
    have e := (prod_sdiff (Nat.primeFactors_mono dx hs.ne_zero) (f := id)).trans
      (Nat.prod_primeFactors_of_squarefree hs)
    simpa only [id_eq,Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd dx),mul_comm,r] using e
  have grow := tangent_growth (Nat.pos_of_ne_zero hs.ne_zero) (pow_pos hp.pos 7)
    (tangent_bound hs rfl (by omega) hp hq pk ql hj sm hy pair) r
    (fun _ h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1) d eq
  have ax : p^(i+1) ≤ x := by
    have h := Nat.mul_le_mul_left (p^(i+1)) (ql.trans (Nat.le_self_pow (by omega : j+1 ≠ 0) q))
    rw [← hy] at h
    have := pl.trans (Nat.le_self_pow (by omega : i+1 ≠ 0) p)
    rcases pair with a|a <;> omega
  have cap := ((Nat.pow_le_pow_left ax _).trans grow).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ bd.le) _)
  rw [← pow_mul,← pow_add,← pow_mul,Nat.pow_le_pow_iff_right hp.one_lt] at cap
  have low : d^171 < x := by
    have f := Nat.pow_lt_pow_left bd (by decide : 171 ≠ 0)
    have rise (m : ℕ) (hm : 3*m ≤ i+1) : (p^3)^m ≤ p^(i+1) :=
      (pow_mul p 3 m).symm.le.trans (Nat.pow_le_pow_right hp.pos hm)
    exact (f.trans_le (rise 171 hn)).trans_le ax
  refine ⟨low,cap,?_,?_⟩
  · change 10 ≤ r.card
    by_contra! h
    have t := (Nat.mul_le_mul_right _ hn).trans cap
    exact (show ∀ n : Fin 10, ¬513*2^n.val ≤ 10*3^n.val by decide +kernel) ⟨_,h⟩ t
  have l := (least_prime_window hp hq ql qp (by omega) hj hs hy pair).1
  rw [pow_succ q (j+1)] at l
  have w := ql.trans (Nat.le_self_pow (by omega : j+1 ≠ 0) q)
  have s := sigma_strict hq (by omega : 1 ≤ j+1)
  have u := sigma_four_thirds hq (by omega) (j+1)
  exact triple_count ql l w s.le (by omega) (pair.imp (fun a => a.1) (fun a => a.1)) hs div

/-- The smaller prime q has even exponent. -/
def H1 : Prop := ∀ k p q a b : ℕ, p.Prime → q.Prime → 7 ≤ q → p%8 = 3 → q%4 = 3 →
  2 ≤ a → a%2 = 0 →
  let v := q^(2*b+1)
  let y := p^(2*a+1)*q^(2*b+2)
  ∀ x : ℕ, Squarefree x → x.primeFactors.card = k → x%8 = 7 →
  (859 ≤ k ∧ 2^410 < p ∧ 2*k^2 ≤ p ∧ v+2 ≤ k ∧
    (v+sigma 1 v)^2 < 4*k*v ∧ 2^k < p^2*v^4 ∧
    2^k ≤ (3*(q^(2*b+2))^2)^(2*a+2) ∧ 513 ≤ 2*a+1 ∧
    k < (8*Nat.log 2 (2*a+2)+18)*(2*a+2) ∧
    27*(2*a+1)*2^k ≤ 64*3^k ∧ x^(2^k) ≤ k^(64*3^k) ∧
    (p%3 = 1 ∨ q%3 = 1) ∧ q^(2*b+3) < x.minFac^2 ∧ x.minFac < q^(2*b+2) ∧
    (let d := x.gcd (x.totient*sigma 1 x)
     let w := (x.primeFactors \ d.primeFactors).card
     d^171 < x ∧ (2*a+1)*2^w ≤ 10*3^w ∧ 10 ≤ w ∧
       (x.gcd (x.totient.gcd (sigma 1 x))).primeFactors.card ≤ 3) ∧
    (v ≤ 856 → 5*2^501 ≤ 2*a) ∧
    (b = 0 → q = 11 → ¬3 ∣ 2*a+1) ∧
    (b = 0 → q = 7 → p%256 = 147 ∧ 64 ∣ a ∧ y+12 = x ∧
      ((x.minFac = 19 ∧ ¬9 ∣ 2*a+1 ∧
        (((2*a+1)%3 = 1 ∧ p%9 = 2) ∨ (3 ∣ 2*a+1 ∧ p%9 = 5))) ∨
      (x.minFac = 23 ∧ ¬11 ∣ 2*a+1 ∧ (2*a+1)%3 = 1)))) →
  ((x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
    (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) → False

/-- The smaller prime p has odd exponent. -/
def H2 : Prop := ∀ k p q a b : ℕ, p.Prime → q.Prime → 11 ≤ p → p%8 = 3 → q%4 = 3 →
  2 ≤ a → a%2 = 0 →
  let u := p^(2*a)
  let y := p^(2*a+1)*q^(2*b+2)
  ∀ x : ℕ, Squarefree x → x.primeFactors.card = k → x%8 = 7 →
  (48038846 ≤ k ∧ 2^24019371 < q ∧ 2*k^2 ≤ q ∧ u+2 ≤ k ∧
    (u+sigma 1 u)^2 < 4*k*u ∧ 2^k < q^2*u^4 ∧
    2^k ≤ (3*(p^(2*a+1))^2)^(2*b+3) ∧ 727862 ≤ 2*b+2 ∧
    k < (8*Nat.log 2 (2*b+3)+18)*(2*b+3) ∧
    27*(2*b+2)*2^k ≤ 64*3^k ∧ x^(2^k) ≤ k^(64*3^k) ∧
    (p%3 = 1 ∨ q%3 = 1) ∧ p^(2*a+2) < x.minFac^2 ∧ x.minFac < p^(2*a+1) ∧
    (let d := x.gcd (x.totient*sigma 1 x)
     let w := (x.primeFactors \ d.primeFactors).card
     d^171 < x ∧ (2*b+2)*2^w ≤ 10*3^w ∧ 10 ≤ w ∧
       (x.gcd (x.totient.gcd (sigma 1 x))).primeFactors.card ≤ 3) ∧
    (a = 2 → 83 ≤ p)) →
  ((x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
    (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) → False

theorem main : H1 → H2 → OMA.R_oeis_a056777_R1_H2_R1_H2_R1.H2 := by
  intro evenCase oddCase x p q a b hs hc ox hp hq hne hp11 hq7 hp8 hq4 ha ea _ _
  dsimp only
  intro pair
  have tri := (base_three (a := a) (b := b) hs hp hq hne (by omega) hq7 rfl pair).1
  rcases two_sided (p := p) (q := q) (a := a) (b := b) hs (by omega) hc hp hq hne
    hp11 hq7 hp8 hq4 ha rfl pair with h|h
  · obtain ⟨k,l,pk,sm,m,s,e,n,c,w,z,huge,seven⟩ := h
    have qp : q < p := by
      have small := Nat.le_self_pow (by omega : 2*b+1 ≠ 0) q
      have := Nat.le_self_pow (by decide : 2 ≠ 0) x.primeFactors.card
      omega
    obtain ⟨low,high⟩ := least_prime_window (i := 2*a) (j := 2*b+1) hp hq hq7 qp
      (by omega) (by omega) hs rfl pair
    have dv := unshared_primes (i := 2*a) (j := 2*b+1) hp hq hq7 qp n (by omega) hs rfl pair
    refine evenCase _ p q a b hp hq hq7 hp8 hq4 ha ea x hs rfl ox
      ⟨k,l,pk,sm,m,s,e,n,c,w,z,tri,low,high,dv,huge,?_,?_⟩ pair
    · rintro rfl rfl
      exact eleven_square (a := a) hs hp qp ha rfl pair
    rintro rfl rfl
    obtain ⟨pl,d,dir⟩ := seven rfl rfl
    exact ⟨pl,d,dir,seven_classes (a := a) hs (by omega) (by omega) hp hp11 hp8 ha rfl pair⟩
  obtain ⟨k,_,pk,sm,m,s,e,_,c,w,z⟩ := h
  have pq : p < q := by
    have small := Nat.le_self_pow (by omega : 2*a ≠ 0) p
    have := Nat.le_self_pow (by decide : 2 ≠ 0) x.primeFactors.card
    omega
  have sw : p^(2*a+1)*q^(2*b+2) = q^(2*b+1+1)*p^(2*a+1) := mul_comm _ _
  obtain ⟨low,high⟩ := least_prime_window hq hp (by omega) pq (by omega) (by omega) hs sw pair
  have five : a = 2 → 83 ≤ p := by
    rintro rfl
    exact fifth_power_base (b := b) hs hp hq hne hp11 hq7 hp8 hq4 rfl pair
  obtain ⟨k',l,n⟩ := even_large hp hp11 hp8 ha ea five sm m s e c
  have dv := unshared_primes hq hp (by omega) pq (by omega) (by omega) hs sw pair
  exact oddCase _ p q a b hp hq hp11 hp8 hq4 ha ea x hs rfl ox
    ⟨k',l,pk,sm,m,s,e,n,c,w,z,tri,low,high,dv,five⟩ pair

end OMA.R_oeis_a056777_R1_H2_R1_H2_R1_H2_R1
