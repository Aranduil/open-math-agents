import OMAReductions.R_oeis_a338790_R1_H2_R1
import Mathlib

-- Reduction oeis-a338790.R1.H2.R1.H1.R2 of step oeis-a338790.R1.H2.R1.H1
-- Credit: @kumagi
-- Path criterion in the spirit of T. Yamada, arXiv:1906.10001, Theorem 1.2(iii).
-- Cut and surplus argument adapted from @vavo's A338790 notes #2520768, #2520942.
-- Here 4 divides n. We keep the entire factor at 2 outside the odd graph.

namespace OMA.R_oeis_a338790_R1_H2_R1_H1_R2

open Finset ArithmeticFunction OMA.S_oeis_a338790 OMA.R_oeis_a338790_R1_H2_R1
open scoped ArithmeticFunction.sigma

/-- Rule out a return through at least two odd square vertices. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 4 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ^ 4 ∣ n) →
    let E := fun (x y : ℕ) => x ∈ n.primeFactors ∧ x ≠ 2 ∧ n.factorization x = 2 ∧
      y ∈ n.primeFactors ∧ y ∣ x^2+x+1
    ∀ p ∈ n.primeFactors, n.factorization p = 1 →
    p % 3 = 1 → ∀ z t u : ℕ, z ∣ p+1 → E z t → E t u → (u = p ∨ E u p ∨ ∃ v, E u v ∧ E v p) → rad n ^ 2 ≠ σ 1 n

/-- Rule out transfer between different linear primes, including a direct edge. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 4 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ^ 4 ∣ n) →
    let E := fun (x y : ℕ) => x ∈ n.primeFactors ∧ x ≠ 2 ∧ n.factorization x = 2 ∧
      y ∈ n.primeFactors ∧ y ∣ x^2+x+1
    ∀ p ∈ n.primeFactors, n.factorization p = 1 →
    ∀ q ∈ n.primeFactors, n.factorization q = 1 → p ≠ q → p % 4 = 1 → q % 4 = 1 →
    ∀ z : ℕ, z ∣ p+1 → (z = q ∨ E z q ∨
      ∃ t u, E z t ∧ E t u ∧ (u = q ∨ E u q ∨ ∃ v, E u v ∧ E v q)) → rad n ^ 2 ≠ σ 1 n

/-- P is the product of linear primes, H the product of odd heavy primes,
    W and R partition the odd square primes. U and V are the divisor-sum
    products for P and R. M includes the entire component at 2. -/
lemma cut_bounds {P W H R U V M T : ℕ}
    (hh : 0 < H) (hp : 0 < P) (hw : 0 < W) (hr : 0 < R)
    (hu : P ≤ U) (hv : R^2 ≤ V) (hm : 7 * H^4 ≤ M) (ht : W^2 ≤ T)
    (e : M*T*(U*V) = 4*H^2*R^2*(P*W)^2)
    (hc : (P*W).Coprime (U*V)) :
    M*T ≤ 16*H^4*W^2 ∧ M ≤ 16*H^4 ∧ 7*H^2 ≤ 4*P ∧
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2 ∧ M*T = c*(P*W)^2 := by
  have hd : (P*W)^2 ∣ M*T := by
    apply (hc.pow_left 2).dvd_of_dvd_mul_right
    rw [e]; exact dvd_mul_left _ _
  obtain ⟨c, he⟩ := hd
  rw [he] at e
  have cp : 0 < c := by
    by_contra! h
    have mt := Nat.mul_le_mul hm ht
    rw [show c = 0 by omega, mul_zero] at he
    have : 0 < 7 * H^4 * W^2 := by positivity
    omega
  have he' : c*(U*V) = 4*H^2*R^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (P*W)^2 by positivity)
    rw [← mul_assoc, e, mul_comm]
  have ub : c * P ≤ 4 * H^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < R^2 by positivity)
    rw [mul_assoc, ← he']
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hv)
  have lb : 7 * H^4 ≤ c * P^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < W^2 by positivity)
    rw [mul_assoc c, ← mul_pow, mul_comm c, ← he]
    exact Nat.mul_le_mul hm ht
  have cc : c * (c * P^2) ≤ 16 * H^4 := by
    convert Nat.pow_le_pow_left ub 2 using 1 <;> ring
  have c2 : c ≤ 2 := by
    have h : 7 * c ≤ 16 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < H^4 by positivity)
      rw [show 7 * c * H^4 = c * (7 * H^4) by ring]
      exact (Nat.mul_le_mul_left _ lb).trans cc
    omega
  have mt : M*T ≤ 16*H^4*W^2 := by
    rw [he, mul_pow, mul_right_comm (P^2), mul_comm (P^2) c]
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ cp).trans cc)
  refine ⟨mt, Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left M ht).trans mt)
    (by positivity : 0 < W^2), ?_, c, cp, c2, he.trans (mul_comm _ _)⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < H^2 by positivity)
  rw [show 7*H^2*H^2 = 7*H^4 by ring, show 4*P*H^2 = 4*H^2*P by ring]
  exact lb.trans (by rw [sq P, ← mul_assoc]; exact Nat.mul_le_mul_right _ ub)

lemma sig_ge {m : ℕ} (hm : 0 < m) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m hm.ne')

lemma lin_eval {p e : ℕ} (hp : p.Prime) (he : e = 1) : σ 1 (p^e) = p+1 := by
  rw [he, sigma_one_apply_prime_pow hp]
  simp [sum_range_succ, add_comm]

lemma sq_eval {p e : ℕ} (hp : p.Prime) (he : e = 2) : σ 1 (p^e) = p^2+p+1 := by
  rw [he, sigma_one_apply_prime_pow hp]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
  ring

lemma odd_linear {n p : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (hp : p.Prime)
    (he : n.factorization p = 1) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | h
  · have := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp
      (show 2^2 ∣ n from h4)
    omega
  · exact h

lemma no_odd_cube {n p q : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (eq : rad n ^ 2 = σ 1 n)
    (hp : p ∈ n.primeFactors) (ep : n.factorization p = 1)
    (hq : q ∈ n.primeFactors) (hodd : q ≠ 2) (eq3 : n.factorization q = 3) :
    False := by
  obtain ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq
  have op := odd_linear hn h4 pp ep
  have oq := pq.eq_two_or_odd.resolve_left hodd
  have h2 : 2 ∣ σ 1 (p ^ n.factorization p) := by rw [lin_eval pp ep]; omega
  have hc : 4 ∣ σ 1 (q ^ n.factorization q) := by
    rw [eq3, sigma_one_apply_prime_pow pq]
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
    rw [show 1 + q + q^2 + q^3 = (q+1)*(q^2+1) by ring]
    have ho2 : Odd (q^2) := (Nat.odd_iff.mpr oq).pow
    have := Nat.odd_iff.mp ho2
    exact mul_dvd_mul (by omega : 2 ∣ q+1) (by omega : 2 ∣ q^2+1)
  apply no_prime_cube (squarefree_prime_product n) Nat.prime_two
  change 2^3 ∣ rad n ^ 2
  rw [eq]
  exact (mul_dvd_mul h2 hc).trans (two_components hn.ne' pp pq dp dq (by
    intro h; subst q; omega))

lemma eight_block {n p : ℕ} (hn : 0 < n) (eq : rad n ^ 2 = σ 1 n)
    (hp : p ∈ n.primeFactors) (ep : n.factorization p = 1)
    (h8 : 8 ∣ p+1) : False := by
  obtain ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
  apply no_prime_cube (squarefree_prime_product n) Nat.prime_two
  change 2^3 ∣ rad n ^ 2
  rw [eq]
  apply dvd_trans _ (component_divides hn.ne' pp dp)
  rwa [lin_eval pp ep]

lemma four_block {n p q : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (eq : rad n ^ 2 = σ 1 n)
    (hp : p ∈ n.primeFactors) (ep : n.factorization p = 1)
    (hq : q ∈ n.primeFactors) (eq1 : n.factorization q = 1)
    (hdiv : 4 ∣ p+1) : p = q := by
  by_contra hne
  obtain ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq
  have oq := odd_linear hn h4 pq eq1
  apply no_prime_cube (squarefree_prime_product n) Nat.prime_two
  change 2^3 ∣ rad n ^ 2
  rw [eq]
  apply dvd_trans _ (two_components hn.ne' pp pq dp dq hne)
  rw [lin_eval pp ep, lin_eval pq eq1]
  exact mul_dvd_mul hdiv (by omega : 2 ∣ q+1)

/-- An odd prime supplied to the cut must lie in the cut, since c ≤ 2. -/
lemma force_mem {A W : Finset ℕ} {m c : ℕ}
    (ha : ∀ i ∈ A, Nat.Prime i) (hw : ∀ i ∈ W, Nat.Prime i)
    (hc : 1 ≤ c) (hc' : c ≤ 2)
    (eq : m = c * ((∏ i ∈ A, i) * ∏ i ∈ W, i)^2)
    (q : ℕ) (hp : q.Prime) (h3 : 3 ≤ q) (hd : q ∣ m) : q ∈ A ∨ q ∈ W := by
  rw [eq] at hd
  have hnc : ¬ q ∣ c := fun h => by have := Nat.le_of_dvd hc h; omega
  rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left hnc)) with l | r
  · obtain ⟨i, hi, h⟩ := (hp.prime.dvd_finsetProd_iff _).mp l
    exact Or.inl (((Nat.prime_dvd_prime_iff_eq hp (ha i hi)).mp h).symm ▸ hi)
  · obtain ⟨i, hi, h⟩ := (hp.prime.dvd_finsetProd_iff _).mp r
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hp (hw i hi)).mp h).symm ▸ hi)

lemma small_chain {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (eq : rad n ^ 2 = σ 1 n)
    (A W : Finset ℕ)
    (ha : ∀ i ∈ A, i ∈ n.primeFactors ∧ n.factorization i = 1)
    (hw : ∀ i ∈ W, i ∈ n.primeFactors ∧ n.factorization i = 2)
    (h3 : 3 ∉ A)
    (nextQ : ∀ x ∈ W, ∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ x^2+x+1 → q ∈ A ∨ q ∈ W)
    (h7 : 7 ∈ A ∨ 7 ∈ W) : False := by
  have force8 : ∀ i, 8 ∣ i+1 → i ∈ A ∨ i ∈ W → i ∈ W := by
    intro i hi h
    exact h.resolve_left fun h' => eight_block hn eq (ha i h').1 (ha i h').2 hi
  have only : ∀ i, i ∈ A → 4 ∣ i+1 → ∀ j ∈ A, i = j :=
    fun i hi h j hj => four_block hn h4 eq (ha i hi).1 (ha i hi).2 (ha j hj).1 (ha j hj).2 h
  have trip : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, i ≠ j → i ≠ k → j ≠ k →
      3 ∣ i^2+i+1 → 3 ∣ j^2+j+1 → 3 ∣ k^2+k+1 → False := by
    intro i hi j hj k hk
    obtain ⟨pi, di, _⟩ := Nat.mem_primeFactors.mp (hw i hi).1
    obtain ⟨pj, dj, _⟩ := Nat.mem_primeFactors.mp (hw j hj).1
    obtain ⟨pk, dk, _⟩ := Nat.mem_primeFactors.mp (hw k hk).1
    intro ij ik jk
    exact triple_square_false hn.ne' (squarefree_prime_product n) eq.symm pi pj pk di dj dk
      ij ik jk (hw i hi).2 (hw j hj).2 (hw k hk).2
  have w7 := force8 7 (by decide) h7
  have w3 := (nextQ 7 w7 3 (by norm_num) (by decide) (by decide)).resolve_left h3
  rcases nextQ 7 w7 19 (by norm_num) (by decide) (by decide) with a19 | w19
  · have f := only 19 a19 (by decide)
    have w13 := (nextQ 3 w3 13 (by norm_num) (by decide) (by decide)).resolve_left
      (fun h => (by decide : 19 ≠ 13) (f 13 h))
    have w61 := (nextQ 13 w13 61 (by norm_num) (by decide) (by decide)).resolve_left
      (fun h => (by decide : 19 ≠ 61) (f 61 h))
    exact trip 7 w7 13 w13 61 w61 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · have w127 := force8 127 (by decide)
      (nextQ 19 w19 127 (by norm_num) (by decide) (by decide))
    exact trip 7 w7 19 w19 127 w127 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

lemma growth {n : ℕ} (S : Finset ℕ) (e : ℕ)
    (h : ∀ p ∈ S, p ∈ n.primeFactors ∧ e ≤ n.factorization p) :
    (∏ p ∈ S, p)^e ≤ ∏ p ∈ S, σ 1 (p ^ n.factorization p) := by
  rw [← prod_pow]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro p hp
  have pp := (Nat.prime_of_mem_primeFactors (h p hp).1).pos
  exact (Nat.pow_le_pow_right pp (h p hp).2).trans (sig_ge (pow_pos pp _))

lemma two_small {e : ℕ} (he : 2 ≤ e) :
    7 ≤ σ 1 (2 ^ e) ∧ (σ 1 (2 ^ e) ≤ 16 → e = 2 ∨ e = 3) := by
  by_cases h : 5 ≤ e
  · have hl : 32 ≤ σ 1 (2 ^ e) :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (sig_ge (by positivity))
    omega
  have : e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases this with rfl | rfl | rfl <;>
    rw [sigma_one_apply_prime_pow Nat.prime_two] <;> norm_num [sum_range_succ]

/-- A cut that receives no contributions from linear primes or the
    excluded square primes would absorb the full square of P W. -/
lemma impossible_cut {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (eq : rad n ^ 2 = σ 1 n)
    (A W : Finset ℕ)
    (ha : ∀ i ∈ A, i ∈ n.primeFactors ∧ n.factorization i = 1)
    (hw : ∀ i ∈ W, i ∈ n.primeFactors ∧ n.factorization i = 2)
    (H B R V : ℕ) (hh : 0 < H) (hb : H ^ 4 ≤ B) (hr : 0 < R) (hv : R^2 ≤ V)
    (heavy : n.factorization 2 ≤ 3 → 3 ≤ H)
    (he : σ 1 (2 ^ n.factorization 2) * B * (∏ i ∈ W, σ 1 (i ^ n.factorization i)) *
      ((∏ i ∈ A, σ 1 (i ^ n.factorization i)) * V) =
      4 * H^2 * R^2 * ((∏ i ∈ A, i) * ∏ i ∈ W, i)^2)
    (hc : ((∏ i ∈ A, i) * ∏ i ∈ W, i).Coprime
      ((∏ i ∈ A, σ 1 (i ^ n.factorization i)) * V)) : False := by
  have ap := fun i hi => Nat.prime_of_mem_primeFactors (ha i hi).1
  have wp := fun i hi => Nat.prime_of_mem_primeFactors (hw i hi).1
  have hp := prod_pos (s := A) (f := fun i => i) (fun i hi => (ap i hi).pos)
  have hwp := prod_pos (s := W) (f := fun i => i) (fun i hi => (wp i hi).pos)
  have hu := growth (n := n) A 1 (fun i hi => ⟨(ha i hi).1, (ha i hi).2.ge⟩)
  rw [pow_one] at hu
  have ht := growth (n := n) W 2 (fun i hi => ⟨(hw i hi).1, (hw i hi).2.ge⟩)
  have he2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp
    (show 2^2 ∣ n from h4)
  obtain ⟨h7, hall⟩ := two_small he2
  obtain ⟨hmt, hm, hlow, c, hc1, hc2, hc3⟩ :=
    cut_bounds hh hp hwp hr hu hv (Nat.mul_le_mul h7 hb) ht he hc
  have h16 : σ 1 (2 ^ n.factorization 2) ≤ 16 :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hb).trans hm) (by positivity)
  have split2 := hall h16
  have hH := heavy (by omega)
  have hn3 : 3 ∉ A := by
    intro h3
    have heq : A = {3} := by
      ext i
      rw [mem_singleton]
      exact ⟨fun hi => (four_block hn h4 eq (ha 3 h3).1 (ha 3 h3).2
        (ha i hi).1 (ha i hi).2 (by decide)).symm, fun hi => hi.symm ▸ h3⟩
    rw [heq, prod_singleton] at hlow
    nlinarith
  have force := force_mem ap wp hc1 hc2 hc3
  have nextQ : ∀ x ∈ W, ∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ x^2+x+1 → q ∈ A ∨ q ∈ W := by
    intro x hx q pq hq hd
    apply force q pq hq
    apply dvd_mul_of_dvd_right
    rw [← sq_eval (wp x hx) (hw x hx).2] at hd
    exact hd.trans (Finset.dvd_prod_of_mem (fun i => σ 1 (i ^ n.factorization i)) hx)
  rcases split2 with h | h
  · apply small_chain hn h4 eq A W ha hw hn3 nextQ
    apply force 7 (by norm_num) (by decide)
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    rw [h]
    rw [sigma_one_apply_prime_pow Nat.prime_two]; norm_num [sum_range_succ]
  · have h15 : σ 1 (2 ^ n.factorization 2) = 15 := by
      rw [h]
      rw [sigma_one_apply_prime_pow Nat.prime_two]; norm_num [sum_range_succ]
    rw [h15] at hmt
    have w3 : 3 ∈ W := by
      apply Or.resolve_left (force 3 Nat.prime_three (by decide) _) hn3
      rw [h15]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    let J := W.erase 3
    let Z := ∏ i ∈ J, i
    have hz : 0 < Z := prod_pos fun i hi => (wp i (mem_of_mem_erase hi)).pos
    have ht' : Z^2 ≤ ∏ i ∈ J, σ 1 (i ^ n.factorization i) :=
      growth J 2 (fun i hi => ⟨(hw i (mem_of_mem_erase hi)).1,
        (hw i (mem_of_mem_erase hi)).2.ge⟩)
    have h13 : σ 1 (3 ^ n.factorization 3) = 13 :=
      (sq_eval Nat.prime_three (hw 3 w3).2).trans (by decide)
    rw [← mul_prod_erase _ _ w3, ← mul_prod_erase W (fun i => i) w3, h13] at hmt
    change 15 * B * (13 * (∏ i ∈ J, σ 1 (i ^ n.factorization i))) ≤
      16 * H^4 * (3 * Z)^2 at hmt
    have hlt : 16 * H^4 * (3 * Z)^2 < 15 * H^4 * (13 * Z^2) := by
      have hpos : 0 < H^4 * Z^2 := by positivity
      nlinarith only [hpos]
    exact (not_le_of_gt hlt) ((Nat.mul_le_mul (Nat.mul_le_mul_left 15 hb)
      (Nat.mul_le_mul_left 13 ht')).trans hmt)

/-- A positive path starts with a divisor of p+1. Each further vertex
    before the endpoint has exponent exactly two and is odd. -/
theorem linear_path {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hlin : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n)
    (hpow : ∃ q : ℕ, q.Prime ∧ q ^ 4 ∣ n)
    (eq : rad n ^ 2 = σ 1 n) :
    let E := fun (x y : ℕ) => x ∈ n.primeFactors ∧ x ≠ 2 ∧ n.factorization x = 2 ∧
      y ∈ n.primeFactors ∧ y ∣ x^2+x+1
    ∃ p ∈ n.primeFactors, n.factorization p = 1 ∧
    ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧
    ∃ z : ℕ, z ∣ p+1 ∧ Relation.ReflTransGen E z q := by
  classical
  intro E
  by_contra no
  have mem2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 4) h4, hn.ne'⟩
  let S := n.primeFactors.erase 2
  let A := S.filter (fun p => n.factorization p = 1)
  let D := S.filter (fun p => ¬n.factorization p = 1)
  let T := D.filter (fun p => n.factorization p = 2)
  let G := D.filter (fun p => ¬n.factorization p = 2)
  let path := fun x => ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧
    Relation.ReflTransGen E x q
  let W := T.filter path
  let R := T.filter (fun x => ¬path x)
  let F := fun i : ℕ => σ 1 (i ^ n.factorization i)
  have hs : ∀ i ∈ S, i ∈ n.primeFactors ∧ i ≠ 2 := by
    intro i hi
    exact ⟨mem_of_mem_erase hi, (mem_erase.mp hi).1⟩
  have ha : ∀ i ∈ A, i ∈ n.primeFactors ∧ n.factorization i = 1 :=
    fun i hi => ⟨(hs i (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have ht : ∀ i ∈ T, (i ∈ n.primeFactors ∧ i ≠ 2) ∧ n.factorization i = 2 :=
    fun i hi => ⟨hs i (mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have hw : ∀ i ∈ W, i ∈ n.primeFactors ∧ n.factorization i = 2 :=
    fun i hi => ⟨(ht i (mem_filter.mp hi).1).1.1, (ht i (mem_filter.mp hi).1).2⟩
  obtain ⟨l, pl, dl, nl⟩ := hlin
  have el : n.factorization l = 1 := by
    have := pl.factorization_pos_of_dvd hn.ne' dl
    rw [pl.pow_dvd_iff_le_factorization hn.ne'] at nl
    omega
  have hg : ∀ i ∈ G, i ∈ n.primeFactors ∧ 4 ≤ n.factorization i := by
    intro i hi
    obtain ⟨hd, h2⟩ := mem_filter.mp hi
    obtain ⟨hi', h1⟩ := mem_filter.mp hd
    obtain ⟨hm, hne⟩ := hs i hi'
    obtain ⟨pi, di, _⟩ := Nat.mem_primeFactors.mp hm
    have hpos := pi.factorization_pos_of_dvd hn.ne' di
    have h3 : n.factorization i ≠ 3 := no_odd_cube hn h4 eq (Nat.mem_primeFactors.mpr ⟨pl,dl,hn.ne'⟩) el hm hne
    refine ⟨hm, ?_⟩
    change n.factorization i ≠ 1 at h1
    change n.factorization i ≠ 2 at h2
    exact (show ∀ k : ℕ, 0 < k → k ≠ 1 → k ≠ 2 → k ≠ 3 → 4 ≤ k by omega)
      _ hpos h1 h2 h3
  have split : ∀ f : ℕ → ℕ, (∏ i ∈ n.primeFactors, f i) =
      f 2 * ((∏ i ∈ A, f i) * (((∏ i ∈ W, f i) * ∏ i ∈ R, f i) * ∏ i ∈ G, f i)) := by
    intro f
    have s1 : (∏ i ∈ A, f i) * (∏ i ∈ D, f i) = ∏ i ∈ S, f i :=
      prod_filter_mul_prod_filter_not S _ f
    have s2 : (∏ i ∈ T, f i) * (∏ i ∈ G, f i) = ∏ i ∈ D, f i :=
      prod_filter_mul_prod_filter_not D _ f
    have s3 : (∏ i ∈ W, f i) * (∏ i ∈ R, f i) = ∏ i ∈ T, f i :=
      prod_filter_mul_prod_filter_not T _ f
    rw [s3, s2, s1]
    exact (mul_prod_erase _ f mem2).symm
  have heavy : n.factorization 2 ≤ 3 → 3 ≤ ∏ i ∈ G, i := by
    intro hh
    obtain ⟨q, pq, dq⟩ := hpow
    have hq := (pq.pow_dvd_iff_le_factorization hn.ne').mp dq
    have ne : q ≠ 2 := by intro h; subst q; omega
    have hmem := Nat.mem_primeFactors.mpr
      ⟨pq, dvd_trans (dvd_pow_self q (by decide : 4 ≠ 0)) dq, hn.ne'⟩
    have hqg : q ∈ G := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_erase.mpr ⟨ne, hmem⟩, by omega⟩, by omega⟩
    have hpos : 0 < ∏ i ∈ G, i :=
      prod_pos (fun i hi => (Nat.prime_of_mem_primeFactors (hg i hi).1).pos)
    exact le_trans (by have := pq.two_le; omega : 3 ≤ q)
      (Nat.le_of_dvd hpos (dvd_prod_of_mem (fun i => i) hqg))
  have hcop : ∀ y ∈ n.primeFactors, path y →
      y.Coprime ((∏ i ∈ A, F i) * ∏ i ∈ R, F i) := by
    intro y hy hy'
    have py := Nat.prime_of_mem_primeFactors hy
    obtain ⟨q, hq, eq1, hpath⟩ := hy'
    apply Nat.Coprime.mul_right <;> apply Nat.Coprime.prod_right
    · intro x hx
      apply py.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨mx, ex⟩ := ha x hx
      rw [show F x = x+1 from lin_eval (Nat.prime_of_mem_primeFactors mx) ex] at hd
      exact no ⟨x, mx, ex, q, hq, eq1, y, hd, hpath⟩
    · intro x hx
      apply py.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨mx, nx⟩ := mem_filter.mp hx
      obtain ⟨⟨hm, hn'⟩, ex⟩ := ht x mx
      rw [show F x = x^2+x+1 from sq_eval (Nat.prime_of_mem_primeFactors hm) ex] at hd
      exact nx ⟨q, hq, eq1, hpath.head (show E x y from ⟨hm, hn', ex, hy, hd⟩)⟩
  refine impossible_cut hn h4 eq A W ha hw (∏ i ∈ G, i) (∏ i ∈ G, F i)
    (∏ i ∈ R, i) (∏ i ∈ R, F i) ?_ (growth G 4 hg) ?_ ?_ heavy ?_ ?_
  · exact prod_pos (fun i hi => (Nat.prime_of_mem_primeFactors (hg i hi).1).pos)
  · exact prod_pos (fun i hi =>
      (Nat.prime_of_mem_primeFactors (ht i (mem_filter.mp hi).1).1.1).pos)
  · exact growth (n := n) R 2 (fun i hi =>
      ⟨(ht i (mem_filter.mp hi).1).1.1, (ht i (mem_filter.mp hi).1).2.ge⟩)
  · have eq' := eq.symm
    rw [sigma_product hn.ne', rad, split F, split (fun i => i)] at eq'
    unfold F at *
    linear_combination eq'
  · apply Nat.Coprime.mul_left <;> apply Nat.Coprime.prod_left
    · intro y hy
      obtain ⟨my, ey⟩ := ha y hy
      exact hcop y my ⟨y, my, ey, .refl⟩
    · intro y hy
      exact hcop y (hw y hy).1 (mem_filter.mp hy).2

/-- An odd square vertex cannot return immediately to its source.
    With p u = q² + q + 1, reduction modulo q gives q | u+1. -/
lemma no_short {p q : ℕ} (pp : p.Prime) (op : p % 2 = 1)
    (pq : q.Prime) (nq : q ≠ 2) (hd : q ∣ p+1) (hr : p ∣ q^2+q+1) : False := by
  have oq := pq.eq_two_or_odd.resolve_left nq
  by_cases h3 : q = 3
  · subst q
    have h : p ∣ 13 := hr
    have := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 13)).mp h
    omega
  have q5 : 5 ≤ q := by have := pq.two_le; omega
  have low : 2 * q ≤ p + 1 := by
    obtain ⟨k, hk⟩ := hd
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hk
      omega
    exact (Nat.mul_le_mul_right q hk2).trans_eq ((mul_comm k q).trans hk.symm)
  obtain ⟨u, hu⟩ := hr
  have dl : q ∣ u+1 := by
    have hsum : q ∣ q*(q+1)+(u+1) := by
      rw [show q*(q+1)+(u+1) = (p+1)*u by nlinarith]
      exact dvd_mul_of_dvd_left hd _
    exact (Nat.dvd_add_right (dvd_mul_right q _)).mp hsum
  have hl := Nat.le_of_dvd (by omega : 0 < u+1) dl
  nlinarith [Nat.mul_le_mul_right u low, Nat.mul_le_mul_right q hl]

lemma incoming_mod {p x : ℕ} (hp : p.Prime) (hne : p ≠ 3)
    (hd : p ∣ x^2+x+1) : p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have he : (x : ZMod p)^3 = 1 := by linear_combination ((x : ZMod p)-1) * h
  have h1 : (x : ZMod p) ≠ 1 := by
    intro e
    rw [e] at h
    have hh : (↑(3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hh))
  have h0 : (x : ZMod p) ≠ 0 := by intro e; rw [e] at he; simp at he
  have ho : orderOf (x : ZMod p) = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one he) with ho | ho
    · exact (h1 (orderOf_eq_one_iff.mp ho)).elim
    · exact ho
  have hd' := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  rw [ho] at hd'
  have := hp.two_le
  omega

/-- Four internal vertices reached after the first cannot all be distinct.
    Apart from 3, each contributes a factor 3 to the divisor sum. -/
lemma shorten {n : ℕ} (hn : 0 < n) (eq : rad n ^ 2 = σ 1 n) :
    let E := fun (x y : ℕ) => x ∈ n.primeFactors ∧ x ≠ 2 ∧ n.factorization x = 2 ∧
      y ∈ n.primeFactors ∧ y ∣ x^2+x+1
    ∀ x y, Relation.ReflTransGen E x y →
      x = y ∨ E x y ∨ ∃ i j, E x i ∧ E i j ∧ (j = y ∨ E j y ∨ ∃ k, E j k ∧ E k y) := by
  intro E x y path
  have three : ∀ {r s t}, E r s → E s t → s ≠ 3 → 3 ∣ s^2+s+1 := by
    intro r s t rs st h
    have hmod := incoming_mod (Nat.prime_of_mem_primeFactors st.1) h rs.2.2.2.2
    have hs : s = 3 * (s/3) + 1 := by omega
    refine ⟨3*(s/3)^2 + 3*(s/3) + 1, ?_⟩
    conv_lhs => rw [hs]
    ring
  have ban : ∀ {a b c d e f g i j}, E a b → E b c → E d e → E e f → E g i → E i j →
      b ≠ 3 → e ≠ 3 → i ≠ 3 → b ≠ e → b ≠ i → e ≠ i → False := by
    intro a b c d e f g i j ab bc de ef gi ij hb he hi be bi ei
    obtain ⟨pb, db, _⟩ := Nat.mem_primeFactors.mp bc.1
    obtain ⟨pe, de', _⟩ := Nat.mem_primeFactors.mp ef.1
    obtain ⟨pi, di, _⟩ := Nat.mem_primeFactors.mp ij.1
    exact triple_square_false hn.ne' (squarefree_prime_product n) eq.symm pb pe pi db de' di
      be bi ei bc.2.2.1 ef.2.2.1 ij.2.2.1 (three ab bc hb) (three de ef he) (three gi ij hi)
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head x a xa _ ih =>
    rcases ih with rfl | ay | ⟨b, c, ab, bc, h⟩
    · exact Or.inr (Or.inl xa)
    · exact Or.inr (Or.inr ⟨a, y, xa, ay, Or.inl rfl⟩)
    right; right
    rcases h with rfl | cy | ⟨d, cd, dy⟩
    · exact ⟨a, b, xa, ab, Or.inr (Or.inl bc)⟩
    · exact ⟨a, b, xa, ab, Or.inr (Or.inr ⟨c, bc, cy⟩)⟩
    by_cases hab : a = b
    · subst b; exact ⟨a, c, xa, bc, Or.inr (Or.inr ⟨d, cd, dy⟩)⟩
    by_cases hac : a = c
    · subst c; exact ⟨a, d, xa, cd, Or.inr (Or.inl dy)⟩
    by_cases had : a = d
    · subst d; exact ⟨a, y, xa, dy, Or.inl rfl⟩
    by_cases hbc : b = c
    · subst c; exact ⟨a, b, xa, ab, Or.inr (Or.inr ⟨d, cd, dy⟩)⟩
    by_cases hbd : b = d
    · subst d; exact ⟨a, b, xa, ab, Or.inr (Or.inl dy)⟩
    by_cases hcd : c = d
    · subst d; exact ⟨a, b, xa, ab, Or.inr (Or.inr ⟨c, bc, dy⟩)⟩
    exfalso
    by_cases ha : a = 3
    · exact ban ab bc bc cd cd dy (by omega) (by omega) (by omega) hbc hbd hcd
    by_cases hb : b = 3
    · exact ban xa ab bc cd cd dy ha (by omega) (by omega) hac had hcd
    by_cases hc : c = 3
    · exact ban xa ab ab bc cd dy ha hb (by omega) hab had hbd
    exact ban xa ab ab bc bc cd ha hb hc hab hac hbc

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H2_R1.H1 := by
  intro h₁ h₂ n hn h4 hl hq he
  obtain ⟨p, hp, ep, q, hq', eq, z, hd, path⟩ := linear_path hn h4 hl hq he
  have short := shorten hn he z q path
  by_cases h : p = q
  · subst q
    have pp := Nat.prime_of_mem_primeFactors hp
    have op := odd_linear hn h4 pp ep
    rcases short with h | hzp | ⟨t, u, hzt, htu, hu⟩
    · subst z
      exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hd)
    · exact no_short pp op (Nat.prime_of_mem_primeFactors hzp.1) hzp.2.1 hd hzp.2.2.2.2
    have pz := Nat.prime_of_mem_primeFactors hzt.1
    have nz : z ≠ 2 := hzt.2.1
    have ne : p ≠ 3 := by
      intro e
      subst p
      have h := pz.dvd_of_dvd_pow (show z ∣ 2^2 from hd)
      exact nz ((Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp h)
    have hmod : p % 3 = 1 := by
      rcases path.cases_tail with e | ⟨x, _, he'⟩
      · subst z
        exact (pp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hd)).elim
      · exact incoming_mod pp ne he'.2.2.2.2
    exact h₁ n hn h4 hq p hp ep hmod z t u hd hzt htu hu he
  · have op := odd_linear hn h4 (Nat.prime_of_mem_primeFactors hp) ep
    have oq := odd_linear hn h4 (Nat.prime_of_mem_primeFactors hq') eq
    have hp4 : p % 4 = 1 := by
      by_contra hp4
      exact h (four_block hn h4 he hp ep hq' eq (by omega))
    have hq4 : q % 4 = 1 := by
      by_contra hq4
      exact h (four_block hn h4 he hq' eq hp ep (by omega)).symm
    exact h₂ n hn h4 hq p hp ep q hq' eq h hp4 hq4 z hd short he

end OMA.R_oeis_a338790_R1_H2_R1_H1_R2
