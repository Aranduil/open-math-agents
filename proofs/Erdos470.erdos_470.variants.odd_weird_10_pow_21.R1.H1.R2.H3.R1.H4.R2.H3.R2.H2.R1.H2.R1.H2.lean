import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H2.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction PR #229725 by @AndrewRegnier;
-- reuses multiplicative sigmaPE and ratio-monotonicity framework from prior Lean proofs
-- (including the 7-prime proof R1.H1.R2.H3.R1.H2.R2.H2 and subsequent @bdolan02 proofs).

/-!
# Tail Abundance Bound (`3, 5, 7, 11` Exact Exponent `1` and Five Primes `≥ 1903`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1.H2`:
no weird `n < 10^21` with every proper divisor deficient can have prime-power factorization
`[(3, 1), (5, 1), (7, 1), (11, 1), (p₁, a₁), (p₂, a₂), (p₃, a₃), (p₄, a₄), (p₅, a₅)]`
with `1903 ≤ p₁ < p₂ < p₃ < p₄ < p₅` odd primes.

## Proof structure
1. Unpack the exact prefix `[(3, 1), (5, 1), (7, 1), (11, 1)]` and the five strictly increasing
   odd primes `p₁, p₂, p₃, p₄, p₅` from `1903`.
2. Certify in the kernel that the successive minimum tail primes are
   `1907 ≤ p₁`, `1913 ≤ p₂`, `1931 ≤ p₃`, `1933 ≤ p₄`, `1949 ≤ p₅`.
3. By multiplicativity of `σ` over sorted prime-power lists and the geometric prime-power bound
   `sigmaPE p e * (b - 1) < p ^ e * b` for `2 ≤ b ≤ p`, bound
   `σ(n) / n < (4/3)(6/5)(8/7)(12/11)(1907/1906)(1913/1912)(1931/1930)(1933/1932)(1949/1948)
            = 26539432378378657 / 13269778612925450 < 2`,
   contradicting `n.Weird` (`2 * n < σ(n)`).
-/

namespace Erdos470Tail1903H2

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma ratio_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : b * (a - 1) + b = b * a := by
    have : b * (a - 1) + b * 1 = b * ((a - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel ha] using this
  have h2 : a * (b - 1) + a = a * b := by
    have : a * (b - 1) + a * 1 = a * ((b - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel (le_trans ha hab)] using this
  have h3 : b * a = a * b := Nat.mul_comm b a
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt (by omega) e
  have h2 : p * (b - 1) ≤ b * (p - 1) := ratio_le_of_le (by omega) hbp
  have h3 : (sigmaPE p e * (b - 1)) * (p - 1) < (p ^ e * b) * (p - 1) := by
    calc (sigmaPE p e * (b - 1)) * (p - 1)
        = (sigmaPE p e * (p - 1)) * (b - 1) := by ring
      _ < (p * p ^ e) * (b - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * (p * (b - 1)) := by ring
      _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = (p ^ e * b) * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {L : List ℕ}, (∀ b ∈ L, a.Coprime b) → a.Coprime L.prod
  | [], _ => Nat.coprime_one_right a
  | b :: rest, h => by
    rw [List.prod_cons]
    exact (h b (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right (fun c hc => h c (List.mem_cons_of_mem _ hc)))

private lemma sum_divisors_pair_list :
    ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.1 < b.1) → (∀ x ∈ L, x.1.Prime) →
      ∑ d ∈ (L.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
        (L.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: rest, hpw, hp => by
    rw [List.pairwise_cons] at hpw
    have hp0 : p.Prime := hp (p, e) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hcop : (p ^ e).Coprime (rest.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, eq⟩, hq, rfl⟩
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp0 (hrest (q, eq) hq)).mpr (ne_of_lt (hpw.1 (q, eq) hq))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      hcop.sum_divisors_mul, sum_divisors_prime_pow_eq_sigmaPE hp0,
      sum_divisors_pair_list rest hpw.2 hrest]

private lemma prime_ge_1907 {p : ℕ} (hp : p.Prime) (h : 1903 ≤ p) : 1907 ≤ p := by
  by_contra hlt
  have : p < 1907 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1913 {p : ℕ} (hp : p.Prime) (h : 1909 ≤ p) : 1913 ≤ p := by
  by_contra hlt
  have : p < 1913 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1931 {p : ℕ} (hp : p.Prime) (h : 1915 ≤ p) : 1931 ≤ p := by
  by_contra hlt
  have : p < 1931 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1949 {p : ℕ} (hp : p.Prime) (h : 1935 ≤ p) : 1949 ≤ p := by
  by_contra hlt
  have : p < 1949 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private theorem h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n _hlt hweird _hproper
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e1⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e2⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e3⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e4⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h4 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he1_eq : e1 = 1 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 5 := hx2.2.1.symm
  have he2_eq : e2 = 1 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 7 := hx3.2.1.symm
  have he3_eq : e3 = 1 := (hx3.2.2.2 rfl).symm
  have hx4_eq : x4 = 11 := hx4.2.1.symm
  have he4_eq : e4 = 1 := (hx4.2.2.2 rfl).symm
  subst hx1_eq; subst he1_eq; subst hx2_eq; subst he2_eq
  subst hx3_eq; subst he3_eq; subst hx4_eq; subst he4_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | ⟨⟨p5, a5⟩, _ | _⟩⟩⟩⟩⟩ <;>
    try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨h1903, _, hp1, _, _, hp12, _, hp2, _, _, hp23, _, hp3, _, _, hp34, _, hp4, _, _, hp45, _, hp5, _, _, _⟩ := htail
  have hp1_ge : 1907 ≤ p1 := prime_ge_1907 hp1 h1903
  have hp2_ge : 1913 ≤ p2 := prime_ge_1913 hp2 (by omega)
  have hp3_ge : 1931 ≤ p3 := prime_ge_1931 hp3 (by omega)
  have hp4_ge : 1933 ≤ p4 := by omega
  have hp5_ge : 1949 ≤ p5 := prime_ge_1949 hp5 (by omega)
  have hn_eq : n = (3 * 5 * 7 * 11) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hnpos : 0 < n := by
    rw [hn_eq]
    have h1p : 0 < p1 ^ a1 := pow_pos hp1.pos a1
    have h2p : 0 < p2 ^ a2 := pow_pos hp2.pos a2
    have h3p : 0 < p3 ^ a3 := pow_pos hp3.pos a3
    have h4p : 0 < p4 ^ a4 := pow_pos hp4.pos a4
    have h5p : 0 < p5 ^ a5 := pow_pos hp5.pos a5
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
      omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hsig_eq : ∑ d ∈ n.divisors, d =
      (4 * 6 * 8 * 12) * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, sigmaPE]
    ring
  have hm1 : sigmaPE p1 a1 * 1906 ≤ p1 ^ a1 * 1907 :=
    le_of_lt (sigmaPE_mul_sub_lt_of_le (b := 1907) (by norm_num) hp1_ge a1)
  have hm2 : sigmaPE p2 a2 * 1912 ≤ p2 ^ a2 * 1913 :=
    le_of_lt (sigmaPE_mul_sub_lt_of_le (b := 1913) (by norm_num) hp2_ge a2)
  have hm3 : sigmaPE p3 a3 * 1930 ≤ p3 ^ a3 * 1931 :=
    le_of_lt (sigmaPE_mul_sub_lt_of_le (b := 1931) (by norm_num) hp3_ge a3)
  have hm4 : sigmaPE p4 a4 * 1932 ≤ p4 ^ a4 * 1933 :=
    le_of_lt (sigmaPE_mul_sub_lt_of_le (b := 1933) (by norm_num) hp4_ge a4)
  have hm5 : sigmaPE p5 a5 * 1948 ≤ p5 ^ a5 * 1949 :=
    le_of_lt (sigmaPE_mul_sub_lt_of_le (b := 1949) (by norm_num) hp5_ge a5)
  have htail_mul :
      (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) *
        (1906 * 1912 * 1930 * 1932 * 1948) ≤
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) *
        (1907 * 1913 * 1931 * 1933 * 1949) := by
    have h12 := Nat.mul_le_mul hm1 hm2
    have h123 := Nat.mul_le_mul h12 hm3
    have h1234 := Nat.mul_le_mul h123 hm4
    have h12345 := Nat.mul_le_mul h1234 hm5
    calc (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) *
          (1906 * 1912 * 1930 * 1932 * 1948)
        = ((((sigmaPE p1 a1 * 1906) * (sigmaPE p2 a2 * 1912)) * (sigmaPE p3 a3 * 1930)) *
            (sigmaPE p4 a4 * 1932)) * (sigmaPE p5 a5 * 1948) := by ring
      _ ≤ ((((p1 ^ a1 * 1907) * (p2 ^ a2 * 1913)) * (p3 ^ a3 * 1931)) *
            (p4 ^ a4 * 1933)) * (p5 ^ a5 * 1949) := h12345
      _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) *
          (1907 * 1913 * 1931 * 1933 * 1949) := by ring
  have hconst :
      (4 * 6 * 8 * 12) * (1907 * 1913 * 1931 * 1933 * 1949) ≤
      2 * (3 * 5 * 7 * 11) * (1906 * 1912 * 1930 * 1932 * 1948) := by norm_num
  have hfinal :
      (∑ d ∈ n.divisors, d) * (1906 * 1912 * 1930 * 1932 * 1948) ≤
      (2 * n) * (1906 * 1912 * 1930 * 1932 * 1948) := by
    calc (∑ d ∈ n.divisors, d) * (1906 * 1912 * 1930 * 1932 * 1948)
        = (4 * 6 * 8 * 12) *
          ((sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) *
            (1906 * 1912 * 1930 * 1932 * 1948)) := by rw [hsig_eq]; ring
      _ ≤ (4 * 6 * 8 * 12) *
          ((p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) *
            (1907 * 1913 * 1931 * 1933 * 1949)) := Nat.mul_le_mul_left _ htail_mul
      _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) *
          ((4 * 6 * 8 * 12) * (1907 * 1913 * 1931 * 1933 * 1949)) := by ring
      _ ≤ (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) *
          (2 * (3 * 5 * 7 * 11) * (1906 * 1912 * 1930 * 1932 * 1948)) :=
            Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * (1906 * 1912 * 1930 * 1932 * 1948) := by rw [hn_eq]; ring
  have hle : ∑ d ∈ n.divisors, d ≤ 2 * n :=
    Nat.le_of_mul_le_mul_right hfinal (by norm_num)
  exact not_lt_of_ge hle hAb_div

end Erdos470Tail1903H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1.H2 :=
  Erdos470Tail1903H2.h2_proof
