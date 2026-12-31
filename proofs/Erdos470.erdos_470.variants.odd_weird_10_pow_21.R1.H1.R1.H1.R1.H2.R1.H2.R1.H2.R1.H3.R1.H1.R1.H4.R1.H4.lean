import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
import Mathlib

-- Split P4.H4.R1.H4 (v3=2, 7|b, 11|b, 13..19 nmid b) by 23, 29, 31.

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1

open Finset ArithmeticFunction

-- 23 | b.
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → ¬ 5 ∣ b → 11 ≤ (b * q).primeFactors.card → 7 ∣ b → 11 ∣ b →
    ¬ 13 ∣ b → ¬ 17 ∣ b → ¬ 19 ∣ b →
    23 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b * q
    n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
    (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
    b = 3 ^ u * 5 ^ v * 17 ^ w * 233 ^ x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2 * (n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2 * b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2 * g + 1) * (2 * L + 8 * g + 8) ≤ P →
    2 ≤ (b : ℤ) - P →
    (∀ y : ℤ, L ≤ y → y ≤ P - L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k - g < i ∧ i ≤ k) →
    E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

-- 23 nmid b and 29 | b.
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → ¬ 5 ∣ b → 11 ≤ (b * q).primeFactors.card → 7 ∣ b → 11 ∣ b →
    ¬ 13 ∣ b → ¬ 17 ∣ b → ¬ 19 ∣ b →
    ¬ 23 ∣ b → 29 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b * q
    n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
    (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
    b = 3 ^ u * 5 ^ v * 17 ^ w * 233 ^ x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2 * (n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2 * b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2 * g + 1) * (2 * L + 8 * g + 8) ≤ P →
    2 ≤ (b : ℤ) - P →
    (∀ y : ℤ, L ≤ y → y ≤ P - L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k - g < i ∧ i ≤ k) →
    E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

-- 23 nmid b, 29 nmid b, and 31 | b.
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → ¬ 5 ∣ b → 11 ≤ (b * q).primeFactors.card → 7 ∣ b → 11 ∣ b →
    ¬ 13 ∣ b → ¬ 17 ∣ b → ¬ 19 ∣ b →
    ¬ 23 ∣ b → ¬ 29 ∣ b → 31 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b * q
    n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
    (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
    b = 3 ^ u * 5 ^ v * 17 ^ w * 233 ^ x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2 * (n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2 * b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2 * g + 1) * (2 * L + 8 * g + 8) ≤ P →
    2 ≤ (b : ℤ) - P →
    (∀ y : ℤ, L ≤ y → y ≤ P - L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k - g < i ∧ i ≤ k) →
    E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

-- 23 nmid b, 29 nmid b, and 31 nmid b.
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → ¬ 5 ∣ b → 11 ≤ (b * q).primeFactors.card → 7 ∣ b → 11 ∣ b →
    ¬ 13 ∣ b → ¬ 17 ∣ b → ¬ 19 ∣ b →
    ¬ 23 ∣ b → ¬ 29 ∣ b → ¬ 31 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b * q
    n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
    (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
    b = 3 ^ u * 5 ^ v * 17 ^ w * 233 ^ x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2 * (n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2 * b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2 * g + 1) * (2 * L + 8 * g + 8) ≤ P →
    2 ≤ (b : ℤ) - P →
    (∀ y : ℤ, L ≤ y → y ≤ P - L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k - g < i ∧ i ≤ k) →
    E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro f1 f2 f3 f4 b q h1 h2 h3 h4 h5 h6 h7 h8
  by_cases d1 : 23 ∣ b
  · exact f1 b q h1 h2 h3 h4 h5 h6 h7 h8 d1
  · by_cases d2 : 29 ∣ b
    · exact f2 b q h1 h2 h3 h4 h5 h6 h7 h8 d1 d2
    · by_cases d3 : 31 ∣ b
      · exact f3 b q h1 h2 h3 h4 h5 h6 h7 h8 d1 d2 d3
      · exact f4 b q h1 h2 h3 h4 h5 h6 h7 h8 d1 d2 d3

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4: v_3=2, 5∤, 7∣, 11∣, omega >= 11
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/-! The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 220000000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.NineSevenElevenSieve
open Finset
abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

def LastSingle : Coordinates → Prop
  | [] => True
  | [x] => x.2 = 1
  | _ :: y :: ys => LastSingle (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      simpa [tailMinimum, number] using hpq.trans (Nat.le_self_pow he.ne' q)
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht)
      exact Nat.mul_le_mul first rest

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if primeTest p then p else advance fuel (p+1)

theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((primeTest_true p).mpr prime)
      exact ih (by omega)

theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

def pMin : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q*pMin (q+1) r

theorem pMin_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    pMin p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [pMin,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have base := lower.trans (Nat.le_self_pow positive.ne' q)
    have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact Nat.mul_le_mul base tail

def pCeil : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*pCeil (q+1) r

theorem pCeil_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ pCeil p r := by
  induction r generalizing p with
  | zero => simp [pCeil]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_pCeil {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ pCeil p xs.length := by
  induction xs generalizing p with
  | nil => simp [pCeil]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

def pNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * pNum (q+1) r

def pDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * pDen (q+1) r

theorem pDen_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<pDen p r := by
  induction r generalizing p with
  | zero => simp [pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem pCeil_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    pCeil p r = (pNum p r : ℚ) / pDen p r := by
  induction r generalizing p with
  | zero => simp [pCeil,pNum,pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [pCeil,pNum,pDen]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)]; rfl


theorem pMin_mono_length {p : ℕ} (hp : 1 ≤ p) : Monotone (pMin p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r generalizing p with
  | zero =>
    simp only [pMin, mul_one]
    exact hp.trans (advance_ge p 32)
  | succ r ih =>
    simp only [pMin]
    exact Nat.mul_le_mul_left _ (ih (by omega))

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

theorem primeCoordinates_693 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: xs ∧
      ∀ x ∈ xs, 13 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have ht3 (p : ℕ) (hp' : p ∈ t3) : 13 ≤ p := by
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := fun p hp' => (by decide : 11 ≤ 13).trans (ht3 p hp')
  have hlo7 : ∀ p ∈ t2, 7 ≤ p := by
    intro p hp'; by_cases h : p = 11; · omega
    exact (by decide : 7 ≤ 11).trans (hlo11 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  have hlo3 : ∀ p ∈ t1, 3 ≤ p := by
    intro p hp'; by_cases h : p = 7; · omega
    exact (by decide : 3 ≤ 7).trans (hlo7 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  refine ⟨t3.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp3, Finset.sort_insert (· ≤ ·) hlo3 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h7t1, Finset.sort_insert (· ≤ ·) hlo7 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h11t2, Finset.sort_insert (· ≤ ·) hlo11 (Finset.notMem_erase _ _)]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ht3 p ((Finset.mem_sort (· ≤ ·)).mp hp)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem lastSingle_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : e=1) : LastSingle xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastSingle,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

private theorem beq_false_iff {a b : ℕ} : (Nat.beq a b = false) ↔ a ≠ b :=
  ⟨fun h hab => by subst hab; exact Bool.noConfusion (h.symm.trans (Nat.beq_refl a)),
   fun h => Bool.eq_false_iff.mpr (fun ht => h (Nat.beq_eq.mp ht))⟩

def multiplier (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if Nat.beq (m%n) 0 then 1 else
    let u := multiplier (m%n) n k
    m - m*u/n

def sieve (m s z : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  !(Nat.beq (z % Nat.gcd (2*m) s) 0) ||
  (let c := multiplier (2*m) s 105
   let a := (c*(2*m))%s
   let b := (c*z)%s
   (Nat.blt 0 a && Nat.blt 0 b) && next a b ((a*(10^21/m)+b)/s))


def powLoop (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, m, s, s₀ =>
    let x := m*p
    let y := s*p+s₀
    Nat.ble cap x || (f x y && powLoop p cap f k x y s₀)

def powers (p cap m s : ℕ) (f : ℕ → ℕ → Bool) : Bool := powLoop p cap f 30 m s s

theorem powers_split {p cap m s : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s)) = true)
    (h2 : powLoop p cap f 29 (m*p) (s*p + s) s = true) :
    powers p cap m s f = true := by
  rw [powers, powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩
def ceiling (m u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if Nat.blt (m*(i*u)^(i+1)) (10^21) then (i+1)*u else ceiling m u i

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]

def hasSmallFactor (lim y : ℕ) : Bool :=
  smallPrimes.any fun q => Nat.ble q lim && Nat.beq (y % q) 0

def rough (p : ℕ) : Bool :=
  !(Nat.beq (p % 3) 0) && !(Nat.beq (p % 5) 0) && !(Nat.beq (p % 7) 0) &&
  (Nat.ble p 101 ||
    (!(Nat.beq (p % 11) 0) && !(Nat.beq (p % 13) 0) && !(Nat.beq (p % 17) 0) &&
     !(Nat.beq (p % 19) 0) && !(Nat.beq (p % 23) 0) && !(Nat.beq (p % 29) 0) &&
     !(Nat.beq (p % 31) 0) && !(Nat.beq (p % 37) 0) && !(Nat.beq (p % 41) 0) &&
     !(Nat.beq (p % 43) 0) && !(Nat.beq (p % 47) 0) && !(Nat.beq (p % 53) 0) &&
     !(Nat.beq (p % 59) 0) && !(Nat.beq (p % 61) 0) && !(Nat.beq (p % 67) 0) &&
     !(Nat.beq (p % 71) 0) && !(Nat.beq (p % 73) 0) && !(Nat.beq (p % 79) 0) &&
     !(Nat.beq (p % 83) 0) && !(Nat.beq (p % 89) 0) && !(Nat.beq (p % 97) 0) &&
     !(Nat.beq (p % 101) 0)))

def testOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, t => f t && testOdd f k (t + 2)

def testRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  let s := if Nat.beq (lo % 2) 1 then lo else lo + 1
  testOdd f ((hi - s + 1) / 2) s

def noSuffix (s lo a b top : ℕ) : Bool :=
  Nat.ble top 4 && (List.range top).all fun j =>
    let y := (s*(j+1)-b)/a
    Nat.blt y (lo*lo) || hasSmallFactor (min (lo-1) 101) y

def step (z minRem : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 11) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, minRem, q, m, s =>
    if Nat.beq k 0 then
      Nat.ble (2*m) s ||
      (let d := 2*m - s
       Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d)))
    else
      step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    bootstrap 8 (C.p+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true

theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

theorem powLoop_split_eq {p cap k k1 m s s₀ m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * p = m1) (hs : s * p + s₀ = s1)
    (h1 : (Nat.ble cap m1 || f m1 s1) = true)
    (h2 : powLoop p cap f k m1 s1 s₀ = true) :
    powLoop p cap f k1 m s s₀ = true := by
  subst hk; subst hm; subst hs; exact powLoop_split h1 h2

theorem or_right_true {a b : Bool} (hb : b = true) : (a || b) = true := by
  simp [hb]

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa [testOdd] using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, testOdd]
    rw [testOdd, Bool.and_eq_true] at h1
    rw [Bool.and_eq_true]
    exact ⟨h1.1, ih h1.2 (by simpa [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2)⟩

theorem testOdd_split_eq {f : ℕ → Bool} {a b c s s2 : ℕ}
    (hc : a + b = c) (hs : s + 2 * a = s2)
    (h1 : testOdd f a s = true) (h2 : testOdd f b s2 = true) :
    testOdd f c s = true := by
  subst hc; subst hs; exact testOdd_split h1 h2

theorem testOdd_one {f : ℕ → Bool} {s : ℕ} (h : f s = true) :
    testOdd f 1 s = true := by
  simp [testOdd, h]

def bootBody (C : Case) (m s : ℕ) : Bool :=
  bootstrap 8 (C.p+2) m s

def bootP (C : Case) (m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (bootBody C)

def boot11 (C : Case) (m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (bootP C)

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def gapP (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (gapBody C z)

def gap11 (C : Case) (z m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (gapP C z)

def bootStepPred (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))

theorem boot_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11) - start + 1) / 2) = count)
    (hodd : testOdd (bootStepPred i m s) count start = true) :
    bootstrap (i + 1) b m s = true := by
  have hr : testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11))
      (fun t => !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold bootstrap
  rw [hpre, hr]
  simp

def walkStepPred (z k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))

theorem walk_from_testOdd {z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hst : (if Nat.beq ((max q (s/(2*m-s)+1)) % 2) 1 then max q (s/(2*m-s)+1) else max q (s/(2*m-s)+1) + 1) = start)
    (hcnt : ((ceiling m (s/(2*m-s)+1+1) 11 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z (k+1) minRem m s) count start = true) :
    walk z (k + 2) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 11)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z (k+1) (minRem - 1) (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk
  change step z minRem (walk z (k+1) (minRem - 1)) q m s = true
  unfold step
  dsimp only
  rw [hhead, hr]
  simp

theorem sieve_sound {m s z y : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (ob : sieve m s z next = true)
    (hm : 0 < m) (hs : 0 < s) (lt : m*y < 10^21) (dv : s ∣ 2*(m*y)+z) :
    ∃ a b top j : ℕ, next a b top = true ∧ j < top ∧ (s*(j+1)-b)/a = y := by
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_false_iff,Nat.blt_eq] at ob
  rcases ob with bad|⟨⟨ap,bp⟩,rest⟩
  · exfalso
    apply bad
    have aux := (Nat.gcd_dvd_right (2*m) s).trans dv
    rw [← mul_assoc 2] at aux
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) s) y)).mpr aux)
  let c := multiplier (2*m) s 105
  let a := (c*(2*m))%s
  let b := (c*z)%s
  change 0 < a at ap
  change 0 < b at bp
  have hm' : s ∣ a*y+b := by
    have h := dvd_mul_of_dvd_right dv c
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
      Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h
  obtain ⟨j,ej⟩ := hm'
  have xu : y ≤ 10^21/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact lt.le)
  have jl : 1 ≤ j := by by_contra! hj; rw [show j=0 by omega,mul_zero] at ej; omega
  have ju : j ≤ (a*(10^21/m)+b)/s := (Nat.le_div_iff_mul_le hs).mpr (by
    rw [mul_comm,← ej]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ xu) _)
  refine ⟨a,b,(a*(10^21/m)+b)/s,j-1,rest,by omega,?_⟩
  rw [show j-1+1=j by omega,← ej, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap]

theorem sPos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; exact Nat.add_pos_right _ (pow_pos hp _)
theorem pow_le_sum (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact Nat.le_add_left ..

theorem tail_pos {b : ℕ} {xs : Coordinates} (fit : TailFits b xs) : 0 < number xs := by
  induction xs generalizing b with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    exact Nat.mul_pos (pow_pos fit.2.2.1.pos _) (ih fit.2.2.2.2.2)

theorem sum_large (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.mul_le_mul (pow_le_sum x.1 x.2) ih

theorem strict_sum {p e b : ℕ} {xs : Coordinates} (fit : TailFits b ((p,e)::xs)) :
    number ((p,e)::xs) < divisorSum ((p,e)::xs) := by
  obtain ⟨_,_,pr,_,ep,tl⟩ := fit
  cases e with
  | zero => omega
  | succ e =>
    have lt : p^(e+1) < powerSum p (e+1) := Nat.lt_add_of_pos_left (sPos pr.pos e)
    exact (Nat.mul_lt_mul_of_pos_right lt (tail_pos tl)).trans_le
      (Nat.mul_le_mul_left _ (sum_large xs))

/-- Compare each geometric factor with p/(p-1), then sum the losses. -/
theorem slope {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
  induction xs generalizing p with
  | nil => simp [number, divisorSum]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨pt,_,_,_,_,tl⟩ := fit
    have h : p * powerSum t e ≤ p*t^e + powerSum t e := by
      have eq := powerSum_succ_mul t e
      rw [powerSum,pow_succ] at eq
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le pt
      nlinarith only [eq, Nat.mul_le_mul_left k (pow_le_sum t e),
        congrArg (fun v => v * powerSum t e) ek,congrArg (fun v => v * t^e) ek]
    have ht : p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
      have sub : TailFits p xs := by
        cases xs with
        | nil => trivial
        | cons x xs => obtain ⟨u,f⟩ := x; exact ⟨by have := tl.1; omega,tl.2⟩
      exact ih sub
    change p*(powerSum t e*divisorSum xs) ≤ p*(t^e*number xs) + (xs.length+1)*(powerSum t e*divisorSum xs)
    nlinarith only [Nat.mul_le_mul_right (divisorSum xs) h, Nat.mul_le_mul_left (t^e) ht,
      Nat.mul_le_mul_right (xs.length*divisorSum xs) (pow_le_sum t e)]

theorem next_bound {m s b t e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (defic : s < 2*m)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) :
    (2*m-s)*t < 2*m*(xs.length+1) := by
  have r := slope (p:=t) (xs:=(t,e)::xs) ⟨le_rfl,fit.2⟩
  rw [List.length_cons] at r
  have h := Nat.mul_lt_mul_of_pos_left ab fit.2.2.1.pos
  have hs := Nat.mul_le_mul_left (2*m) r
  suffices hb : (2*m-s)*t*divisorSum ((t,e)::xs)<2*m*(xs.length+1)*divisorSum ((t,e)::xs) from
    Nat.lt_of_mul_lt_mul_right hb
  nlinarith only [h,hs,congrArg (fun x => x*t*divisorSum ((t,e)::xs)) (Nat.sub_add_cancel defic.le)]

theorem pow_loop {k p cap s₀ m₀ d e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (low : d<e) (hi : e≤d+k) (bound : m₀*p^e < cap)
    (ok : powLoop p cap f k (m₀*p^d) (s₀*powerSum p d) s₀ = true) :
    f (m₀*p^e) (s₀*powerSum p e) = true := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have lt : m₀*p^(d+1) < cap :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp low)).trans_lt bound
    rw [powLoop, mul_assoc m₀, ← pow_succ, show s₀*powerSum p d*p+s₀ = s₀*powerSum p (d+1) by
      rw [powerSum_succ_mul]; ring] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,not_le.mpr lt,false_or] at ok
    rcases (show d+1≤e from low).eq_or_lt with h|h
    · simpa only [h] using ok.1
    · exact ih h (by omega) ok.2

theorem powers_sound {p cap m s e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 5≤p) (ep : 0<e) (mp : 0 < m) (capH : cap≤10^21) (ub : m*p^e<cap)
    (ok : powers p cap m s f = true) : f (m*p^e) (s*powerSum p e) = true := by
  have eu : e ≤ 30 := by
    by_contra! bad
    have lt : 5^31 ≤ m*p^e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0<p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬5^31<10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k:=30) (d:=0) (f:=f) (by omega) ep eu ub
  simpa [powers, powerSum] using ok

theorem hasSmallFactor_sound {lim y : ℕ} (h : hasSmallFactor lim y = true) :
    ¬ y.Coprime lim.factorial := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨q, hqm, hqle, hqmod⟩ := h
  have hqp : q.Prime := by
    revert hqm
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  have hqd1 : q ∣ y := Nat.dvd_of_mod_eq_zero hqmod
  have hqd2 : q ∣ lim.factorial := hqp.dvd_factorial.mpr hqle
  intro hcop
  have h1 := Nat.dvd_gcd hqd1 hqd2
  rw [hcop.gcd_eq_one] at h1
  exact hqp.not_dvd_one h1

theorem not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    (!(Nat.beq (p % q) 0)) = true := by
  simp only [Bool.not_eq_true', beq_false_iff]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

theorem rough_sound {p : ℕ} (hp : p.Prime) (lb : 7 < p) : rough p = true := by
  unfold rough
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨not_mod_zero_of_prime hp (by decide) (by omega),
            not_mod_zero_of_prime hp (by decide) (by omega)⟩,
            not_mod_zero_of_prime hp (by decide) (by omega)⟩, ?_⟩
  by_cases h101 : p ≤ 101
  · exact Or.inl h101
  · right
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      not_mod_zero_of_prime hp (by decide) (by omega),
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩

theorem ceiling_bound {t m u l k : ℕ} (lk : l≤k)
    (tp : 0 < t) (size : m*t^l<10^21) (lt : t<l*u) : t<ceiling m u k := by
  induction k generalizing l with
  | zero => simp only [show l=0 by omega,zero_mul] at lt;omega
  | succ k ih =>
    rw [ceiling]
    simp only [Nat.blt_eq]
    split
    · exact lt.trans_le (Nat.mul_le_mul_right u lk)
    · rename_i bad
      by_cases h : l≤k
      · exact ih h size lt
      have eq : l=k+1 := by omega
      subst l
      have hl : t<k*u := by
        by_contra! h
        exact bad ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left h _)).trans_lt size)
      apply ih (l:=k) le_rfl _ hl
      exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right tp (Nat.le_succ _))).trans_lt size

theorem power_lower {p e b : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ []) :
    (p+1)*p^e*number xs < divisorSum ((p,e+1)::xs) := by
  change _ < powerSum p (e+1)*divisorSum xs
  have le : (p+1)*p^e ≤ powerSum p (e+1) := by
    rw [powerSum, pow_succ];nlinarith only [pow_le_sum p e]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨q,f⟩ := x
    exact (Nat.mul_lt_mul_of_pos_left (strict_sum fit.2.2.2.2.2) (by have := fit.2.2.1.pos; positivity : 0<(p+1)*p^e)).trans_le (Nat.mul_le_mul_right _ le)

theorem first_lower {p e b s m z : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ [])
    (sz : z<s) (eq : s*divisorSum ((p,e+1)::xs) = 2*(m*number ((p,e+1)::xs))+z) :
    s<2*m ∧ s/(2*m-s)+1≤p := by
  have lower := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (power_lower fit ne))
  rw [eq,Nat.succ_eq_add_one,mul_add,mul_one, number_cons] at lower
  dsimp only at lower
  have pl : s*(p+1)<2*m*p := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (p^e*number xs) bad
    rw [pow_succ] at lower
    nlinarith only [lower,sz,v]
  have lt : s<2*m := by nlinarith only [pl, Nat.zero_le s]
  refine ⟨lt, (Nat.div_lt_iff_lt_mul (by omega : 0<2*m-s)).mpr ?_⟩
  nlinarith only [pl, congrArg (fun x => p*x) (Nat.sub_add_cancel lt.le)]

theorem power_min {b p e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e)::xs)) :
    p^(xs.length+1) ≤ number ((p,e)::xs) := by
  induction xs generalizing b p e with
  | nil => simpa [number] using Nat.le_self_pow fit.2.2.2.2.1.ne' p
  | cons x xs ih =>
    obtain ⟨t,k⟩ := x
    have ht := fit.2.2.2.2.2
    have tb := ht.1
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
      ((Nat.pow_le_pow_left (by omega : p≤t) _).trans (ih ht))

theorem single_upper {m s t b e r : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs))
    (df : s<2*m) (er : r=xs.length+1) : t < r*(s/(2*m-s)+1+1) ∧ (r=1 → t ≤ s / (2*m-s)+1) := by
  have bound := next_bound fit df ab
  rw [←er] at bound
  have dp : 0<2*m-s := by omega
  have v : s < (s/(2*m-s)+1)*(2*m-s) := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have q : 2*m < (s/(2*m-s)+1+1)*(2*m-s) := by rw [add_mul,one_mul];omega
  have u := bound.trans (Nat.mul_lt_mul_of_pos_right q (by omega : 0<r))
  have l : t < r*(s/(2*m-s)+1+1) := by
    have e : (s/(2*m-s)+1+1)*(2*m-s)*r=(2*m-s)*(r*(s/(2*m-s)+1+1)) := by ring
    rw [e] at u
    exact Nat.lt_of_mul_lt_mul_left u
  exact ⟨l,fun hr => by rw [hr,one_mul] at l;omega⟩

theorem testOdd_sound {f : ℕ → Bool} {k s t : ℕ} (ok : testOdd f k s = true)
    (hs : s % 2 = 1) (ht : t % 2 = 1) (lb : s ≤ t) (ub : t < s + 2 * k) : f t = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testOdd, Bool.and_eq_true] at ok
    by_cases heq : t = s
    · exact heq ▸ ok.1
    · exact ih ok.2 (by omega) (by omega) (by omega)

theorem range_sound {lo hi t : ℕ} {f : ℕ → Bool} (ok : testRange lo hi f = true)
    (ht : Odd t) (lb : lo ≤ t) (ub : t < hi) : f t = true := by
  obtain ⟨m, hm⟩ := ht
  have htm : t % 2 = 1 := by omega
  unfold testRange at ok
  dsimp only at ok
  split at ok
  · rename_i h
    have hsm : lo % 2 = 1 := Nat.beq_eq.mp h
    exact testOdd_sound ok hsm htm lb (by omega)
  · rename_i h
    have hsm : lo % 2 ≠ 1 := fun h1 => h (Nat.beq_eq.mpr h1)
    exact testOdd_sound ok (by omega) htm (by omega) (by omega)

theorem coprime_suffix {b d : ℕ} {xs : Coordinates} (fit : TailFits b xs) (lt : d < b) :
    (number xs).Coprime d.factorial := by
  induction xs generalizing b with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨bt,_,tp,_,_,tl⟩ := fit
    have cp := tp.coprime_iff_not_dvd.mpr (fun dv : t ∣ d.factorial => (lt.trans_le bt).not_ge (tp.dvd_factorial.mp dv))
    rw [number_cons]
    exact (cp.pow_left _).mul_left (ih tl (by omega))

theorem walk_sound {z k minRem b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k minRem b m s = true) (hmin : minRem ≤ xs.length+1) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤11) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing minRem b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    cases xs with
    | nil =>
      have ep1 : e=1 := rep
      subst e
      simp only [divisorSum,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,pow_one,powerSum,zero_add] at eq lt
      have df : s<2*m := by
        by_contra! bad
        nlinarith only [eq,sz,Nat.mul_le_mul_right t bad]
      have prod : s-z = t*(2*m-s) := by
        have h := congrArg (fun x => t*x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s-z)/(2*m-s) = t := by rw [prod,Nat.mul_div_cancel _ (by omega : 0<2*m-s)]
      have rem : (s-z)%(2*m-s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod,mul_comm]⟩
      simp only [List.length_nil] at hmin
      by_cases hk : k = 0
      · subst hk
        simp only [walk, Nat.beq_refl, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
          Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
      · simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
    | cons x xs =>
      have hk : k ≠ 0 := by simp only [List.length_cons] at fuel; omega
      simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
      obtain ⟨p,j⟩ := x
      obtain ⟨df,low⟩ : s<2*m ∧ s/(2*m-s)+1≤t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r:=((p,j)::xs).length+1) rfl
      have many := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow len fuel us
      have ll : max b (s/(2*m-s)+1) ≤ t := max_le bt low
      have powlim : m*t^(xs.length+1+1)<10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have square : m * (max b (s/(2*m-s)+1) * max b (s/(2*m-s)+1)) < 10^21 := by
        rw [← sq]
        exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left ll 2).trans
          (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)))).trans_lt powlim
      rcases many with (bad|inv)|ok
      · omega
      · obtain ⟨a,c,top,v,h,hv,he⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
        simp only [noSuffix,Bool.and_eq_true] at h
        have w := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
        simp only [Bool.or_eq_true, Nat.blt_eq, he] at w
        have low2 : (max b (s/(2*m-s)+1)) * (max b (s/(2*m-s)+1)) ≤ number ((t,e)::(p,j)::xs) := by
          rw [← sq]
          exact (Nat.pow_le_pow_left ll 2).trans ((Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)).trans minpow)
        exact hasSmallFactor_sound (w.resolve_left low2.not_gt) (coprime_suffix (b:=t) ⟨le_refl _,fit.2⟩ (by omega))
      have up := ceiling_bound len tp powlim us.1
      have next := range_sound ok fit.2.2.2.1 ll up
      simp only [Bool.or_eq_true,rough_sound fit.2.2.1 (by omega)] at next
      replace next := next.resolve_left (by decide)
      have limit : (10^21-1)/t+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) t;omega
      have lt' : m*t^e*number ((p,j)::xs)<10^21 := by simpa only [number_cons,mul_assoc] using lt
      have pt := tl.1
      have power : t ≤ number ((p,j)::xs) := (show t≤p by omega).trans
        ((Nat.le_self_pow (by omega : xs.length+1≠0) p).trans (power_min tl))
      have l : m*t^e<(10^21-1)/t+1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le tp).mpr
        have := (Nat.mul_le_mul_left (m*t^e) power).trans_lt lt'
        omega
      have child := powers_sound (by omega) ep mp limit l next
      exact ih child (by simp only [List.length_cons] at hmin ⊢; omega) (by omega) (Nat.mul_pos mp (pow_pos tp _))
        (sz.trans_le (Nat.le_mul_of_pos_right _ (sPos tp e))) tl rep (by omega) (by omega) lt'
        (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using eq)

/-- The prefix has exactly this divisor sum and contains only primes below b. -/
structure Prefix (b m s : ℕ) : Prop where
  eq : s = ∑ d ∈ m.divisors, d
  lt : ∀ t : ℕ, t.Prime → t ∣ m → t<b

theorem Prefix.extend {m s b p j : ℕ} (h : Prefix b m s) (bp : b≤p) (hp : p.Prime) :
    Prefix (p+2) (m*p^j) (s*powerSum p j) := by
  have cp : m.Coprime (p^j) := (hp.coprime_iff_not_dvd.mpr (fun d => (not_lt.mpr bp) (h.lt _ hp d))).symm.pow_right _
  constructor
  · rw [cp.sum_divisors_mul,h.eq, ← ArithmeticFunction.sigma_one_apply (p^j),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,powerSum_eq_sum]
  · intro t tp dv
    rcases tp.dvd_mul.mp dv with d|d
    · have := h.lt _ tp d; omega
    · have := (Nat.prime_dvd_prime_iff_eq tp hp).mp (tp.dvd_of_dvd_pow d);omega

theorem Prefix.small {m s b n : ℕ} (h : Prefix b m s)
    (prim : ∀ d∈n.properDivisors,d.Deficient) (dv : m ∣ n) (lt : m<n) : s<2*m := by
  have defic := prim m (Nat.mem_properDivisors.mpr ⟨dv,lt⟩)
  rw [h.eq,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at defic
  omega

theorem bootstrap_bound {b m s i : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) : 9009 ≤ m ∧ (s+1152≤2*m ∨ 24 * ceiling m (s/(2*m-s)+1+1) 11 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 11)
    (le : m*t^e<220000000000) : bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have ub : t≤220000000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 693*C.p

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 4*n ∧ Covers C m.properDivisors n

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+g ≤ n) && grow g m t (n+d) d L

private theorem enlarge {C : Case} {g : ℕ} (gb : ∀ z ∈ C.gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers C S n) (h : grow g m t n last L = true) : Covers C m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def bank (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬p ∣ d))

private def bankOK (B : List ℕ) (m p : ℕ) :=
  (bank B p).Nodup ∧ (∀ d ∈ bank B p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible (bank B p) (r+j*p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK B m p) := by
  unfold bankOK; infer_instance

structure Seeded (C : Case) : Prop where
  lower : 13 ≤ C.p
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 2*(C.p+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,C.p], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (13 ≤ C.p) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 2*(C.p+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,C.p], bankOK ((L++D).take 12) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,safe,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,safe,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 4*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ [7,11,C.p]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 9≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨nd,facts,sh⟩ := bb p mem
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,?_,T,?_,?_,eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have x : z/p-v+9 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem reserve_at {C : Case} {p B a : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (size : 4*((a+3)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+3 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 3, z/p-(a+2)+i ∉ C.gaps := by
    by_cases h : z/p-(a+2) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+2-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+2-i≤a+2 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+3*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+2-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+2-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+2-i)=z/p-(a+2)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.p+2≤p) (size : 9009 ≤ B ∧ 24*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz; omega)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v,vb,out,T,hT,rsv,eT⟩ := reserve z (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powers {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) (e : ℕ) : Scaled C (A*p^e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ,←mul_assoc]
    exact lift (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

def case13 : Case := ⟨13,[2, 5, 6]⟩
def case17 : Case := ⟨17,[2, 5, 6]⟩
def case19 : Case := ⟨19,[2, 5, 6]⟩
def case23 : Case := ⟨23,[2, 5, 6]⟩
def case29 : Case := ⟨29,[2, 5, 6, 26]⟩
def case31 : Case := ⟨31,[2, 5, 6, 26]⟩
def case37 : Case := ⟨37,[2, 5, 6, 26]⟩
def case41 : Case := ⟨41,[2, 5, 6, 26]⟩
def case43 : Case := ⟨43,[2, 5, 6, 26]⟩
def case47 : Case := ⟨47,[2, 5, 6, 26]⟩
def case53 : Case := ⟨53,[2, 5, 6, 26, 59]⟩
def case59 : Case := ⟨59,[2, 5, 6, 26]⟩
def case61 : Case := ⟨61,[2, 5, 6, 26, 59]⟩
def case67 : Case := ⟨67,[2, 5, 6, 26, 59]⟩
def case71 : Case := ⟨71,[2, 5, 6, 26, 59]⟩
def case73 : Case := ⟨73,[2, 5, 6, 26, 59]⟩
def case79 : Case := ⟨79,[2, 5, 6, 26, 59]⟩
def case83 : Case := ⟨83,[2, 5, 6, 26, 59]⟩
def case89 : Case := ⟨89,[2, 5, 6, 26, 59]⟩
def casesList := [case23]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤11) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 9009 ≤ m ∧ 24*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 9009 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 24 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have hlen12 : xs.length + 1 ≤ 12 := by omega
    have h48 : m < 48 * t := by omega
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) hlen12]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 24 * t ≤ 24 * ceiling m (s/(2*m-s)+1+1) 11 := Nat.mul_le_mul_left 24 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.p+2≤b)
    (fit : TailFits b xs) (len : xs.length≤11)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower
    have tlow := ql.trans bt
    have powL : 9≤t^e := (show 9≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<220000000000 → bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possibleP (a c : ℕ) := ∃ r ∈ List.range 12, 3 ≤ r ∧
    693*a*pMin c r < 10^21 ∧
    1080*((a-1)*pDen c r) < 1001*(a*pNum c r)

instance (a c : ℕ) : Decidable (possibleP a c) := by unfold possibleP; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p i : ℕ} {xs : Coordinates}
    (pp : p.Prime) (ip : 0 < i)
    (len : 3 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::xs))
    (cap : 693*number ((p,i)::xs) < 10^21)
    (hi : 1080*number ((p,i)::xs) < 1001*divisorSum ((p,i)::xs))
    {a c : ℕ} (ap : 1 < a) (ac : 1 < c)
    (pl : a ≤ p) (fit : TailFits c xs) : possibleP a c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 693*(p^i*number xs) < 10^21 at cap
    have h1 : a*pMin c xs.length ≤ p^i*number xs :=
      Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p)) (pMin_le fit)
    have h2 : 693*a*pMin c xs.length = 693*(a*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 693 h1).trans_lt cap
  let ys := (p,i)::xs
  have low : (1080:ℚ)/1001 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 1001]; exact hi : 1080*number ys < divisorSum ys*1001)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (by omega : 0<a-1) (pDen_pos ac xs.length)
  have ub : (1080:ℚ)/1001 < (↑a*↑(pNum c xs.length))/(↑(a-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (1001:ℚ)] at ub
  exact_mod_cast ub

theorem chooseCase {p : ℕ} (hpeq : p = 23) :
    ∃ C ∈ casesList, p = C.p := by
  exact ⟨case23, by simp [casesList], hpeq⟩

theorem powerSum_lt_lim (p a : ℕ) (hp : 1 < p) : (p - 1) * powerSum p a < p * p^a := by
  have h : (p - 1) * powerSum p a + 1 = p^(a + 1) := by
    induction a with
    | zero => simp [powerSum]; omega
    | succ a ih =>
      rw [powerSum_succ_mul, mul_add, mul_one, pow_succ]
      have : (p - 1) * (p * powerSum p a) = p * ((p - 1) * powerSum p a) := by ring
      rw [this]
      have : (p - 1) + 1 = p := by omega
      nlinarith
  rw [pow_succ'] at h
  omega

theorem cofactor_facts {b q : ℕ} (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (h7b : 7 ∣ b)
    (hn : b*q < 10^21) (ha : (b*q).Abundant) (hprim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    n = 9 * 7^a7 * 11^a11 * number xs ∧
    0 < number xs ∧ 693 * number xs < 10^21 ∧ 1080 * number xs < 1001 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 9 * 7^a7 * 11^a11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons] at h
    change 3^2 * (7^a7 * (11^a11 * number xs)) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 2 * (powerSum 7 a7 * (powerSum 11 a11 * divisorSum xs)) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 2 = 13 by decide] at h
    linarith
  have abundant : 2 * (9 * 7^a7 * 11^a11 * number xs) <
      13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have cap : 693 * number xs < 10^21 := by
    have hle : 693 ≤ 9 * 7^a7 * 11^a11 := by nlinarith
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 1080 * number xs < 1001 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) ≤ (7 * 7^a7) * (11 * 11^a11) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 60)
    have h1 : 60 * (13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs) =
        13 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11)) * divisorSum xs := by ring
    have h2 : 13 * ((7 * 7^a7) * (11 * 11^a11)) * divisorSum xs =
        (7^a7 * 11^a11) * (1001 * divisorSum xs) := by ring
    have h3' : 60 * (2 * (9 * 7^a7 * 11^a11 * number xs)) =
        (7^a7 * 11^a11) * (1080 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 13 gprod)
    rw [h3', h1] at hmul
    have hlt := hmul.trans_le (hle.trans_eq h2)
    exact Nat.lt_of_mul_lt_mul_left hlt
  have half : 4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
    have bprop : b ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right b q,
      by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (by omega : 0 < b)⟩
    have bdef := hprim b bprop
    have bsig : ∑ d ∈ b.divisors, d < 2 * b := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at bdef
      omega
    have nsig : ∑ d ∈ n.divisors, d = (∑ d ∈ b.divisors, d) * (q + 1) := by
      dsimp only [n]
      rw [hcop.sum_divisors_mul, hq.divisors, Finset.sum_pair hq.ne_one.symm]
      ring
    have hq8 : 8 ≤ q := by
      have h7lt := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide, h7b, by omega⟩)
      omega
    have hdiff : (∑ d ∈ n.divisors, d) - 2 * n ≤ 2 * b := by
      rw [nsig]; dsimp only [n]; exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
    have h4 : 4 * (2 * b) ≤ b * q := by nlinarith
    exact (Nat.mul_le_mul_left 4 hdiff).trans h4
  exact ⟨nEq, mp, cap, low, sigmaEq, half⟩

theorem first_lift {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) :
    Scaled C (9*7^a7*11^a11*C.p^i) := by
  have bp : 0 < C.base := Nat.mul_pos (by decide) pp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    pp (small_reserve hm pp (by simp)) (i-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  rw [e7, e11, ep]
  unfold Case.base at sp
  convert sp using 1
  ring

theorem scan_extract {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (lt : 9*7^a7*11^a11*C.p^i*C.p^7 < 10^21) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    bootstrap 8 (C.p+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 7 (C.p+2) m s = true := by
  have pl := hm.lower
  have qpow : 0 < C.p^7 := by positivity
  have cap : (10^21-1)/C.p^7+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) (C.p^7); omega
  have small : 9*7^a7*11^a11*C.p^i < (10^21-1)/C.p^7+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have pp : 0 < C.p^i := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) b₀
  have b₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small b₁
  refine ⟨b₂, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) g₀
  have x := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 i t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (fit : TailFits (C.p+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (9*7^a7*11^a11*C.p^i*number ((t,e)::xs))) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  have pl := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.p+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h₃ := h.extend (j:=2) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have hp := h₁₁.extend (j:=i) (by omega : 11+2 ≤ C.p) pp
    simpa only [one_mul, show (3:ℕ)^2 = 9 by decide, show powerSum 3 2 = 13 by decide] using hp
  have cap : m*C.p^7 < 10^21 := by
    have lb := fit.1
    have pc : C.p^7 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.p ≤ t) 7).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 7 ≤ xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 ip cap
  have init := first_lift hm pp h7 h11 ip
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have vp : 13 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have h : 9009 ≤ m := by
      dsimp only [m]
      calc 9009 = 9 * 7 * 11 * 13 := by decide
        _ ≤ 9 * 7^a7 * 11^a11 * C.p^i := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 13*7 ≤ 13*powerSum 7 a7 := Nat.mul_le_mul_left 13 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 13*7*11 ≤ 13*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (13*powerSum 7 a7*powerSum 11 a11) (sPos pp.pos i)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [← mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v, hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u, hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p t i e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(p,i)::(t,e)::xs)
    (fit : TailFits 13 ((p,i)::(t,e)::xs)) (hpeq : p = 23) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 coords
  obtain ⟨pl, _, pp, _, ip, tl⟩ := fit
  obtain ⟨C, mem, rfl⟩ := chooseCase hpeq
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 9*7^(n.factorization 7)*11^(n.factorization 11)*C.p^i*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp h7 h11 ip tl rep ll lu zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3eq : b.factorization 3 = 2) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (hnd13 : ¬ 13 ∣ b) (hnd17 : ¬ 17 ∣ b) (hnd19 : ¬ 19 ∣ b) (hd23 : 23 ∣ b)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (hcard_lb : 11 ≤ (b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩
  have hq11 : 11 < q := largest 11 h11mem
  have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have h3n : 3 ∣ n := dvd_mul_of_dvd_left h3b _
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; omega
  obtain ⟨xs, coords, h13⟩ := primeCoordinates_693 odd h3n h5n h7n h11n
  have h3eq' : n.factorization 3 = 2 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq
  have h7pos : 0 < n.factorization 7 := ((show Nat.Prime 7 by decide).dvd_iff_one_le_factorization np.ne').mp h7n
  have h11pos : 0 < n.factorization 11 := ((show Nat.Prime 11 by decide).dvd_iff_one_le_factorization np.ne').mp h11n
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q ∣ b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no, hq.factorization]
    simp
  have qmem : (q, n.factorization q) ∈ xs := by
    have h : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega), np.ne'⟩, rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h | h
    · have := congrArg Prod.fst h; change q = 3 at this; omega
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change q = 7 at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change q = 11 at this; omega
        · exact h
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2).2
  have single := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 13 xs := tailFits_of_sorted (by decide) h13 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons, List.length_cons, List.length_cons] at h
    dsimp only [n] at h
    omega
  obtain _ | ⟨⟨p, i⟩, xs⟩ := xs
  · simp at len
  obtain _ | ⟨⟨t, e⟩, ys⟩ := xs
  · simp at len
  have hlen_lo : 7 ≤ ys.length + 1 := by
    have h := primeCoordinates_length n
    rw [coords] at h; simp only [List.length_cons] at h; dsimp only [n] at h; omega
  have hlen_hi : ys.length + 1 ≤ 11 := by
    by_contra! bad
    obtain ⟨_, _, cap, _, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos coords
    have ub := pMin_le tail
    have ld : 13 ≤ ((p,i)::(t,e)::ys).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 13) ld).trans ub
    have h693 := Nat.mul_le_mul_left 693 h
    have hbig : 10^21 ≤ 693 * pMin 13 13 := by decide +kernel
    omega
  have hp_eq : p = 23 := by
    have h23q : 23 < q := largest 23 (Nat.mem_primeFactors.mpr ⟨by decide, hd23, by omega⟩)
    have h13n : ¬ 13 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 13).dvd_mul.mp h with hb13 | hq13
      · exact hnd13 hb13
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq13; linarith
    have h17n : ¬ 17 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 17).dvd_mul.mp h with hb17 | hq17
      · exact hnd17 hb17
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq17; linarith
    have h19n : ¬ 19 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 19).dvd_mul.mp h with hb19 | hq19
      · exact hnd19 hb19
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq19; linarith
    have h23n : 23 ∣ n := dvd_mul_of_dvd_left hd23 q
    have h23m : (23, n.factorization 23) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h23n, odd.pos.ne'⟩, rfl⟩
    rw [coords] at h23m
    rcases List.mem_cons.mp h23m with h | h
    · exact absurd (congrArg Prod.fst h) (by simp)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · exact (congrArg Prod.fst h).symm
          · have hlt : p < 23 := (List.pairwise_cons.mp sorted).1 _ h
            have hge : 13 ≤ p := tail.1
            have hpm : (p, i) ∈ primeCoordinates n := by
              rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hppr : Nat.Prime p := (primeCoordinates_prime_pos hpm).1
            have hpdvd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpm).1
            have hpne13 : p ≠ 13 := fun h => h13n (h ▸ hpdvd)
            have hpne17 : p ≠ 17 := fun h => h17n (h ▸ hpdvd)
            have hpne19 : p ≠ 19 := fun h => h19n (h ▸ hpdvd)
            have hpne15 : p ≠ 15 := fun h => by subst h; exact absurd hppr (by decide)
            have hpne21 : p ≠ 21 := fun h => by subst h; exact absurd hppr (by decide)
            obtain ⟨k, hk⟩ := primeCoordinates_odd odd hpm
            clear h7b h11b hd23; omega
  exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos bound odd abundant primitive coords tail hp_eq single hlen_lo hlen_hi

set_option maxHeartbeats 40000000 in
private def seed23_pl : PLift (Seeded case23) := ⟨
  start (g:=6) (k:=68) (n:=4645) (last:=23)
    (L:=[1, 3, 7, 9, 11, 21, 23]) (D:=[33, 63, 69, 77, 99, 161, 207, 231, 253, 483, 693, 759, 1449]) (by decide +kernel)⟩
theorem seed23 : Seeded case23 := seed23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_8_pl : PLift (testOdd (bootStepPred 7 15939 29952) 2 25 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_8 : testOdd (bootStepPred 7 15939 29952) 2 25 = true := boot23_bodd_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bh1_11_pl : PLift ((Nat.ble 220000000000 462231 || bootstrap 7 (29+2) 462231 898560) = true) := ⟨by decide +kernel⟩
theorem boot23_bh1_11 : (Nat.ble 220000000000 462231 || bootstrap 7 (29+2) 462231 898560) = true := boot23_bh1_11_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bh2_12_pl : PLift (powLoop 29 220000000000 (bootstrap 7 (29+2)) 29 462231 898560 29952 = true) := ⟨by decide +kernel⟩
theorem boot23_bh2_12 : powLoop 29 220000000000 (bootstrap 7 (29+2)) 29 462231 898560 29952 = true := boot23_bh2_12_pl.down

theorem boot23_bpt29_10 : powLoop 29 220000000000 (bootstrap 7 (29+2)) 30 15939 29952 29952 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_bh1_11 boot23_bh2_12

theorem boot23_bodd_9 : testOdd (bootStepPred 7 15939 29952) 1 29 = true :=
  testOdd_one (or_right_true boot23_bpt29_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_13_pl : PLift (testOdd (bootStepPred 7 15939 29952) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_13 : testOdd (bootStepPred 7 15939 29952) 3 31 = true := boot23_bodd_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_14_pl : PLift (testOdd (bootStepPred 7 15939 29952) 2 37 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_14 : testOdd (bootStepPred 7 15939 29952) 2 37 = true := boot23_bodd_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_15_pl : PLift (testOdd (bootStepPred 7 15939 29952) 6 41 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_15 : testOdd (bootStepPred 7 15939 29952) 6 41 = true := boot23_bodd_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_16_pl : PLift (testOdd (bootStepPred 7 15939 29952) 42 53 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_16 : testOdd (bootStepPred 7 15939 29952) 42 53 = true := boot23_bodd_16_pl.down

theorem boot23_bcomb_17 : testOdd (bootStepPred 7 15939 29952) 3 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bodd_8 boot23_bodd_9

theorem boot23_bcomb_18 : testOdd (bootStepPred 7 15939 29952) 6 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_17 boot23_bodd_13

theorem boot23_bcomb_19 : testOdd (bootStepPred 7 15939 29952) 8 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_18 boot23_bodd_14

theorem boot23_bcomb_20 : testOdd (bootStepPred 7 15939 29952) 14 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_19 boot23_bodd_15

theorem boot23_bcomb_21 : testOdd (bootStepPred 7 15939 29952) 56 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_20 boot23_bodd_16

theorem boot23_b8_7 : bootstrap 8 (case23.p+2) 15939 29952 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot23_bcomb_21

theorem boot23_BL2h1_6 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 15939 || (bootBody case23) 15939 29952) = true :=
  or_right_true boot23_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_25_pl : PLift (testOdd (bootStepPred 7 366597 690144) 6 25 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_25 : testOdd (bootStepPred 7 366597 690144) 6 25 = true := boot23_bodd_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_26_pl : PLift (testOdd (bootStepPred 7 366597 690144) 18 37 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_26 : testOdd (bootStepPred 7 366597 690144) 18 37 = true := boot23_bodd_26_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_27_pl : PLift (testOdd (bootStepPred 7 366597 690144) 27 73 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_27 : testOdd (bootStepPred 7 366597 690144) 27 73 = true := boot23_bodd_27_pl.down

theorem boot23_bcomb_28 : testOdd (bootStepPred 7 366597 690144) 24 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bodd_25 boot23_bodd_26

theorem boot23_bcomb_29 : testOdd (bootStepPred 7 366597 690144) 51 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_28 boot23_bodd_27

theorem boot23_b8_24 : bootstrap 8 (case23.p+2) 366597 690144 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot23_bcomb_29

theorem boot23_BL2h1_23 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 366597 || (bootBody case23) 366597 690144) = true :=
  or_right_true boot23_b8_24

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_BL2h2_30_pl : PLift (powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 28 366597 690144 1248 = true) := ⟨by decide +kernel⟩
theorem boot23_BL2h2_30 : powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 28 366597 690144 1248 = true := boot23_BL2h2_30_pl.down

theorem boot23_BL2h2_22 : powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 29 15939 29952 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL2h1_23 boot23_BL2h2_30

theorem boot23_BL2_5 : powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 30 693 1248 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL2h1_6 boot23_BL2h2_22

theorem boot23_BL1h1_4 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 693 || (bootP case23) 693 1248) = true :=
  or_right_true boot23_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_36_pl : PLift (testOdd (bootStepPred 7 175329 331968) 3 25 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_36 : testOdd (bootStepPred 7 175329 331968) 3 25 = true := boot23_bodd_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_37_pl : PLift (testOdd (bootStepPred 7 175329 331968) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_37 : testOdd (bootStepPred 7 175329 331968) 3 31 = true := boot23_bodd_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_38_pl : PLift (testOdd (bootStepPred 7 175329 331968) 3 37 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_38 : testOdd (bootStepPred 7 175329 331968) 3 37 = true := boot23_bodd_38_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_39_pl : PLift (testOdd (bootStepPred 7 175329 331968) 9 43 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_39 : testOdd (bootStepPred 7 175329 331968) 9 43 = true := boot23_bodd_39_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_40_pl : PLift (testOdd (bootStepPred 7 175329 331968) 36 61 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_40 : testOdd (bootStepPred 7 175329 331968) 36 61 = true := boot23_bodd_40_pl.down

theorem boot23_bcomb_41 : testOdd (bootStepPred 7 175329 331968) 6 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bodd_36 boot23_bodd_37

theorem boot23_bcomb_42 : testOdd (bootStepPred 7 175329 331968) 9 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_41 boot23_bodd_38

theorem boot23_bcomb_43 : testOdd (bootStepPred 7 175329 331968) 18 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_42 boot23_bodd_39

theorem boot23_bcomb_44 : testOdd (bootStepPred 7 175329 331968) 54 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_43 boot23_bodd_40

theorem boot23_b8_35 : bootstrap 8 (case23.p+2) 175329 331968 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot23_bcomb_44

theorem boot23_BL2h1_34 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 175329 || (bootBody case23) 175329 331968) = true :=
  or_right_true boot23_b8_35

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_BL2h2_45_pl : PLift (powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 29 175329 331968 13832 = true) := ⟨by decide +kernel⟩
theorem boot23_BL2h2_45 : powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 29 175329 331968 13832 = true := boot23_BL2h2_45_pl.down

theorem boot23_BL2_33 : powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 30 7623 13832 13832 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL2h1_34 boot23_BL2h2_45

theorem boot23_BL1h1_32 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 7623 || (bootP case23) 7623 13832) = true :=
  or_right_true boot23_BL2_33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_BL1h2_46_pl : PLift (powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 28 7623 13832 104 = true) := ⟨by decide +kernel⟩
theorem boot23_BL1h2_46 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 28 7623 13832 104 = true := boot23_BL1h2_46_pl.down

theorem boot23_BL1h2_31 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 29 693 1248 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL1h1_32 boot23_BL1h2_46

theorem boot23_BL1_3 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL1h1_4 boot23_BL1h2_31

theorem boot23_BL0h1_2 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 63 || (boot11 case23) 63 104) = true :=
  or_right_true boot23_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_54_pl : PLift (testOdd (bootStepPred 7 111573 213408) 3 25 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_54 : testOdd (bootStepPred 7 111573 213408) 3 25 = true := boot23_bodd_54_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_55_pl : PLift (testOdd (bootStepPred 7 111573 213408) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_55 : testOdd (bootStepPred 7 111573 213408) 3 31 = true := boot23_bodd_55_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_56_pl : PLift (testOdd (bootStepPred 7 111573 213408) 2 37 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_56 : testOdd (bootStepPred 7 111573 213408) 2 37 = true := boot23_bodd_56_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_57_pl : PLift (testOdd (bootStepPred 7 111573 213408) 1 41 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_57 : testOdd (bootStepPred 7 111573 213408) 1 41 = true := boot23_bodd_57_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_58_pl : PLift (testOdd (bootStepPred 7 111573 213408) 2 43 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_58 : testOdd (bootStepPred 7 111573 213408) 2 43 = true := boot23_bodd_58_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_59_pl : PLift (testOdd (bootStepPred 7 111573 213408) 6 47 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_59 : testOdd (bootStepPred 7 111573 213408) 6 47 = true := boot23_bodd_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_60_pl : PLift (testOdd (bootStepPred 7 111573 213408) 6 59 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_60 : testOdd (bootStepPred 7 111573 213408) 6 59 = true := boot23_bodd_60_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_bodd_61_pl : PLift (testOdd (bootStepPred 7 111573 213408) 45 71 = true) := ⟨by decide +kernel⟩
theorem boot23_bodd_61 : testOdd (bootStepPred 7 111573 213408) 45 71 = true := boot23_bodd_61_pl.down

theorem boot23_bcomb_62 : testOdd (bootStepPred 7 111573 213408) 6 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bodd_54 boot23_bodd_55

theorem boot23_bcomb_63 : testOdd (bootStepPred 7 111573 213408) 8 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_62 boot23_bodd_56

theorem boot23_bcomb_64 : testOdd (bootStepPred 7 111573 213408) 9 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_63 boot23_bodd_57

theorem boot23_bcomb_65 : testOdd (bootStepPred 7 111573 213408) 11 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_64 boot23_bodd_58

theorem boot23_bcomb_66 : testOdd (bootStepPred 7 111573 213408) 17 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_65 boot23_bodd_59

theorem boot23_bcomb_67 : testOdd (bootStepPred 7 111573 213408) 23 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_66 boot23_bodd_60

theorem boot23_bcomb_68 : testOdd (bootStepPred 7 111573 213408) 68 25 = true :=
  testOdd_split_eq (by decide) (by decide) boot23_bcomb_67 boot23_bodd_61

theorem boot23_b8_53 : bootstrap 8 (case23.p+2) 111573 213408 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot23_bcomb_68

theorem boot23_BL2h1_52 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 111573 || (bootBody case23) 111573 213408) = true :=
  or_right_true boot23_b8_53

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_BL2h2_69_pl : PLift (powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 29 111573 213408 8892 = true) := ⟨by decide +kernel⟩
theorem boot23_BL2h2_69 : powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 29 111573 213408 8892 = true := boot23_BL2h2_69_pl.down

theorem boot23_BL2_51 : powLoop case23.p ((10^21-1)/(case23.p^7)+1) (bootBody case23) 30 4851 8892 8892 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL2h1_52 boot23_BL2h2_69

theorem boot23_BL1h1_50 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 4851 || (bootP case23) 4851 8892) = true :=
  or_right_true boot23_BL2_51

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_BL1h1_71_pl : PLift ((Nat.ble ((10^21-1)/(case23.p^7)+1) 53361 || (bootP case23) 53361 98553) = true) := ⟨by decide +kernel⟩
theorem boot23_BL1h1_71 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 53361 || (bootP case23) 53361 98553) = true := boot23_BL1h1_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_BL1h2_72_pl : PLift (powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 28 53361 98553 741 = true) := ⟨by decide +kernel⟩
theorem boot23_BL1h2_72 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 28 53361 98553 741 = true := boot23_BL1h2_72_pl.down

theorem boot23_BL1h2_70 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 29 4851 8892 741 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL1h1_71 boot23_BL1h2_72

theorem boot23_BL1_49 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 30 441 741 741 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL1h1_50 boot23_BL1h2_70

theorem boot23_BL0h1_48 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 441 || (boot11 case23) 441 741) = true :=
  or_right_true boot23_BL1_49

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_BL1h1_76_pl : PLift ((Nat.ble ((10^21-1)/(case23.p^7)+1) 33957 || (bootP case23) 33957 62400) = true) := ⟨by decide +kernel⟩
theorem boot23_BL1h1_76 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 33957 || (bootP case23) 33957 62400) = true := boot23_BL1h1_76_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_BL1h2_77_pl : PLift (powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 29 33957 62400 5200 = true) := ⟨by decide +kernel⟩
theorem boot23_BL1h2_77 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 29 33957 62400 5200 = true := boot23_BL1h2_77_pl.down

theorem boot23_BL1_75 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (bootP case23) 30 3087 5200 5200 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL1h1_76 boot23_BL1h2_77

theorem boot23_BL0h1_74 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 3087 || (boot11 case23) 3087 5200) = true :=
  or_right_true boot23_BL1_75

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot23_BL0h2_78_pl : PLift (powLoop 7 ((10^21-1)/(case23.p^7)+1) (boot11 case23) 27 3087 5200 13 = true) := ⟨by decide +kernel⟩
theorem boot23_BL0h2_78 : powLoop 7 ((10^21-1)/(case23.p^7)+1) (boot11 case23) 27 3087 5200 13 = true := boot23_BL0h2_78_pl.down

theorem boot23_BL0h2_73 : powLoop 7 ((10^21-1)/(case23.p^7)+1) (boot11 case23) 28 441 741 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL0h1_74 boot23_BL0h2_78

theorem boot23_BL0h2_47 : powLoop 7 ((10^21-1)/(case23.p^7)+1) (boot11 case23) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL0h1_48 boot23_BL0h2_73

theorem boot23_btop_1 : powLoop 7 ((10^21-1)/(case23.p^7)+1) (boot11 case23) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot23_BL0h1_2 boot23_BL0h2_47

theorem boot23 : scanBoot case23 = true := boot23_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_2_1_pl : PLift (scanGap1 case23 2 = true) := ⟨by decide +kernel⟩
theorem gap23_2_1 : scanGap1 case23 2 = true := gap23_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_2_2_pl : PLift (scanGap2 case23 2 = true) := ⟨by decide +kernel⟩
theorem gap23_2_2 : scanGap2 case23 2 = true := gap23_2_2_pl.down

theorem gap23_2 : scanGap case23 2 = true := powers_split gap23_2_1 gap23_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_5_1_pl : PLift (scanGap1 case23 5 = true) := ⟨by decide +kernel⟩
theorem gap23_5_1 : scanGap1 case23 5 = true := gap23_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_5_2_pl : PLift (scanGap2 case23 5 = true) := ⟨by decide +kernel⟩
theorem gap23_5_2 : scanGap2 case23 5 = true := gap23_5_2_pl.down

theorem gap23_5 : scanGap case23 5 = true := powers_split gap23_5_1 gap23_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_6_GL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case23.p^7)+1) 693 || (gapP case23 6) 693 1248) = true) := ⟨by decide +kernel⟩
theorem gap23_6_GL1h1_4 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 693 || (gapP case23 6) 693 1248) = true := gap23_6_GL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_6_GL1h2_5_pl : PLift (powLoop 11 ((10^21-1)/(case23.p^7)+1) (gapP case23 6) 29 693 1248 104 = true) := ⟨by decide +kernel⟩
theorem gap23_6_GL1h2_5 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (gapP case23 6) 29 693 1248 104 = true := gap23_6_GL1h2_5_pl.down

theorem gap23_6_GL1_3 : powLoop 11 ((10^21-1)/(case23.p^7)+1) (gapP case23 6) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap23_6_GL1h1_4 gap23_6_GL1h2_5

theorem gap23_6_GL0h1_2 : (Nat.ble ((10^21-1)/(case23.p^7)+1) 63 || (gap11 case23 6) 63 104) = true :=
  or_right_true gap23_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap23_6_GL0h2_6_pl : PLift (powLoop 7 ((10^21-1)/(case23.p^7)+1) (gap11 case23 6) 29 63 104 13 = true) := ⟨by decide +kernel⟩
theorem gap23_6_GL0h2_6 : powLoop 7 ((10^21-1)/(case23.p^7)+1) (gap11 case23 6) 29 63 104 13 = true := gap23_6_GL0h2_6_pl.down

theorem gap23_6_gtop_1 : powLoop 7 ((10^21-1)/(case23.p^7)+1) (gap11 case23 6) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap23_6_GL0h1_2 gap23_6_GL0h2_6

theorem gap23_6 : scanGap case23 6 = true := gap23_6_gtop_1

theorem scan23 : ScanOK case23 := ⟨boot23, fun z hz => by
  simp only [case23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact gap23_2
  · exact gap23_5
  · exact gap23_6
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed23, scan23⟩, by simp⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T, sub, s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.cast_sum, s, Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T, ?_, val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd, ?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.NineSevenElevenSieve

theorem omaChildProof0 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro b q h3eq h5b hcard h7b h11b hnd13 hnd17 hnd19 hd23 hb hq _hq3 hcop largest _n bound odd abundant primitive _three _many _E _P _R _G _gap _dvd _pos _cover
  exact OMA.NineSevenElevenSieve.filtered abundant (OMA.NineSevenElevenSieve.represent OMA.NineSevenElevenSieve.verified
    b q hb hq hcop largest h3eq h5b h7b h11b hnd13 hnd17 hnd19 hd23 bound odd abundant primitive hcard)

end

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4: v_3=2, 5∤, 7∣, 11∣, omega >= 11
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/-! The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 220000000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.NineSevenElevenSieveChild1
open Finset
abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

def LastSingle : Coordinates → Prop
  | [] => True
  | [x] => x.2 = 1
  | _ :: y :: ys => LastSingle (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      simpa [tailMinimum, number] using hpq.trans (Nat.le_self_pow he.ne' q)
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht)
      exact Nat.mul_le_mul first rest

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if primeTest p then p else advance fuel (p+1)

theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((primeTest_true p).mpr prime)
      exact ih (by omega)

theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

def pMin : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q*pMin (q+1) r

theorem pMin_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    pMin p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [pMin,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have base := lower.trans (Nat.le_self_pow positive.ne' q)
    have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact Nat.mul_le_mul base tail

def pCeil : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*pCeil (q+1) r

theorem pCeil_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ pCeil p r := by
  induction r generalizing p with
  | zero => simp [pCeil]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_pCeil {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ pCeil p xs.length := by
  induction xs generalizing p with
  | nil => simp [pCeil]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

def pNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * pNum (q+1) r

def pDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * pDen (q+1) r

theorem pDen_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<pDen p r := by
  induction r generalizing p with
  | zero => simp [pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem pCeil_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    pCeil p r = (pNum p r : ℚ) / pDen p r := by
  induction r generalizing p with
  | zero => simp [pCeil,pNum,pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [pCeil,pNum,pDen]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)]; rfl


theorem pMin_mono_length {p : ℕ} (hp : 1 ≤ p) : Monotone (pMin p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r generalizing p with
  | zero =>
    simp only [pMin, mul_one]
    exact hp.trans (advance_ge p 32)
  | succ r ih =>
    simp only [pMin]
    exact Nat.mul_le_mul_left _ (ih (by omega))

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

theorem primeCoordinates_693 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: xs ∧
      ∀ x ∈ xs, 13 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have ht3 (p : ℕ) (hp' : p ∈ t3) : 13 ≤ p := by
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := fun p hp' => (by decide : 11 ≤ 13).trans (ht3 p hp')
  have hlo7 : ∀ p ∈ t2, 7 ≤ p := by
    intro p hp'; by_cases h : p = 11; · omega
    exact (by decide : 7 ≤ 11).trans (hlo11 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  have hlo3 : ∀ p ∈ t1, 3 ≤ p := by
    intro p hp'; by_cases h : p = 7; · omega
    exact (by decide : 3 ≤ 7).trans (hlo7 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  refine ⟨t3.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp3, Finset.sort_insert (· ≤ ·) hlo3 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h7t1, Finset.sort_insert (· ≤ ·) hlo7 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h11t2, Finset.sort_insert (· ≤ ·) hlo11 (Finset.notMem_erase _ _)]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ht3 p ((Finset.mem_sort (· ≤ ·)).mp hp)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem lastSingle_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : e=1) : LastSingle xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastSingle,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

private theorem beq_false_iff {a b : ℕ} : (Nat.beq a b = false) ↔ a ≠ b :=
  ⟨fun h hab => by subst hab; exact Bool.noConfusion (h.symm.trans (Nat.beq_refl a)),
   fun h => Bool.eq_false_iff.mpr (fun ht => h (Nat.beq_eq.mp ht))⟩

def multiplier (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if Nat.beq (m%n) 0 then 1 else
    let u := multiplier (m%n) n k
    m - m*u/n

def sieve (m s z : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  !(Nat.beq (z % Nat.gcd (2*m) s) 0) ||
  (let c := multiplier (2*m) s 105
   let a := (c*(2*m))%s
   let b := (c*z)%s
   (Nat.blt 0 a && Nat.blt 0 b) && next a b ((a*(10^21/m)+b)/s))


def powLoop (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, m, s, s₀ =>
    let x := m*p
    let y := s*p+s₀
    Nat.ble cap x || (f x y && powLoop p cap f k x y s₀)

def powers (p cap m s : ℕ) (f : ℕ → ℕ → Bool) : Bool := powLoop p cap f 30 m s s

theorem powers_split {p cap m s : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s)) = true)
    (h2 : powLoop p cap f 29 (m*p) (s*p + s) s = true) :
    powers p cap m s f = true := by
  rw [powers, powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩
def ceiling (m u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if Nat.blt (m*(i*u)^(i+1)) (10^21) then (i+1)*u else ceiling m u i

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]

def hasSmallFactor (lim y : ℕ) : Bool :=
  smallPrimes.any fun q => Nat.ble q lim && Nat.beq (y % q) 0

def rough (p : ℕ) : Bool :=
  !(Nat.beq (p % 3) 0) && !(Nat.beq (p % 5) 0) && !(Nat.beq (p % 7) 0) &&
  (Nat.ble p 101 ||
    (!(Nat.beq (p % 11) 0) && !(Nat.beq (p % 13) 0) && !(Nat.beq (p % 17) 0) &&
     !(Nat.beq (p % 19) 0) && !(Nat.beq (p % 23) 0) && !(Nat.beq (p % 29) 0) &&
     !(Nat.beq (p % 31) 0) && !(Nat.beq (p % 37) 0) && !(Nat.beq (p % 41) 0) &&
     !(Nat.beq (p % 43) 0) && !(Nat.beq (p % 47) 0) && !(Nat.beq (p % 53) 0) &&
     !(Nat.beq (p % 59) 0) && !(Nat.beq (p % 61) 0) && !(Nat.beq (p % 67) 0) &&
     !(Nat.beq (p % 71) 0) && !(Nat.beq (p % 73) 0) && !(Nat.beq (p % 79) 0) &&
     !(Nat.beq (p % 83) 0) && !(Nat.beq (p % 89) 0) && !(Nat.beq (p % 97) 0) &&
     !(Nat.beq (p % 101) 0)))

def testOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, t => f t && testOdd f k (t + 2)

def testRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  let s := if Nat.beq (lo % 2) 1 then lo else lo + 1
  testOdd f ((hi - s + 1) / 2) s

def noSuffix (s lo a b top : ℕ) : Bool :=
  Nat.ble top 4 && (List.range top).all fun j =>
    let y := (s*(j+1)-b)/a
    Nat.blt y (lo*lo) || hasSmallFactor (min (lo-1) 101) y

def step (z minRem : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 11) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, minRem, q, m, s =>
    if Nat.beq k 0 then
      Nat.ble (2*m) s ||
      (let d := 2*m - s
       Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d)))
    else
      step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    bootstrap 8 (C.p+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true

theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

theorem powLoop_split_eq {p cap k k1 m s s₀ m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * p = m1) (hs : s * p + s₀ = s1)
    (h1 : (Nat.ble cap m1 || f m1 s1) = true)
    (h2 : powLoop p cap f k m1 s1 s₀ = true) :
    powLoop p cap f k1 m s s₀ = true := by
  subst hk; subst hm; subst hs; exact powLoop_split h1 h2

theorem or_right_true {a b : Bool} (hb : b = true) : (a || b) = true := by
  simp [hb]

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa [testOdd] using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, testOdd]
    rw [testOdd, Bool.and_eq_true] at h1
    rw [Bool.and_eq_true]
    exact ⟨h1.1, ih h1.2 (by simpa [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2)⟩

theorem testOdd_split_eq {f : ℕ → Bool} {a b c s s2 : ℕ}
    (hc : a + b = c) (hs : s + 2 * a = s2)
    (h1 : testOdd f a s = true) (h2 : testOdd f b s2 = true) :
    testOdd f c s = true := by
  subst hc; subst hs; exact testOdd_split h1 h2

theorem testOdd_one {f : ℕ → Bool} {s : ℕ} (h : f s = true) :
    testOdd f 1 s = true := by
  simp [testOdd, h]

def bootBody (C : Case) (m s : ℕ) : Bool :=
  bootstrap 8 (C.p+2) m s

def bootP (C : Case) (m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (bootBody C)

def boot11 (C : Case) (m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (bootP C)

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def gapP (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (gapBody C z)

def gap11 (C : Case) (z m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (gapP C z)

def bootStepPred (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))

theorem boot_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11) - start + 1) / 2) = count)
    (hodd : testOdd (bootStepPred i m s) count start = true) :
    bootstrap (i + 1) b m s = true := by
  have hr : testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11))
      (fun t => !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold bootstrap
  rw [hpre, hr]
  simp

def walkStepPred (z k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))

theorem walk_from_testOdd {z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hst : (if Nat.beq ((max q (s/(2*m-s)+1)) % 2) 1 then max q (s/(2*m-s)+1) else max q (s/(2*m-s)+1) + 1) = start)
    (hcnt : ((ceiling m (s/(2*m-s)+1+1) 11 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z (k+1) minRem m s) count start = true) :
    walk z (k + 2) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 11)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z (k+1) (minRem - 1) (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk
  change step z minRem (walk z (k+1) (minRem - 1)) q m s = true
  unfold step
  dsimp only
  rw [hhead, hr]
  simp

theorem sieve_sound {m s z y : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (ob : sieve m s z next = true)
    (hm : 0 < m) (hs : 0 < s) (lt : m*y < 10^21) (dv : s ∣ 2*(m*y)+z) :
    ∃ a b top j : ℕ, next a b top = true ∧ j < top ∧ (s*(j+1)-b)/a = y := by
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_false_iff,Nat.blt_eq] at ob
  rcases ob with bad|⟨⟨ap,bp⟩,rest⟩
  · exfalso
    apply bad
    have aux := (Nat.gcd_dvd_right (2*m) s).trans dv
    rw [← mul_assoc 2] at aux
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) s) y)).mpr aux)
  let c := multiplier (2*m) s 105
  let a := (c*(2*m))%s
  let b := (c*z)%s
  change 0 < a at ap
  change 0 < b at bp
  have hm' : s ∣ a*y+b := by
    have h := dvd_mul_of_dvd_right dv c
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
      Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h
  obtain ⟨j,ej⟩ := hm'
  have xu : y ≤ 10^21/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact lt.le)
  have jl : 1 ≤ j := by by_contra! hj; rw [show j=0 by omega,mul_zero] at ej; omega
  have ju : j ≤ (a*(10^21/m)+b)/s := (Nat.le_div_iff_mul_le hs).mpr (by
    rw [mul_comm,← ej]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ xu) _)
  refine ⟨a,b,(a*(10^21/m)+b)/s,j-1,rest,by omega,?_⟩
  rw [show j-1+1=j by omega,← ej, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap]

theorem sPos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; exact Nat.add_pos_right _ (pow_pos hp _)
theorem pow_le_sum (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact Nat.le_add_left ..

theorem tail_pos {b : ℕ} {xs : Coordinates} (fit : TailFits b xs) : 0 < number xs := by
  induction xs generalizing b with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    exact Nat.mul_pos (pow_pos fit.2.2.1.pos _) (ih fit.2.2.2.2.2)

theorem sum_large (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.mul_le_mul (pow_le_sum x.1 x.2) ih

theorem strict_sum {p e b : ℕ} {xs : Coordinates} (fit : TailFits b ((p,e)::xs)) :
    number ((p,e)::xs) < divisorSum ((p,e)::xs) := by
  obtain ⟨_,_,pr,_,ep,tl⟩ := fit
  cases e with
  | zero => omega
  | succ e =>
    have lt : p^(e+1) < powerSum p (e+1) := Nat.lt_add_of_pos_left (sPos pr.pos e)
    exact (Nat.mul_lt_mul_of_pos_right lt (tail_pos tl)).trans_le
      (Nat.mul_le_mul_left _ (sum_large xs))

/-- Compare each geometric factor with p/(p-1), then sum the losses. -/
theorem slope {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
  induction xs generalizing p with
  | nil => simp [number, divisorSum]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨pt,_,_,_,_,tl⟩ := fit
    have h : p * powerSum t e ≤ p*t^e + powerSum t e := by
      have eq := powerSum_succ_mul t e
      rw [powerSum,pow_succ] at eq
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le pt
      nlinarith only [eq, Nat.mul_le_mul_left k (pow_le_sum t e),
        congrArg (fun v => v * powerSum t e) ek,congrArg (fun v => v * t^e) ek]
    have ht : p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
      have sub : TailFits p xs := by
        cases xs with
        | nil => trivial
        | cons x xs => obtain ⟨u,f⟩ := x; exact ⟨by have := tl.1; omega,tl.2⟩
      exact ih sub
    change p*(powerSum t e*divisorSum xs) ≤ p*(t^e*number xs) + (xs.length+1)*(powerSum t e*divisorSum xs)
    nlinarith only [Nat.mul_le_mul_right (divisorSum xs) h, Nat.mul_le_mul_left (t^e) ht,
      Nat.mul_le_mul_right (xs.length*divisorSum xs) (pow_le_sum t e)]

theorem next_bound {m s b t e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (defic : s < 2*m)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) :
    (2*m-s)*t < 2*m*(xs.length+1) := by
  have r := slope (p:=t) (xs:=(t,e)::xs) ⟨le_rfl,fit.2⟩
  rw [List.length_cons] at r
  have h := Nat.mul_lt_mul_of_pos_left ab fit.2.2.1.pos
  have hs := Nat.mul_le_mul_left (2*m) r
  suffices hb : (2*m-s)*t*divisorSum ((t,e)::xs)<2*m*(xs.length+1)*divisorSum ((t,e)::xs) from
    Nat.lt_of_mul_lt_mul_right hb
  nlinarith only [h,hs,congrArg (fun x => x*t*divisorSum ((t,e)::xs)) (Nat.sub_add_cancel defic.le)]

theorem pow_loop {k p cap s₀ m₀ d e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (low : d<e) (hi : e≤d+k) (bound : m₀*p^e < cap)
    (ok : powLoop p cap f k (m₀*p^d) (s₀*powerSum p d) s₀ = true) :
    f (m₀*p^e) (s₀*powerSum p e) = true := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have lt : m₀*p^(d+1) < cap :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp low)).trans_lt bound
    rw [powLoop, mul_assoc m₀, ← pow_succ, show s₀*powerSum p d*p+s₀ = s₀*powerSum p (d+1) by
      rw [powerSum_succ_mul]; ring] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,not_le.mpr lt,false_or] at ok
    rcases (show d+1≤e from low).eq_or_lt with h|h
    · simpa only [h] using ok.1
    · exact ih h (by omega) ok.2

theorem powers_sound {p cap m s e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 5≤p) (ep : 0<e) (mp : 0 < m) (capH : cap≤10^21) (ub : m*p^e<cap)
    (ok : powers p cap m s f = true) : f (m*p^e) (s*powerSum p e) = true := by
  have eu : e ≤ 30 := by
    by_contra! bad
    have lt : 5^31 ≤ m*p^e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0<p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬5^31<10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k:=30) (d:=0) (f:=f) (by omega) ep eu ub
  simpa [powers, powerSum] using ok

theorem hasSmallFactor_sound {lim y : ℕ} (h : hasSmallFactor lim y = true) :
    ¬ y.Coprime lim.factorial := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨q, hqm, hqle, hqmod⟩ := h
  have hqp : q.Prime := by
    revert hqm
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  have hqd1 : q ∣ y := Nat.dvd_of_mod_eq_zero hqmod
  have hqd2 : q ∣ lim.factorial := hqp.dvd_factorial.mpr hqle
  intro hcop
  have h1 := Nat.dvd_gcd hqd1 hqd2
  rw [hcop.gcd_eq_one] at h1
  exact hqp.not_dvd_one h1

theorem not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    (!(Nat.beq (p % q) 0)) = true := by
  simp only [Bool.not_eq_true', beq_false_iff]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

theorem rough_sound {p : ℕ} (hp : p.Prime) (lb : 7 < p) : rough p = true := by
  unfold rough
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨not_mod_zero_of_prime hp (by decide) (by omega),
            not_mod_zero_of_prime hp (by decide) (by omega)⟩,
            not_mod_zero_of_prime hp (by decide) (by omega)⟩, ?_⟩
  by_cases h101 : p ≤ 101
  · exact Or.inl h101
  · right
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      not_mod_zero_of_prime hp (by decide) (by omega),
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩

theorem ceiling_bound {t m u l k : ℕ} (lk : l≤k)
    (tp : 0 < t) (size : m*t^l<10^21) (lt : t<l*u) : t<ceiling m u k := by
  induction k generalizing l with
  | zero => simp only [show l=0 by omega,zero_mul] at lt;omega
  | succ k ih =>
    rw [ceiling]
    simp only [Nat.blt_eq]
    split
    · exact lt.trans_le (Nat.mul_le_mul_right u lk)
    · rename_i bad
      by_cases h : l≤k
      · exact ih h size lt
      have eq : l=k+1 := by omega
      subst l
      have hl : t<k*u := by
        by_contra! h
        exact bad ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left h _)).trans_lt size)
      apply ih (l:=k) le_rfl _ hl
      exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right tp (Nat.le_succ _))).trans_lt size

theorem power_lower {p e b : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ []) :
    (p+1)*p^e*number xs < divisorSum ((p,e+1)::xs) := by
  change _ < powerSum p (e+1)*divisorSum xs
  have le : (p+1)*p^e ≤ powerSum p (e+1) := by
    rw [powerSum, pow_succ];nlinarith only [pow_le_sum p e]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨q,f⟩ := x
    exact (Nat.mul_lt_mul_of_pos_left (strict_sum fit.2.2.2.2.2) (by have := fit.2.2.1.pos; positivity : 0<(p+1)*p^e)).trans_le (Nat.mul_le_mul_right _ le)

theorem first_lower {p e b s m z : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ [])
    (sz : z<s) (eq : s*divisorSum ((p,e+1)::xs) = 2*(m*number ((p,e+1)::xs))+z) :
    s<2*m ∧ s/(2*m-s)+1≤p := by
  have lower := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (power_lower fit ne))
  rw [eq,Nat.succ_eq_add_one,mul_add,mul_one, number_cons] at lower
  dsimp only at lower
  have pl : s*(p+1)<2*m*p := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (p^e*number xs) bad
    rw [pow_succ] at lower
    nlinarith only [lower,sz,v]
  have lt : s<2*m := by nlinarith only [pl, Nat.zero_le s]
  refine ⟨lt, (Nat.div_lt_iff_lt_mul (by omega : 0<2*m-s)).mpr ?_⟩
  nlinarith only [pl, congrArg (fun x => p*x) (Nat.sub_add_cancel lt.le)]

theorem power_min {b p e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e)::xs)) :
    p^(xs.length+1) ≤ number ((p,e)::xs) := by
  induction xs generalizing b p e with
  | nil => simpa [number] using Nat.le_self_pow fit.2.2.2.2.1.ne' p
  | cons x xs ih =>
    obtain ⟨t,k⟩ := x
    have ht := fit.2.2.2.2.2
    have tb := ht.1
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
      ((Nat.pow_le_pow_left (by omega : p≤t) _).trans (ih ht))

theorem single_upper {m s t b e r : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs))
    (df : s<2*m) (er : r=xs.length+1) : t < r*(s/(2*m-s)+1+1) ∧ (r=1 → t ≤ s / (2*m-s)+1) := by
  have bound := next_bound fit df ab
  rw [←er] at bound
  have dp : 0<2*m-s := by omega
  have v : s < (s/(2*m-s)+1)*(2*m-s) := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have q : 2*m < (s/(2*m-s)+1+1)*(2*m-s) := by rw [add_mul,one_mul];omega
  have u := bound.trans (Nat.mul_lt_mul_of_pos_right q (by omega : 0<r))
  have l : t < r*(s/(2*m-s)+1+1) := by
    have e : (s/(2*m-s)+1+1)*(2*m-s)*r=(2*m-s)*(r*(s/(2*m-s)+1+1)) := by ring
    rw [e] at u
    exact Nat.lt_of_mul_lt_mul_left u
  exact ⟨l,fun hr => by rw [hr,one_mul] at l;omega⟩

theorem testOdd_sound {f : ℕ → Bool} {k s t : ℕ} (ok : testOdd f k s = true)
    (hs : s % 2 = 1) (ht : t % 2 = 1) (lb : s ≤ t) (ub : t < s + 2 * k) : f t = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testOdd, Bool.and_eq_true] at ok
    by_cases heq : t = s
    · exact heq ▸ ok.1
    · exact ih ok.2 (by omega) (by omega) (by omega)

theorem range_sound {lo hi t : ℕ} {f : ℕ → Bool} (ok : testRange lo hi f = true)
    (ht : Odd t) (lb : lo ≤ t) (ub : t < hi) : f t = true := by
  obtain ⟨m, hm⟩ := ht
  have htm : t % 2 = 1 := by omega
  unfold testRange at ok
  dsimp only at ok
  split at ok
  · rename_i h
    have hsm : lo % 2 = 1 := Nat.beq_eq.mp h
    exact testOdd_sound ok hsm htm lb (by omega)
  · rename_i h
    have hsm : lo % 2 ≠ 1 := fun h1 => h (Nat.beq_eq.mpr h1)
    exact testOdd_sound ok (by omega) htm (by omega) (by omega)

theorem coprime_suffix {b d : ℕ} {xs : Coordinates} (fit : TailFits b xs) (lt : d < b) :
    (number xs).Coprime d.factorial := by
  induction xs generalizing b with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨bt,_,tp,_,_,tl⟩ := fit
    have cp := tp.coprime_iff_not_dvd.mpr (fun dv : t ∣ d.factorial => (lt.trans_le bt).not_ge (tp.dvd_factorial.mp dv))
    rw [number_cons]
    exact (cp.pow_left _).mul_left (ih tl (by omega))

theorem walk_sound {z k minRem b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k minRem b m s = true) (hmin : minRem ≤ xs.length+1) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤11) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing minRem b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    cases xs with
    | nil =>
      have ep1 : e=1 := rep
      subst e
      simp only [divisorSum,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,pow_one,powerSum,zero_add] at eq lt
      have df : s<2*m := by
        by_contra! bad
        nlinarith only [eq,sz,Nat.mul_le_mul_right t bad]
      have prod : s-z = t*(2*m-s) := by
        have h := congrArg (fun x => t*x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s-z)/(2*m-s) = t := by rw [prod,Nat.mul_div_cancel _ (by omega : 0<2*m-s)]
      have rem : (s-z)%(2*m-s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod,mul_comm]⟩
      simp only [List.length_nil] at hmin
      by_cases hk : k = 0
      · subst hk
        simp only [walk, Nat.beq_refl, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
          Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
      · simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
    | cons x xs =>
      have hk : k ≠ 0 := by simp only [List.length_cons] at fuel; omega
      simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
      obtain ⟨p,j⟩ := x
      obtain ⟨df,low⟩ : s<2*m ∧ s/(2*m-s)+1≤t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r:=((p,j)::xs).length+1) rfl
      have many := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow len fuel us
      have ll : max b (s/(2*m-s)+1) ≤ t := max_le bt low
      have powlim : m*t^(xs.length+1+1)<10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have square : m * (max b (s/(2*m-s)+1) * max b (s/(2*m-s)+1)) < 10^21 := by
        rw [← sq]
        exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left ll 2).trans
          (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)))).trans_lt powlim
      rcases many with (bad|inv)|ok
      · omega
      · obtain ⟨a,c,top,v,h,hv,he⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
        simp only [noSuffix,Bool.and_eq_true] at h
        have w := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
        simp only [Bool.or_eq_true, Nat.blt_eq, he] at w
        have low2 : (max b (s/(2*m-s)+1)) * (max b (s/(2*m-s)+1)) ≤ number ((t,e)::(p,j)::xs) := by
          rw [← sq]
          exact (Nat.pow_le_pow_left ll 2).trans ((Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)).trans minpow)
        exact hasSmallFactor_sound (w.resolve_left low2.not_gt) (coprime_suffix (b:=t) ⟨le_refl _,fit.2⟩ (by omega))
      have up := ceiling_bound len tp powlim us.1
      have next := range_sound ok fit.2.2.2.1 ll up
      simp only [Bool.or_eq_true,rough_sound fit.2.2.1 (by omega)] at next
      replace next := next.resolve_left (by decide)
      have limit : (10^21-1)/t+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) t;omega
      have lt' : m*t^e*number ((p,j)::xs)<10^21 := by simpa only [number_cons,mul_assoc] using lt
      have pt := tl.1
      have power : t ≤ number ((p,j)::xs) := (show t≤p by omega).trans
        ((Nat.le_self_pow (by omega : xs.length+1≠0) p).trans (power_min tl))
      have l : m*t^e<(10^21-1)/t+1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le tp).mpr
        have := (Nat.mul_le_mul_left (m*t^e) power).trans_lt lt'
        omega
      have child := powers_sound (by omega) ep mp limit l next
      exact ih child (by simp only [List.length_cons] at hmin ⊢; omega) (by omega) (Nat.mul_pos mp (pow_pos tp _))
        (sz.trans_le (Nat.le_mul_of_pos_right _ (sPos tp e))) tl rep (by omega) (by omega) lt'
        (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using eq)

/-- The prefix has exactly this divisor sum and contains only primes below b. -/
structure Prefix (b m s : ℕ) : Prop where
  eq : s = ∑ d ∈ m.divisors, d
  lt : ∀ t : ℕ, t.Prime → t ∣ m → t<b

theorem Prefix.extend {m s b p j : ℕ} (h : Prefix b m s) (bp : b≤p) (hp : p.Prime) :
    Prefix (p+2) (m*p^j) (s*powerSum p j) := by
  have cp : m.Coprime (p^j) := (hp.coprime_iff_not_dvd.mpr (fun d => (not_lt.mpr bp) (h.lt _ hp d))).symm.pow_right _
  constructor
  · rw [cp.sum_divisors_mul,h.eq, ← ArithmeticFunction.sigma_one_apply (p^j),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,powerSum_eq_sum]
  · intro t tp dv
    rcases tp.dvd_mul.mp dv with d|d
    · have := h.lt _ tp d; omega
    · have := (Nat.prime_dvd_prime_iff_eq tp hp).mp (tp.dvd_of_dvd_pow d);omega

theorem Prefix.small {m s b n : ℕ} (h : Prefix b m s)
    (prim : ∀ d∈n.properDivisors,d.Deficient) (dv : m ∣ n) (lt : m<n) : s<2*m := by
  have defic := prim m (Nat.mem_properDivisors.mpr ⟨dv,lt⟩)
  rw [h.eq,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at defic
  omega

theorem bootstrap_bound {b m s i : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) : 9009 ≤ m ∧ (s+1152≤2*m ∨ 24 * ceiling m (s/(2*m-s)+1+1) 11 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 11)
    (le : m*t^e<220000000000) : bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have ub : t≤220000000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 693*C.p

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 4*n ∧ Covers C m.properDivisors n

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+g ≤ n) && grow g m t (n+d) d L

private theorem enlarge {C : Case} {g : ℕ} (gb : ∀ z ∈ C.gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers C S n) (h : grow g m t n last L = true) : Covers C m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def bank (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬p ∣ d))

private def bankOK (B : List ℕ) (m p : ℕ) :=
  (bank B p).Nodup ∧ (∀ d ∈ bank B p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible (bank B p) (r+j*p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK B m p) := by
  unfold bankOK; infer_instance

structure Seeded (C : Case) : Prop where
  lower : 13 ≤ C.p
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 2*(C.p+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,C.p], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (13 ≤ C.p) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 2*(C.p+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,C.p], bankOK ((L++D).take 12) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,safe,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,safe,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 4*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ [7,11,C.p]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 9≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨nd,facts,sh⟩ := bb p mem
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,?_,T,?_,?_,eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have x : z/p-v+9 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem reserve_at {C : Case} {p B a : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (size : 4*((a+3)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+3 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 3, z/p-(a+2)+i ∉ C.gaps := by
    by_cases h : z/p-(a+2) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+2-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+2-i≤a+2 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+3*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+2-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+2-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+2-i)=z/p-(a+2)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.p+2≤p) (size : 9009 ≤ B ∧ 24*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz; omega)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v,vb,out,T,hT,rsv,eT⟩ := reserve z (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powers {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) (e : ℕ) : Scaled C (A*p^e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ,←mul_assoc]
    exact lift (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

def case13 : Case := ⟨13,[2, 5, 6]⟩
def case17 : Case := ⟨17,[2, 5, 6]⟩
def case19 : Case := ⟨19,[2, 5, 6]⟩
def case23 : Case := ⟨23,[2, 5, 6]⟩
def case29 : Case := ⟨29,[2, 5, 6, 26]⟩
def case31 : Case := ⟨31,[2, 5, 6, 26]⟩
def case37 : Case := ⟨37,[2, 5, 6, 26]⟩
def case41 : Case := ⟨41,[2, 5, 6, 26]⟩
def case43 : Case := ⟨43,[2, 5, 6, 26]⟩
def case47 : Case := ⟨47,[2, 5, 6, 26]⟩
def case53 : Case := ⟨53,[2, 5, 6, 26, 59]⟩
def case59 : Case := ⟨59,[2, 5, 6, 26]⟩
def case61 : Case := ⟨61,[2, 5, 6, 26, 59]⟩
def case67 : Case := ⟨67,[2, 5, 6, 26, 59]⟩
def case71 : Case := ⟨71,[2, 5, 6, 26, 59]⟩
def case73 : Case := ⟨73,[2, 5, 6, 26, 59]⟩
def case79 : Case := ⟨79,[2, 5, 6, 26, 59]⟩
def case83 : Case := ⟨83,[2, 5, 6, 26, 59]⟩
def case89 : Case := ⟨89,[2, 5, 6, 26, 59]⟩
def casesList := [case29]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤11) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 9009 ≤ m ∧ 24*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 9009 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 24 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have hlen12 : xs.length + 1 ≤ 12 := by omega
    have h48 : m < 48 * t := by omega
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) hlen12]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 24 * t ≤ 24 * ceiling m (s/(2*m-s)+1+1) 11 := Nat.mul_le_mul_left 24 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.p+2≤b)
    (fit : TailFits b xs) (len : xs.length≤11)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower
    have tlow := ql.trans bt
    have powL : 9≤t^e := (show 9≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<220000000000 → bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possibleP (a c : ℕ) := ∃ r ∈ List.range 12, 3 ≤ r ∧
    693*a*pMin c r < 10^21 ∧
    1080*((a-1)*pDen c r) < 1001*(a*pNum c r)

instance (a c : ℕ) : Decidable (possibleP a c) := by unfold possibleP; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p i : ℕ} {xs : Coordinates}
    (pp : p.Prime) (ip : 0 < i)
    (len : 3 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::xs))
    (cap : 693*number ((p,i)::xs) < 10^21)
    (hi : 1080*number ((p,i)::xs) < 1001*divisorSum ((p,i)::xs))
    {a c : ℕ} (ap : 1 < a) (ac : 1 < c)
    (pl : a ≤ p) (fit : TailFits c xs) : possibleP a c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 693*(p^i*number xs) < 10^21 at cap
    have h1 : a*pMin c xs.length ≤ p^i*number xs :=
      Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p)) (pMin_le fit)
    have h2 : 693*a*pMin c xs.length = 693*(a*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 693 h1).trans_lt cap
  let ys := (p,i)::xs
  have low : (1080:ℚ)/1001 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 1001]; exact hi : 1080*number ys < divisorSum ys*1001)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (by omega : 0<a-1) (pDen_pos ac xs.length)
  have ub : (1080:ℚ)/1001 < (↑a*↑(pNum c xs.length))/(↑(a-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (1001:ℚ)] at ub
  exact_mod_cast ub

theorem chooseCase {p : ℕ} (hpeq : p = 29) :
    ∃ C ∈ casesList, p = C.p := by
  exact ⟨case29, by simp [casesList], hpeq⟩

theorem powerSum_lt_lim (p a : ℕ) (hp : 1 < p) : (p - 1) * powerSum p a < p * p^a := by
  have h : (p - 1) * powerSum p a + 1 = p^(a + 1) := by
    induction a with
    | zero => simp [powerSum]; omega
    | succ a ih =>
      rw [powerSum_succ_mul, mul_add, mul_one, pow_succ]
      have : (p - 1) * (p * powerSum p a) = p * ((p - 1) * powerSum p a) := by ring
      rw [this]
      have : (p - 1) + 1 = p := by omega
      nlinarith
  rw [pow_succ'] at h
  omega

theorem cofactor_facts {b q : ℕ} (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (h7b : 7 ∣ b)
    (hn : b*q < 10^21) (ha : (b*q).Abundant) (hprim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    n = 9 * 7^a7 * 11^a11 * number xs ∧
    0 < number xs ∧ 693 * number xs < 10^21 ∧ 1080 * number xs < 1001 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 9 * 7^a7 * 11^a11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons] at h
    change 3^2 * (7^a7 * (11^a11 * number xs)) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 2 * (powerSum 7 a7 * (powerSum 11 a11 * divisorSum xs)) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 2 = 13 by decide] at h
    linarith
  have abundant : 2 * (9 * 7^a7 * 11^a11 * number xs) <
      13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have cap : 693 * number xs < 10^21 := by
    have hle : 693 ≤ 9 * 7^a7 * 11^a11 := by nlinarith
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 1080 * number xs < 1001 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) ≤ (7 * 7^a7) * (11 * 11^a11) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 60)
    have h1 : 60 * (13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs) =
        13 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11)) * divisorSum xs := by ring
    have h2 : 13 * ((7 * 7^a7) * (11 * 11^a11)) * divisorSum xs =
        (7^a7 * 11^a11) * (1001 * divisorSum xs) := by ring
    have h3' : 60 * (2 * (9 * 7^a7 * 11^a11 * number xs)) =
        (7^a7 * 11^a11) * (1080 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 13 gprod)
    rw [h3', h1] at hmul
    have hlt := hmul.trans_le (hle.trans_eq h2)
    exact Nat.lt_of_mul_lt_mul_left hlt
  have half : 4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
    have bprop : b ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right b q,
      by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (by omega : 0 < b)⟩
    have bdef := hprim b bprop
    have bsig : ∑ d ∈ b.divisors, d < 2 * b := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at bdef
      omega
    have nsig : ∑ d ∈ n.divisors, d = (∑ d ∈ b.divisors, d) * (q + 1) := by
      dsimp only [n]
      rw [hcop.sum_divisors_mul, hq.divisors, Finset.sum_pair hq.ne_one.symm]
      ring
    have hq8 : 8 ≤ q := by
      have h7lt := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide, h7b, by omega⟩)
      omega
    have hdiff : (∑ d ∈ n.divisors, d) - 2 * n ≤ 2 * b := by
      rw [nsig]; dsimp only [n]; exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
    have h4 : 4 * (2 * b) ≤ b * q := by nlinarith
    exact (Nat.mul_le_mul_left 4 hdiff).trans h4
  exact ⟨nEq, mp, cap, low, sigmaEq, half⟩

theorem first_lift {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) :
    Scaled C (9*7^a7*11^a11*C.p^i) := by
  have bp : 0 < C.base := Nat.mul_pos (by decide) pp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    pp (small_reserve hm pp (by simp)) (i-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  rw [e7, e11, ep]
  unfold Case.base at sp
  convert sp using 1
  ring

theorem scan_extract {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (lt : 9*7^a7*11^a11*C.p^i*C.p^7 < 10^21) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    bootstrap 8 (C.p+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 7 (C.p+2) m s = true := by
  have pl := hm.lower
  have qpow : 0 < C.p^7 := by positivity
  have cap : (10^21-1)/C.p^7+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) (C.p^7); omega
  have small : 9*7^a7*11^a11*C.p^i < (10^21-1)/C.p^7+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have pp : 0 < C.p^i := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) b₀
  have b₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small b₁
  refine ⟨b₂, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) g₀
  have x := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 i t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (fit : TailFits (C.p+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (9*7^a7*11^a11*C.p^i*number ((t,e)::xs))) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  have pl := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.p+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h₃ := h.extend (j:=2) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have hp := h₁₁.extend (j:=i) (by omega : 11+2 ≤ C.p) pp
    simpa only [one_mul, show (3:ℕ)^2 = 9 by decide, show powerSum 3 2 = 13 by decide] using hp
  have cap : m*C.p^7 < 10^21 := by
    have lb := fit.1
    have pc : C.p^7 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.p ≤ t) 7).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 7 ≤ xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 ip cap
  have init := first_lift hm pp h7 h11 ip
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have vp : 13 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have h : 9009 ≤ m := by
      dsimp only [m]
      calc 9009 = 9 * 7 * 11 * 13 := by decide
        _ ≤ 9 * 7^a7 * 11^a11 * C.p^i := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 13*7 ≤ 13*powerSum 7 a7 := Nat.mul_le_mul_left 13 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 13*7*11 ≤ 13*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (13*powerSum 7 a7*powerSum 11 a11) (sPos pp.pos i)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [← mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v, hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u, hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p t i e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(p,i)::(t,e)::xs)
    (fit : TailFits 13 ((p,i)::(t,e)::xs)) (hpeq : p = 29) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 coords
  obtain ⟨pl, _, pp, _, ip, tl⟩ := fit
  obtain ⟨C, mem, rfl⟩ := chooseCase hpeq
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 9*7^(n.factorization 7)*11^(n.factorization 11)*C.p^i*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp h7 h11 ip tl rep ll lu zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3eq : b.factorization 3 = 2) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (hnd13 : ¬ 13 ∣ b) (hnd17 : ¬ 17 ∣ b) (hnd19 : ¬ 19 ∣ b) (hnd23 : ¬ 23 ∣ b) (hd29 : 29 ∣ b)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (hcard_lb : 11 ≤ (b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩
  have hq11 : 11 < q := largest 11 h11mem
  have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have h3n : 3 ∣ n := dvd_mul_of_dvd_left h3b _
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; omega
  obtain ⟨xs, coords, h13⟩ := primeCoordinates_693 odd h3n h5n h7n h11n
  have h3eq' : n.factorization 3 = 2 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq
  have h7pos : 0 < n.factorization 7 := ((show Nat.Prime 7 by decide).dvd_iff_one_le_factorization np.ne').mp h7n
  have h11pos : 0 < n.factorization 11 := ((show Nat.Prime 11 by decide).dvd_iff_one_le_factorization np.ne').mp h11n
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q ∣ b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no, hq.factorization]
    simp
  have qmem : (q, n.factorization q) ∈ xs := by
    have h : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega), np.ne'⟩, rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h | h
    · have := congrArg Prod.fst h; change q = 3 at this; omega
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change q = 7 at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change q = 11 at this; omega
        · exact h
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2).2
  have single := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 13 xs := tailFits_of_sorted (by decide) h13 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons, List.length_cons, List.length_cons] at h
    dsimp only [n] at h
    omega
  obtain _ | ⟨⟨p, i⟩, xs⟩ := xs
  · simp at len
  obtain _ | ⟨⟨t, e⟩, ys⟩ := xs
  · simp at len
  have hlen_lo : 7 ≤ ys.length + 1 := by
    have h := primeCoordinates_length n
    rw [coords] at h; simp only [List.length_cons] at h; dsimp only [n] at h; omega
  have hlen_hi : ys.length + 1 ≤ 11 := by
    by_contra! bad
    obtain ⟨_, _, cap, _, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos coords
    have ub := pMin_le tail
    have ld : 13 ≤ ((p,i)::(t,e)::ys).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 13) ld).trans ub
    have h693 := Nat.mul_le_mul_left 693 h
    have hbig : 10^21 ≤ 693 * pMin 13 13 := by decide +kernel
    omega
  have hp_eq : p = 29 := by
    have h29q : 29 < q := largest 29 (Nat.mem_primeFactors.mpr ⟨by decide, hd29, by omega⟩)
    have h13n : ¬ 13 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 13).dvd_mul.mp h with hb13 | hq13
      · exact hnd13 hb13
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq13; linarith
    have h17n : ¬ 17 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 17).dvd_mul.mp h with hb17 | hq17
      · exact hnd17 hb17
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq17; linarith
    have h19n : ¬ 19 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 19).dvd_mul.mp h with hb19 | hq19
      · exact hnd19 hb19
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq19; linarith
    have h23n : ¬ 23 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 23).dvd_mul.mp h with hb23 | hq23
      · exact hnd23 hb23
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq23; linarith
    have h29n : 29 ∣ n := dvd_mul_of_dvd_left hd29 q
    have h29m : (29, n.factorization 29) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h29n, odd.pos.ne'⟩, rfl⟩
    rw [coords] at h29m
    rcases List.mem_cons.mp h29m with h | h
    · exact absurd (congrArg Prod.fst h) (by simp)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · exact (congrArg Prod.fst h).symm
          · have hlt : p < 29 := (List.pairwise_cons.mp sorted).1 _ h
            have hge : 13 ≤ p := tail.1
            have hpm : (p, i) ∈ primeCoordinates n := by
              rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hppr : Nat.Prime p := (primeCoordinates_prime_pos hpm).1
            have hpdvd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpm).1
            have hpne13 : p ≠ 13 := fun h => h13n (h ▸ hpdvd)
            have hpne17 : p ≠ 17 := fun h => h17n (h ▸ hpdvd)
            have hpne19 : p ≠ 19 := fun h => h19n (h ▸ hpdvd)
            have hpne23 : p ≠ 23 := fun h => h23n (h ▸ hpdvd)
            have hpne15 : p ≠ 15 := fun h => by subst h; exact absurd hppr (by decide)
            have hpne21 : p ≠ 21 := fun h => by subst h; exact absurd hppr (by decide)
            have hpne25 : p ≠ 25 := fun h => by subst h; exact absurd hppr (by decide)
            have hpne27 : p ≠ 27 := fun h => by subst h; exact absurd hppr (by decide)
            obtain ⟨k, hk⟩ := primeCoordinates_odd odd hpm
            clear h7b h11b hd29; omega
  exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos bound odd abundant primitive coords tail hp_eq single hlen_lo hlen_hi

set_option maxHeartbeats 40000000 in
private def seed29_pl : PLift (Seeded case29) := ⟨
  start (g:=26) (k:=150) (n:=5513) (last:=63)
    (L:=[1, 3, 7, 9, 11, 21, 29, 33, 63]) (D:=[77, 87, 99, 203, 231, 261, 319, 609, 693, 957, 1827]) (by decide +kernel)⟩
theorem seed29 : Seeded case29 := seed29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_8_pl : PLift (testOdd (bootStepPred 7 20097 37440) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_8 : testOdd (bootStepPred 7 20097 37440) 3 31 = true := boot29_bodd_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_9_pl : PLift (testOdd (bootStepPred 7 20097 37440) 3 37 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_9 : testOdd (bootStepPred 7 20097 37440) 3 37 = true := boot29_bodd_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_10_pl : PLift (testOdd (bootStepPred 7 20097 37440) 39 43 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_10 : testOdd (bootStepPred 7 20097 37440) 39 43 = true := boot29_bodd_10_pl.down

theorem boot29_bcomb_11 : testOdd (bootStepPred 7 20097 37440) 6 31 = true :=
  testOdd_split_eq (by decide) (by decide) boot29_bodd_8 boot29_bodd_9

theorem boot29_bcomb_12 : testOdd (bootStepPred 7 20097 37440) 45 31 = true :=
  testOdd_split_eq (by decide) (by decide) boot29_bcomb_11 boot29_bodd_10

theorem boot29_b8_7 : bootstrap 8 (case29.p+2) 20097 37440 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot29_bcomb_12

theorem boot29_BL2h1_6 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 20097 || (bootBody case29) 20097 37440) = true :=
  or_right_true boot29_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_BL2h2_13_pl : PLift (powLoop case29.p ((10^21-1)/(case29.p^7)+1) (bootBody case29) 29 20097 37440 1248 = true) := ⟨by decide +kernel⟩
theorem boot29_BL2h2_13 : powLoop case29.p ((10^21-1)/(case29.p^7)+1) (bootBody case29) 29 20097 37440 1248 = true := boot29_BL2h2_13_pl.down

theorem boot29_BL2_5 : powLoop case29.p ((10^21-1)/(case29.p^7)+1) (bootBody case29) 30 693 1248 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot29_BL2h1_6 boot29_BL2h2_13

theorem boot29_BL1h1_4 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 693 || (bootP case29) 693 1248) = true :=
  or_right_true boot29_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_19_pl : PLift (testOdd (bootStepPred 7 221067 414960) 6 31 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_19 : testOdd (bootStepPred 7 221067 414960) 6 31 = true := boot29_bodd_19_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_20_pl : PLift (testOdd (bootStepPred 7 221067 414960) 38 43 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_20 : testOdd (bootStepPred 7 221067 414960) 38 43 = true := boot29_bodd_20_pl.down

theorem boot29_bcomb_21 : testOdd (bootStepPred 7 221067 414960) 44 31 = true :=
  testOdd_split_eq (by decide) (by decide) boot29_bodd_19 boot29_bodd_20

theorem boot29_b8_18 : bootstrap 8 (case29.p+2) 221067 414960 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot29_bcomb_21

theorem boot29_BL2h1_17 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 221067 || (bootBody case29) 221067 414960) = true :=
  or_right_true boot29_b8_18

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_BL2h2_22_pl : PLift (powLoop case29.p ((10^21-1)/(case29.p^7)+1) (bootBody case29) 29 221067 414960 13832 = true) := ⟨by decide +kernel⟩
theorem boot29_BL2h2_22 : powLoop case29.p ((10^21-1)/(case29.p^7)+1) (bootBody case29) 29 221067 414960 13832 = true := boot29_BL2h2_22_pl.down

theorem boot29_BL2_16 : powLoop case29.p ((10^21-1)/(case29.p^7)+1) (bootBody case29) 30 7623 13832 13832 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot29_BL2h1_17 boot29_BL2h2_22

theorem boot29_BL1h1_15 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 7623 || (bootP case29) 7623 13832) = true :=
  or_right_true boot29_BL2_16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_BL1h2_23_pl : PLift (powLoop 11 ((10^21-1)/(case29.p^7)+1) (bootP case29) 28 7623 13832 104 = true) := ⟨by decide +kernel⟩
theorem boot29_BL1h2_23 : powLoop 11 ((10^21-1)/(case29.p^7)+1) (bootP case29) 28 7623 13832 104 = true := boot29_BL1h2_23_pl.down

theorem boot29_BL1h2_14 : powLoop 11 ((10^21-1)/(case29.p^7)+1) (bootP case29) 29 693 1248 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot29_BL1h1_15 boot29_BL1h2_23

theorem boot29_BL1_3 : powLoop 11 ((10^21-1)/(case29.p^7)+1) (bootP case29) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot29_BL1h1_4 boot29_BL1h2_14

theorem boot29_BL0h1_2 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 63 || (boot11 case29) 63 104) = true :=
  or_right_true boot29_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_31_pl : PLift (testOdd (bootStepPred 7 140679 266760) 3 31 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_31 : testOdd (bootStepPred 7 140679 266760) 3 31 = true := boot29_bodd_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_32_pl : PLift (testOdd (bootStepPred 7 140679 266760) 2 37 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_32 : testOdd (bootStepPred 7 140679 266760) 2 37 = true := boot29_bodd_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_33_pl : PLift (testOdd (bootStepPred 7 140679 266760) 3 41 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_33 : testOdd (bootStepPred 7 140679 266760) 3 41 = true := boot29_bodd_33_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_34_pl : PLift (testOdd (bootStepPred 7 140679 266760) 12 47 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_34 : testOdd (bootStepPred 7 140679 266760) 12 47 = true := boot29_bodd_34_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_bodd_35_pl : PLift (testOdd (bootStepPred 7 140679 266760) 35 71 = true) := ⟨by decide +kernel⟩
theorem boot29_bodd_35 : testOdd (bootStepPred 7 140679 266760) 35 71 = true := boot29_bodd_35_pl.down

theorem boot29_bcomb_36 : testOdd (bootStepPred 7 140679 266760) 5 31 = true :=
  testOdd_split_eq (by decide) (by decide) boot29_bodd_31 boot29_bodd_32

theorem boot29_bcomb_37 : testOdd (bootStepPred 7 140679 266760) 8 31 = true :=
  testOdd_split_eq (by decide) (by decide) boot29_bcomb_36 boot29_bodd_33

theorem boot29_bcomb_38 : testOdd (bootStepPred 7 140679 266760) 20 31 = true :=
  testOdd_split_eq (by decide) (by decide) boot29_bcomb_37 boot29_bodd_34

theorem boot29_bcomb_39 : testOdd (bootStepPred 7 140679 266760) 55 31 = true :=
  testOdd_split_eq (by decide) (by decide) boot29_bcomb_38 boot29_bodd_35

theorem boot29_b8_30 : bootstrap 8 (case29.p+2) 140679 266760 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot29_bcomb_39

theorem boot29_BL2h1_29 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 140679 || (bootBody case29) 140679 266760) = true :=
  or_right_true boot29_b8_30

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_BL2h2_40_pl : PLift (powLoop case29.p ((10^21-1)/(case29.p^7)+1) (bootBody case29) 29 140679 266760 8892 = true) := ⟨by decide +kernel⟩
theorem boot29_BL2h2_40 : powLoop case29.p ((10^21-1)/(case29.p^7)+1) (bootBody case29) 29 140679 266760 8892 = true := boot29_BL2h2_40_pl.down

theorem boot29_BL2_28 : powLoop case29.p ((10^21-1)/(case29.p^7)+1) (bootBody case29) 30 4851 8892 8892 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot29_BL2h1_29 boot29_BL2h2_40

theorem boot29_BL1h1_27 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 4851 || (bootP case29) 4851 8892) = true :=
  or_right_true boot29_BL2_28

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_BL1h2_41_pl : PLift (powLoop 11 ((10^21-1)/(case29.p^7)+1) (bootP case29) 29 4851 8892 741 = true) := ⟨by decide +kernel⟩
theorem boot29_BL1h2_41 : powLoop 11 ((10^21-1)/(case29.p^7)+1) (bootP case29) 29 4851 8892 741 = true := boot29_BL1h2_41_pl.down

theorem boot29_BL1_26 : powLoop 11 ((10^21-1)/(case29.p^7)+1) (bootP case29) 30 441 741 741 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot29_BL1h1_27 boot29_BL1h2_41

theorem boot29_BL0h1_25 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 441 || (boot11 case29) 441 741) = true :=
  or_right_true boot29_BL1_26

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_BL0h1_43_pl : PLift ((Nat.ble ((10^21-1)/(case29.p^7)+1) 3087 || (boot11 case29) 3087 5200) = true) := ⟨by decide +kernel⟩
theorem boot29_BL0h1_43 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 3087 || (boot11 case29) 3087 5200) = true := boot29_BL0h1_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot29_BL0h2_44_pl : PLift (powLoop 7 ((10^21-1)/(case29.p^7)+1) (boot11 case29) 27 3087 5200 13 = true) := ⟨by decide +kernel⟩
theorem boot29_BL0h2_44 : powLoop 7 ((10^21-1)/(case29.p^7)+1) (boot11 case29) 27 3087 5200 13 = true := boot29_BL0h2_44_pl.down

theorem boot29_BL0h2_42 : powLoop 7 ((10^21-1)/(case29.p^7)+1) (boot11 case29) 28 441 741 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot29_BL0h1_43 boot29_BL0h2_44

theorem boot29_BL0h2_24 : powLoop 7 ((10^21-1)/(case29.p^7)+1) (boot11 case29) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot29_BL0h1_25 boot29_BL0h2_42

theorem boot29_btop_1 : powLoop 7 ((10^21-1)/(case29.p^7)+1) (boot11 case29) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot29_BL0h1_2 boot29_BL0h2_24

theorem boot29 : scanBoot case29 = true := boot29_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_2_1_pl : PLift (scanGap1 case29 2 = true) := ⟨by decide +kernel⟩
theorem gap29_2_1 : scanGap1 case29 2 = true := gap29_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_2_2_pl : PLift (scanGap2 case29 2 = true) := ⟨by decide +kernel⟩
theorem gap29_2_2 : scanGap2 case29 2 = true := gap29_2_2_pl.down

theorem gap29_2 : scanGap case29 2 = true := powers_split gap29_2_1 gap29_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_5_1_pl : PLift (scanGap1 case29 5 = true) := ⟨by decide +kernel⟩
theorem gap29_5_1 : scanGap1 case29 5 = true := gap29_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_5_2_pl : PLift (scanGap2 case29 5 = true) := ⟨by decide +kernel⟩
theorem gap29_5_2 : scanGap2 case29 5 = true := gap29_5_2_pl.down

theorem gap29_5 : scanGap case29 5 = true := powers_split gap29_5_1 gap29_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_6_GL2h1_6_pl : PLift ((Nat.ble ((10^21-1)/(case29.p^7)+1) 20097 || (gapBody case29 6) 20097 37440) = true) := ⟨by decide +kernel⟩
theorem gap29_6_GL2h1_6 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 20097 || (gapBody case29 6) 20097 37440) = true := gap29_6_GL2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_6_wodd_10_pl : PLift (testOdd (walkStepPred 6 10 7 582813 1087008) 14 31 = true) := ⟨by decide +kernel⟩
theorem gap29_6_wodd_10 : testOdd (walkStepPred 6 10 7 582813 1087008) 14 31 = true := gap29_6_wodd_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_6_wodd_11_pl : PLift (testOdd (walkStepPred 6 10 7 582813 1087008) 23 59 = true) := ⟨by decide +kernel⟩
theorem gap29_6_wodd_11 : testOdd (walkStepPred 6 10 7 582813 1087008) 23 59 = true := gap29_6_wodd_11_pl.down

theorem gap29_6_wcomb_12 : testOdd (walkStepPred 6 10 7 582813 1087008) 37 31 = true :=
  testOdd_split_eq (by decide) (by decide) gap29_6_wodd_10 gap29_6_wodd_11

theorem gap29_6_wtop_9 : walk 6 11 7 (case29.p+2) 582813 1087008 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap29_6_wcomb_12

theorem gap29_6_GL2h1_8 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 582813 || (gapBody case29 6) 582813 1087008) = true :=
  or_right_true (or_right_true gap29_6_wtop_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_6_GL2h2_13_pl : PLift (powLoop case29.p ((10^21-1)/(case29.p^7)+1) (gapBody case29 6) 28 582813 1087008 1248 = true) := ⟨by decide +kernel⟩
theorem gap29_6_GL2h2_13 : powLoop case29.p ((10^21-1)/(case29.p^7)+1) (gapBody case29 6) 28 582813 1087008 1248 = true := gap29_6_GL2h2_13_pl.down

theorem gap29_6_GL2h2_7 : powLoop case29.p ((10^21-1)/(case29.p^7)+1) (gapBody case29 6) 29 20097 37440 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap29_6_GL2h1_8 gap29_6_GL2h2_13

theorem gap29_6_GL2_5 : powLoop case29.p ((10^21-1)/(case29.p^7)+1) (gapBody case29 6) 30 693 1248 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap29_6_GL2h1_6 gap29_6_GL2h2_7

theorem gap29_6_GL1h1_4 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 693 || (gapP case29 6) 693 1248) = true :=
  or_right_true gap29_6_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_6_GL1h2_14_pl : PLift (powLoop 11 ((10^21-1)/(case29.p^7)+1) (gapP case29 6) 29 693 1248 104 = true) := ⟨by decide +kernel⟩
theorem gap29_6_GL1h2_14 : powLoop 11 ((10^21-1)/(case29.p^7)+1) (gapP case29 6) 29 693 1248 104 = true := gap29_6_GL1h2_14_pl.down

theorem gap29_6_GL1_3 : powLoop 11 ((10^21-1)/(case29.p^7)+1) (gapP case29 6) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap29_6_GL1h1_4 gap29_6_GL1h2_14

theorem gap29_6_GL0h1_2 : (Nat.ble ((10^21-1)/(case29.p^7)+1) 63 || (gap11 case29 6) 63 104) = true :=
  or_right_true gap29_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_6_GL0h2_15_pl : PLift (powLoop 7 ((10^21-1)/(case29.p^7)+1) (gap11 case29 6) 29 63 104 13 = true) := ⟨by decide +kernel⟩
theorem gap29_6_GL0h2_15 : powLoop 7 ((10^21-1)/(case29.p^7)+1) (gap11 case29 6) 29 63 104 13 = true := gap29_6_GL0h2_15_pl.down

theorem gap29_6_gtop_1 : powLoop 7 ((10^21-1)/(case29.p^7)+1) (gap11 case29 6) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap29_6_GL0h1_2 gap29_6_GL0h2_15

theorem gap29_6 : scanGap case29 6 = true := gap29_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_26_1_pl : PLift (scanGap1 case29 26 = true) := ⟨by decide +kernel⟩
theorem gap29_26_1 : scanGap1 case29 26 = true := gap29_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap29_26_2_pl : PLift (scanGap2 case29 26 = true) := ⟨by decide +kernel⟩
theorem gap29_26_2 : scanGap2 case29 26 = true := gap29_26_2_pl.down

theorem gap29_26 : scanGap case29 26 = true := powers_split gap29_26_1 gap29_26_2

theorem scan29 : ScanOK case29 := ⟨boot29, fun z hz => by
  simp only [case29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap29_2
  · exact gap29_5
  · exact gap29_6
  · exact gap29_26
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed29, scan29⟩, by simp⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T, sub, s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.cast_sum, s, Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T, ?_, val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd, ?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.NineSevenElevenSieveChild1

theorem omaChildProof1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro b q h3eq h5b hcard h7b h11b hnd13 hnd17 hnd19 hnd23 hd29 hb hq _hq3 hcop largest _n bound odd abundant primitive _three _many _E _P _R _G _gap _dvd _pos _cover
  exact OMA.NineSevenElevenSieveChild1.filtered abundant (OMA.NineSevenElevenSieveChild1.represent OMA.NineSevenElevenSieveChild1.verified
    b q hb hq hcop largest h3eq h5b h7b h11b hnd13 hnd17 hnd19 hnd23 hd29 bound odd abundant primitive hcard)

end

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4: v_3=2, 5∤, 7∣, 11∣, omega >= 11
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/-! The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 220000000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.NineSevenElevenSieveChild2
open Finset
abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

def LastSingle : Coordinates → Prop
  | [] => True
  | [x] => x.2 = 1
  | _ :: y :: ys => LastSingle (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      simpa [tailMinimum, number] using hpq.trans (Nat.le_self_pow he.ne' q)
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht)
      exact Nat.mul_le_mul first rest

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if primeTest p then p else advance fuel (p+1)

theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((primeTest_true p).mpr prime)
      exact ih (by omega)

theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

def pMin : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q*pMin (q+1) r

theorem pMin_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    pMin p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [pMin,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have base := lower.trans (Nat.le_self_pow positive.ne' q)
    have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact Nat.mul_le_mul base tail

def pCeil : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*pCeil (q+1) r

theorem pCeil_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ pCeil p r := by
  induction r generalizing p with
  | zero => simp [pCeil]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_pCeil {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ pCeil p xs.length := by
  induction xs generalizing p with
  | nil => simp [pCeil]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

def pNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * pNum (q+1) r

def pDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * pDen (q+1) r

theorem pDen_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<pDen p r := by
  induction r generalizing p with
  | zero => simp [pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem pCeil_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    pCeil p r = (pNum p r : ℚ) / pDen p r := by
  induction r generalizing p with
  | zero => simp [pCeil,pNum,pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [pCeil,pNum,pDen]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)]; rfl


theorem pMin_mono_length {p : ℕ} (hp : 1 ≤ p) : Monotone (pMin p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r generalizing p with
  | zero =>
    simp only [pMin, mul_one]
    exact hp.trans (advance_ge p 32)
  | succ r ih =>
    simp only [pMin]
    exact Nat.mul_le_mul_left _ (ih (by omega))

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

theorem primeCoordinates_693 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: xs ∧
      ∀ x ∈ xs, 13 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have ht3 (p : ℕ) (hp' : p ∈ t3) : 13 ≤ p := by
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := fun p hp' => (by decide : 11 ≤ 13).trans (ht3 p hp')
  have hlo7 : ∀ p ∈ t2, 7 ≤ p := by
    intro p hp'; by_cases h : p = 11; · omega
    exact (by decide : 7 ≤ 11).trans (hlo11 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  have hlo3 : ∀ p ∈ t1, 3 ≤ p := by
    intro p hp'; by_cases h : p = 7; · omega
    exact (by decide : 3 ≤ 7).trans (hlo7 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  refine ⟨t3.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp3, Finset.sort_insert (· ≤ ·) hlo3 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h7t1, Finset.sort_insert (· ≤ ·) hlo7 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h11t2, Finset.sort_insert (· ≤ ·) hlo11 (Finset.notMem_erase _ _)]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ht3 p ((Finset.mem_sort (· ≤ ·)).mp hp)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem lastSingle_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : e=1) : LastSingle xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastSingle,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

private theorem beq_false_iff {a b : ℕ} : (Nat.beq a b = false) ↔ a ≠ b :=
  ⟨fun h hab => by subst hab; exact Bool.noConfusion (h.symm.trans (Nat.beq_refl a)),
   fun h => Bool.eq_false_iff.mpr (fun ht => h (Nat.beq_eq.mp ht))⟩

def multiplier (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if Nat.beq (m%n) 0 then 1 else
    let u := multiplier (m%n) n k
    m - m*u/n

def sieve (m s z : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  !(Nat.beq (z % Nat.gcd (2*m) s) 0) ||
  (let c := multiplier (2*m) s 105
   let a := (c*(2*m))%s
   let b := (c*z)%s
   (Nat.blt 0 a && Nat.blt 0 b) && next a b ((a*(10^21/m)+b)/s))


def powLoop (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, m, s, s₀ =>
    let x := m*p
    let y := s*p+s₀
    Nat.ble cap x || (f x y && powLoop p cap f k x y s₀)

def powers (p cap m s : ℕ) (f : ℕ → ℕ → Bool) : Bool := powLoop p cap f 30 m s s

theorem powers_split {p cap m s : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s)) = true)
    (h2 : powLoop p cap f 29 (m*p) (s*p + s) s = true) :
    powers p cap m s f = true := by
  rw [powers, powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩
def ceiling (m u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if Nat.blt (m*(i*u)^(i+1)) (10^21) then (i+1)*u else ceiling m u i

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]

def hasSmallFactor (lim y : ℕ) : Bool :=
  smallPrimes.any fun q => Nat.ble q lim && Nat.beq (y % q) 0

def rough (p : ℕ) : Bool :=
  !(Nat.beq (p % 3) 0) && !(Nat.beq (p % 5) 0) && !(Nat.beq (p % 7) 0) &&
  (Nat.ble p 101 ||
    (!(Nat.beq (p % 11) 0) && !(Nat.beq (p % 13) 0) && !(Nat.beq (p % 17) 0) &&
     !(Nat.beq (p % 19) 0) && !(Nat.beq (p % 23) 0) && !(Nat.beq (p % 29) 0) &&
     !(Nat.beq (p % 31) 0) && !(Nat.beq (p % 37) 0) && !(Nat.beq (p % 41) 0) &&
     !(Nat.beq (p % 43) 0) && !(Nat.beq (p % 47) 0) && !(Nat.beq (p % 53) 0) &&
     !(Nat.beq (p % 59) 0) && !(Nat.beq (p % 61) 0) && !(Nat.beq (p % 67) 0) &&
     !(Nat.beq (p % 71) 0) && !(Nat.beq (p % 73) 0) && !(Nat.beq (p % 79) 0) &&
     !(Nat.beq (p % 83) 0) && !(Nat.beq (p % 89) 0) && !(Nat.beq (p % 97) 0) &&
     !(Nat.beq (p % 101) 0)))

def testOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, t => f t && testOdd f k (t + 2)

def testRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  let s := if Nat.beq (lo % 2) 1 then lo else lo + 1
  testOdd f ((hi - s + 1) / 2) s

def noSuffix (s lo a b top : ℕ) : Bool :=
  Nat.ble top 4 && (List.range top).all fun j =>
    let y := (s*(j+1)-b)/a
    Nat.blt y (lo*lo) || hasSmallFactor (min (lo-1) 101) y

def step (z minRem : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 11) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, minRem, q, m, s =>
    if Nat.beq k 0 then
      Nat.ble (2*m) s ||
      (let d := 2*m - s
       Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d)))
    else
      step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    bootstrap 8 (C.p+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true

theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

theorem powLoop_split_eq {p cap k k1 m s s₀ m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * p = m1) (hs : s * p + s₀ = s1)
    (h1 : (Nat.ble cap m1 || f m1 s1) = true)
    (h2 : powLoop p cap f k m1 s1 s₀ = true) :
    powLoop p cap f k1 m s s₀ = true := by
  subst hk; subst hm; subst hs; exact powLoop_split h1 h2

theorem or_right_true {a b : Bool} (hb : b = true) : (a || b) = true := by
  simp [hb]

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa [testOdd] using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, testOdd]
    rw [testOdd, Bool.and_eq_true] at h1
    rw [Bool.and_eq_true]
    exact ⟨h1.1, ih h1.2 (by simpa [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2)⟩

theorem testOdd_split_eq {f : ℕ → Bool} {a b c s s2 : ℕ}
    (hc : a + b = c) (hs : s + 2 * a = s2)
    (h1 : testOdd f a s = true) (h2 : testOdd f b s2 = true) :
    testOdd f c s = true := by
  subst hc; subst hs; exact testOdd_split h1 h2

theorem testOdd_one {f : ℕ → Bool} {s : ℕ} (h : f s = true) :
    testOdd f 1 s = true := by
  simp [testOdd, h]

def bootBody (C : Case) (m s : ℕ) : Bool :=
  bootstrap 8 (C.p+2) m s

def bootP (C : Case) (m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (bootBody C)

def boot11 (C : Case) (m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (bootP C)

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def gapP (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (gapBody C z)

def gap11 (C : Case) (z m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (gapP C z)

def bootStepPred (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))

theorem boot_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11) - start + 1) / 2) = count)
    (hodd : testOdd (bootStepPred i m s) count start = true) :
    bootstrap (i + 1) b m s = true := by
  have hr : testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11))
      (fun t => !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold bootstrap
  rw [hpre, hr]
  simp

def walkStepPred (z k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))

theorem walk_from_testOdd {z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hst : (if Nat.beq ((max q (s/(2*m-s)+1)) % 2) 1 then max q (s/(2*m-s)+1) else max q (s/(2*m-s)+1) + 1) = start)
    (hcnt : ((ceiling m (s/(2*m-s)+1+1) 11 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z (k+1) minRem m s) count start = true) :
    walk z (k + 2) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 11)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z (k+1) (minRem - 1) (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk
  change step z minRem (walk z (k+1) (minRem - 1)) q m s = true
  unfold step
  dsimp only
  rw [hhead, hr]
  simp

theorem sieve_sound {m s z y : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (ob : sieve m s z next = true)
    (hm : 0 < m) (hs : 0 < s) (lt : m*y < 10^21) (dv : s ∣ 2*(m*y)+z) :
    ∃ a b top j : ℕ, next a b top = true ∧ j < top ∧ (s*(j+1)-b)/a = y := by
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_false_iff,Nat.blt_eq] at ob
  rcases ob with bad|⟨⟨ap,bp⟩,rest⟩
  · exfalso
    apply bad
    have aux := (Nat.gcd_dvd_right (2*m) s).trans dv
    rw [← mul_assoc 2] at aux
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) s) y)).mpr aux)
  let c := multiplier (2*m) s 105
  let a := (c*(2*m))%s
  let b := (c*z)%s
  change 0 < a at ap
  change 0 < b at bp
  have hm' : s ∣ a*y+b := by
    have h := dvd_mul_of_dvd_right dv c
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
      Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h
  obtain ⟨j,ej⟩ := hm'
  have xu : y ≤ 10^21/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact lt.le)
  have jl : 1 ≤ j := by by_contra! hj; rw [show j=0 by omega,mul_zero] at ej; omega
  have ju : j ≤ (a*(10^21/m)+b)/s := (Nat.le_div_iff_mul_le hs).mpr (by
    rw [mul_comm,← ej]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ xu) _)
  refine ⟨a,b,(a*(10^21/m)+b)/s,j-1,rest,by omega,?_⟩
  rw [show j-1+1=j by omega,← ej, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap]

theorem sPos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; exact Nat.add_pos_right _ (pow_pos hp _)
theorem pow_le_sum (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact Nat.le_add_left ..

theorem tail_pos {b : ℕ} {xs : Coordinates} (fit : TailFits b xs) : 0 < number xs := by
  induction xs generalizing b with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    exact Nat.mul_pos (pow_pos fit.2.2.1.pos _) (ih fit.2.2.2.2.2)

theorem sum_large (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.mul_le_mul (pow_le_sum x.1 x.2) ih

theorem strict_sum {p e b : ℕ} {xs : Coordinates} (fit : TailFits b ((p,e)::xs)) :
    number ((p,e)::xs) < divisorSum ((p,e)::xs) := by
  obtain ⟨_,_,pr,_,ep,tl⟩ := fit
  cases e with
  | zero => omega
  | succ e =>
    have lt : p^(e+1) < powerSum p (e+1) := Nat.lt_add_of_pos_left (sPos pr.pos e)
    exact (Nat.mul_lt_mul_of_pos_right lt (tail_pos tl)).trans_le
      (Nat.mul_le_mul_left _ (sum_large xs))

/-- Compare each geometric factor with p/(p-1), then sum the losses. -/
theorem slope {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
  induction xs generalizing p with
  | nil => simp [number, divisorSum]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨pt,_,_,_,_,tl⟩ := fit
    have h : p * powerSum t e ≤ p*t^e + powerSum t e := by
      have eq := powerSum_succ_mul t e
      rw [powerSum,pow_succ] at eq
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le pt
      nlinarith only [eq, Nat.mul_le_mul_left k (pow_le_sum t e),
        congrArg (fun v => v * powerSum t e) ek,congrArg (fun v => v * t^e) ek]
    have ht : p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
      have sub : TailFits p xs := by
        cases xs with
        | nil => trivial
        | cons x xs => obtain ⟨u,f⟩ := x; exact ⟨by have := tl.1; omega,tl.2⟩
      exact ih sub
    change p*(powerSum t e*divisorSum xs) ≤ p*(t^e*number xs) + (xs.length+1)*(powerSum t e*divisorSum xs)
    nlinarith only [Nat.mul_le_mul_right (divisorSum xs) h, Nat.mul_le_mul_left (t^e) ht,
      Nat.mul_le_mul_right (xs.length*divisorSum xs) (pow_le_sum t e)]

theorem next_bound {m s b t e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (defic : s < 2*m)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) :
    (2*m-s)*t < 2*m*(xs.length+1) := by
  have r := slope (p:=t) (xs:=(t,e)::xs) ⟨le_rfl,fit.2⟩
  rw [List.length_cons] at r
  have h := Nat.mul_lt_mul_of_pos_left ab fit.2.2.1.pos
  have hs := Nat.mul_le_mul_left (2*m) r
  suffices hb : (2*m-s)*t*divisorSum ((t,e)::xs)<2*m*(xs.length+1)*divisorSum ((t,e)::xs) from
    Nat.lt_of_mul_lt_mul_right hb
  nlinarith only [h,hs,congrArg (fun x => x*t*divisorSum ((t,e)::xs)) (Nat.sub_add_cancel defic.le)]

theorem pow_loop {k p cap s₀ m₀ d e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (low : d<e) (hi : e≤d+k) (bound : m₀*p^e < cap)
    (ok : powLoop p cap f k (m₀*p^d) (s₀*powerSum p d) s₀ = true) :
    f (m₀*p^e) (s₀*powerSum p e) = true := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have lt : m₀*p^(d+1) < cap :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp low)).trans_lt bound
    rw [powLoop, mul_assoc m₀, ← pow_succ, show s₀*powerSum p d*p+s₀ = s₀*powerSum p (d+1) by
      rw [powerSum_succ_mul]; ring] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,not_le.mpr lt,false_or] at ok
    rcases (show d+1≤e from low).eq_or_lt with h|h
    · simpa only [h] using ok.1
    · exact ih h (by omega) ok.2

theorem powers_sound {p cap m s e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 5≤p) (ep : 0<e) (mp : 0 < m) (capH : cap≤10^21) (ub : m*p^e<cap)
    (ok : powers p cap m s f = true) : f (m*p^e) (s*powerSum p e) = true := by
  have eu : e ≤ 30 := by
    by_contra! bad
    have lt : 5^31 ≤ m*p^e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0<p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬5^31<10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k:=30) (d:=0) (f:=f) (by omega) ep eu ub
  simpa [powers, powerSum] using ok

theorem hasSmallFactor_sound {lim y : ℕ} (h : hasSmallFactor lim y = true) :
    ¬ y.Coprime lim.factorial := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨q, hqm, hqle, hqmod⟩ := h
  have hqp : q.Prime := by
    revert hqm
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  have hqd1 : q ∣ y := Nat.dvd_of_mod_eq_zero hqmod
  have hqd2 : q ∣ lim.factorial := hqp.dvd_factorial.mpr hqle
  intro hcop
  have h1 := Nat.dvd_gcd hqd1 hqd2
  rw [hcop.gcd_eq_one] at h1
  exact hqp.not_dvd_one h1

theorem not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    (!(Nat.beq (p % q) 0)) = true := by
  simp only [Bool.not_eq_true', beq_false_iff]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

theorem rough_sound {p : ℕ} (hp : p.Prime) (lb : 7 < p) : rough p = true := by
  unfold rough
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨not_mod_zero_of_prime hp (by decide) (by omega),
            not_mod_zero_of_prime hp (by decide) (by omega)⟩,
            not_mod_zero_of_prime hp (by decide) (by omega)⟩, ?_⟩
  by_cases h101 : p ≤ 101
  · exact Or.inl h101
  · right
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      not_mod_zero_of_prime hp (by decide) (by omega),
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩

theorem ceiling_bound {t m u l k : ℕ} (lk : l≤k)
    (tp : 0 < t) (size : m*t^l<10^21) (lt : t<l*u) : t<ceiling m u k := by
  induction k generalizing l with
  | zero => simp only [show l=0 by omega,zero_mul] at lt;omega
  | succ k ih =>
    rw [ceiling]
    simp only [Nat.blt_eq]
    split
    · exact lt.trans_le (Nat.mul_le_mul_right u lk)
    · rename_i bad
      by_cases h : l≤k
      · exact ih h size lt
      have eq : l=k+1 := by omega
      subst l
      have hl : t<k*u := by
        by_contra! h
        exact bad ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left h _)).trans_lt size)
      apply ih (l:=k) le_rfl _ hl
      exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right tp (Nat.le_succ _))).trans_lt size

theorem power_lower {p e b : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ []) :
    (p+1)*p^e*number xs < divisorSum ((p,e+1)::xs) := by
  change _ < powerSum p (e+1)*divisorSum xs
  have le : (p+1)*p^e ≤ powerSum p (e+1) := by
    rw [powerSum, pow_succ];nlinarith only [pow_le_sum p e]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨q,f⟩ := x
    exact (Nat.mul_lt_mul_of_pos_left (strict_sum fit.2.2.2.2.2) (by have := fit.2.2.1.pos; positivity : 0<(p+1)*p^e)).trans_le (Nat.mul_le_mul_right _ le)

theorem first_lower {p e b s m z : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ [])
    (sz : z<s) (eq : s*divisorSum ((p,e+1)::xs) = 2*(m*number ((p,e+1)::xs))+z) :
    s<2*m ∧ s/(2*m-s)+1≤p := by
  have lower := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (power_lower fit ne))
  rw [eq,Nat.succ_eq_add_one,mul_add,mul_one, number_cons] at lower
  dsimp only at lower
  have pl : s*(p+1)<2*m*p := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (p^e*number xs) bad
    rw [pow_succ] at lower
    nlinarith only [lower,sz,v]
  have lt : s<2*m := by nlinarith only [pl, Nat.zero_le s]
  refine ⟨lt, (Nat.div_lt_iff_lt_mul (by omega : 0<2*m-s)).mpr ?_⟩
  nlinarith only [pl, congrArg (fun x => p*x) (Nat.sub_add_cancel lt.le)]

theorem power_min {b p e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e)::xs)) :
    p^(xs.length+1) ≤ number ((p,e)::xs) := by
  induction xs generalizing b p e with
  | nil => simpa [number] using Nat.le_self_pow fit.2.2.2.2.1.ne' p
  | cons x xs ih =>
    obtain ⟨t,k⟩ := x
    have ht := fit.2.2.2.2.2
    have tb := ht.1
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
      ((Nat.pow_le_pow_left (by omega : p≤t) _).trans (ih ht))

theorem single_upper {m s t b e r : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs))
    (df : s<2*m) (er : r=xs.length+1) : t < r*(s/(2*m-s)+1+1) ∧ (r=1 → t ≤ s / (2*m-s)+1) := by
  have bound := next_bound fit df ab
  rw [←er] at bound
  have dp : 0<2*m-s := by omega
  have v : s < (s/(2*m-s)+1)*(2*m-s) := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have q : 2*m < (s/(2*m-s)+1+1)*(2*m-s) := by rw [add_mul,one_mul];omega
  have u := bound.trans (Nat.mul_lt_mul_of_pos_right q (by omega : 0<r))
  have l : t < r*(s/(2*m-s)+1+1) := by
    have e : (s/(2*m-s)+1+1)*(2*m-s)*r=(2*m-s)*(r*(s/(2*m-s)+1+1)) := by ring
    rw [e] at u
    exact Nat.lt_of_mul_lt_mul_left u
  exact ⟨l,fun hr => by rw [hr,one_mul] at l;omega⟩

theorem testOdd_sound {f : ℕ → Bool} {k s t : ℕ} (ok : testOdd f k s = true)
    (hs : s % 2 = 1) (ht : t % 2 = 1) (lb : s ≤ t) (ub : t < s + 2 * k) : f t = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testOdd, Bool.and_eq_true] at ok
    by_cases heq : t = s
    · exact heq ▸ ok.1
    · exact ih ok.2 (by omega) (by omega) (by omega)

theorem range_sound {lo hi t : ℕ} {f : ℕ → Bool} (ok : testRange lo hi f = true)
    (ht : Odd t) (lb : lo ≤ t) (ub : t < hi) : f t = true := by
  obtain ⟨m, hm⟩ := ht
  have htm : t % 2 = 1 := by omega
  unfold testRange at ok
  dsimp only at ok
  split at ok
  · rename_i h
    have hsm : lo % 2 = 1 := Nat.beq_eq.mp h
    exact testOdd_sound ok hsm htm lb (by omega)
  · rename_i h
    have hsm : lo % 2 ≠ 1 := fun h1 => h (Nat.beq_eq.mpr h1)
    exact testOdd_sound ok (by omega) htm (by omega) (by omega)

theorem coprime_suffix {b d : ℕ} {xs : Coordinates} (fit : TailFits b xs) (lt : d < b) :
    (number xs).Coprime d.factorial := by
  induction xs generalizing b with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨bt,_,tp,_,_,tl⟩ := fit
    have cp := tp.coprime_iff_not_dvd.mpr (fun dv : t ∣ d.factorial => (lt.trans_le bt).not_ge (tp.dvd_factorial.mp dv))
    rw [number_cons]
    exact (cp.pow_left _).mul_left (ih tl (by omega))

theorem walk_sound {z k minRem b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k minRem b m s = true) (hmin : minRem ≤ xs.length+1) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤11) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing minRem b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    cases xs with
    | nil =>
      have ep1 : e=1 := rep
      subst e
      simp only [divisorSum,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,pow_one,powerSum,zero_add] at eq lt
      have df : s<2*m := by
        by_contra! bad
        nlinarith only [eq,sz,Nat.mul_le_mul_right t bad]
      have prod : s-z = t*(2*m-s) := by
        have h := congrArg (fun x => t*x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s-z)/(2*m-s) = t := by rw [prod,Nat.mul_div_cancel _ (by omega : 0<2*m-s)]
      have rem : (s-z)%(2*m-s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod,mul_comm]⟩
      simp only [List.length_nil] at hmin
      by_cases hk : k = 0
      · subst hk
        simp only [walk, Nat.beq_refl, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
          Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
      · simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
    | cons x xs =>
      have hk : k ≠ 0 := by simp only [List.length_cons] at fuel; omega
      simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
      obtain ⟨p,j⟩ := x
      obtain ⟨df,low⟩ : s<2*m ∧ s/(2*m-s)+1≤t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r:=((p,j)::xs).length+1) rfl
      have many := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow len fuel us
      have ll : max b (s/(2*m-s)+1) ≤ t := max_le bt low
      have powlim : m*t^(xs.length+1+1)<10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have square : m * (max b (s/(2*m-s)+1) * max b (s/(2*m-s)+1)) < 10^21 := by
        rw [← sq]
        exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left ll 2).trans
          (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)))).trans_lt powlim
      rcases many with (bad|inv)|ok
      · omega
      · obtain ⟨a,c,top,v,h,hv,he⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
        simp only [noSuffix,Bool.and_eq_true] at h
        have w := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
        simp only [Bool.or_eq_true, Nat.blt_eq, he] at w
        have low2 : (max b (s/(2*m-s)+1)) * (max b (s/(2*m-s)+1)) ≤ number ((t,e)::(p,j)::xs) := by
          rw [← sq]
          exact (Nat.pow_le_pow_left ll 2).trans ((Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)).trans minpow)
        exact hasSmallFactor_sound (w.resolve_left low2.not_gt) (coprime_suffix (b:=t) ⟨le_refl _,fit.2⟩ (by omega))
      have up := ceiling_bound len tp powlim us.1
      have next := range_sound ok fit.2.2.2.1 ll up
      simp only [Bool.or_eq_true,rough_sound fit.2.2.1 (by omega)] at next
      replace next := next.resolve_left (by decide)
      have limit : (10^21-1)/t+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) t;omega
      have lt' : m*t^e*number ((p,j)::xs)<10^21 := by simpa only [number_cons,mul_assoc] using lt
      have pt := tl.1
      have power : t ≤ number ((p,j)::xs) := (show t≤p by omega).trans
        ((Nat.le_self_pow (by omega : xs.length+1≠0) p).trans (power_min tl))
      have l : m*t^e<(10^21-1)/t+1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le tp).mpr
        have := (Nat.mul_le_mul_left (m*t^e) power).trans_lt lt'
        omega
      have child := powers_sound (by omega) ep mp limit l next
      exact ih child (by simp only [List.length_cons] at hmin ⊢; omega) (by omega) (Nat.mul_pos mp (pow_pos tp _))
        (sz.trans_le (Nat.le_mul_of_pos_right _ (sPos tp e))) tl rep (by omega) (by omega) lt'
        (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using eq)

/-- The prefix has exactly this divisor sum and contains only primes below b. -/
structure Prefix (b m s : ℕ) : Prop where
  eq : s = ∑ d ∈ m.divisors, d
  lt : ∀ t : ℕ, t.Prime → t ∣ m → t<b

theorem Prefix.extend {m s b p j : ℕ} (h : Prefix b m s) (bp : b≤p) (hp : p.Prime) :
    Prefix (p+2) (m*p^j) (s*powerSum p j) := by
  have cp : m.Coprime (p^j) := (hp.coprime_iff_not_dvd.mpr (fun d => (not_lt.mpr bp) (h.lt _ hp d))).symm.pow_right _
  constructor
  · rw [cp.sum_divisors_mul,h.eq, ← ArithmeticFunction.sigma_one_apply (p^j),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,powerSum_eq_sum]
  · intro t tp dv
    rcases tp.dvd_mul.mp dv with d|d
    · have := h.lt _ tp d; omega
    · have := (Nat.prime_dvd_prime_iff_eq tp hp).mp (tp.dvd_of_dvd_pow d);omega

theorem Prefix.small {m s b n : ℕ} (h : Prefix b m s)
    (prim : ∀ d∈n.properDivisors,d.Deficient) (dv : m ∣ n) (lt : m<n) : s<2*m := by
  have defic := prim m (Nat.mem_properDivisors.mpr ⟨dv,lt⟩)
  rw [h.eq,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at defic
  omega

theorem bootstrap_bound {b m s i : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) : 9009 ≤ m ∧ (s+1152≤2*m ∨ 24 * ceiling m (s/(2*m-s)+1+1) 11 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 11)
    (le : m*t^e<220000000000) : bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have ub : t≤220000000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 693*C.p

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 4*n ∧ Covers C m.properDivisors n

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+g ≤ n) && grow g m t (n+d) d L

private theorem enlarge {C : Case} {g : ℕ} (gb : ∀ z ∈ C.gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers C S n) (h : grow g m t n last L = true) : Covers C m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def bank (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬p ∣ d))

private def bankOK (B : List ℕ) (m p : ℕ) :=
  (bank B p).Nodup ∧ (∀ d ∈ bank B p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible (bank B p) (r+j*p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK B m p) := by
  unfold bankOK; infer_instance

structure Seeded (C : Case) : Prop where
  lower : 13 ≤ C.p
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 2*(C.p+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,C.p], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (13 ≤ C.p) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 2*(C.p+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,C.p], bankOK ((L++D).take 12) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,safe,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,safe,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 4*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ [7,11,C.p]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 9≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨nd,facts,sh⟩ := bb p mem
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,?_,T,?_,?_,eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have x : z/p-v+9 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem reserve_at {C : Case} {p B a : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (size : 4*((a+3)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+3 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 3, z/p-(a+2)+i ∉ C.gaps := by
    by_cases h : z/p-(a+2) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+2-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+2-i≤a+2 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+3*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+2-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+2-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+2-i)=z/p-(a+2)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.p+2≤p) (size : 9009 ≤ B ∧ 24*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz; omega)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v,vb,out,T,hT,rsv,eT⟩ := reserve z (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powers {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) (e : ℕ) : Scaled C (A*p^e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ,←mul_assoc]
    exact lift (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

def case13 : Case := ⟨13,[2, 5, 6]⟩
def case17 : Case := ⟨17,[2, 5, 6]⟩
def case19 : Case := ⟨19,[2, 5, 6]⟩
def case23 : Case := ⟨23,[2, 5, 6]⟩
def case29 : Case := ⟨29,[2, 5, 6, 26]⟩
def case31 : Case := ⟨31,[2, 5, 6, 26]⟩
def case37 : Case := ⟨37,[2, 5, 6, 26]⟩
def case41 : Case := ⟨41,[2, 5, 6, 26]⟩
def case43 : Case := ⟨43,[2, 5, 6, 26]⟩
def case47 : Case := ⟨47,[2, 5, 6, 26]⟩
def case53 : Case := ⟨53,[2, 5, 6, 26, 59]⟩
def case59 : Case := ⟨59,[2, 5, 6, 26]⟩
def case61 : Case := ⟨61,[2, 5, 6, 26, 59]⟩
def case67 : Case := ⟨67,[2, 5, 6, 26, 59]⟩
def case71 : Case := ⟨71,[2, 5, 6, 26, 59]⟩
def case73 : Case := ⟨73,[2, 5, 6, 26, 59]⟩
def case79 : Case := ⟨79,[2, 5, 6, 26, 59]⟩
def case83 : Case := ⟨83,[2, 5, 6, 26, 59]⟩
def case89 : Case := ⟨89,[2, 5, 6, 26, 59]⟩
def casesList := [case31]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤11) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 9009 ≤ m ∧ 24*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 9009 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 24 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have hlen12 : xs.length + 1 ≤ 12 := by omega
    have h48 : m < 48 * t := by omega
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) hlen12]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 24 * t ≤ 24 * ceiling m (s/(2*m-s)+1+1) 11 := Nat.mul_le_mul_left 24 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.p+2≤b)
    (fit : TailFits b xs) (len : xs.length≤11)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower
    have tlow := ql.trans bt
    have powL : 9≤t^e := (show 9≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<220000000000 → bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possibleP (a c : ℕ) := ∃ r ∈ List.range 12, 3 ≤ r ∧
    693*a*pMin c r < 10^21 ∧
    1080*((a-1)*pDen c r) < 1001*(a*pNum c r)

instance (a c : ℕ) : Decidable (possibleP a c) := by unfold possibleP; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p i : ℕ} {xs : Coordinates}
    (pp : p.Prime) (ip : 0 < i)
    (len : 3 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::xs))
    (cap : 693*number ((p,i)::xs) < 10^21)
    (hi : 1080*number ((p,i)::xs) < 1001*divisorSum ((p,i)::xs))
    {a c : ℕ} (ap : 1 < a) (ac : 1 < c)
    (pl : a ≤ p) (fit : TailFits c xs) : possibleP a c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 693*(p^i*number xs) < 10^21 at cap
    have h1 : a*pMin c xs.length ≤ p^i*number xs :=
      Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p)) (pMin_le fit)
    have h2 : 693*a*pMin c xs.length = 693*(a*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 693 h1).trans_lt cap
  let ys := (p,i)::xs
  have low : (1080:ℚ)/1001 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 1001]; exact hi : 1080*number ys < divisorSum ys*1001)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (by omega : 0<a-1) (pDen_pos ac xs.length)
  have ub : (1080:ℚ)/1001 < (↑a*↑(pNum c xs.length))/(↑(a-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (1001:ℚ)] at ub
  exact_mod_cast ub

theorem chooseCase {p : ℕ} (hpeq : p = 31) :
    ∃ C ∈ casesList, p = C.p := by
  exact ⟨case31, by simp [casesList], hpeq⟩

theorem powerSum_lt_lim (p a : ℕ) (hp : 1 < p) : (p - 1) * powerSum p a < p * p^a := by
  have h : (p - 1) * powerSum p a + 1 = p^(a + 1) := by
    induction a with
    | zero => simp [powerSum]; omega
    | succ a ih =>
      rw [powerSum_succ_mul, mul_add, mul_one, pow_succ]
      have : (p - 1) * (p * powerSum p a) = p * ((p - 1) * powerSum p a) := by ring
      rw [this]
      have : (p - 1) + 1 = p := by omega
      nlinarith
  rw [pow_succ'] at h
  omega

theorem cofactor_facts {b q : ℕ} (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (h7b : 7 ∣ b)
    (hn : b*q < 10^21) (ha : (b*q).Abundant) (hprim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    n = 9 * 7^a7 * 11^a11 * number xs ∧
    0 < number xs ∧ 693 * number xs < 10^21 ∧ 1080 * number xs < 1001 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 9 * 7^a7 * 11^a11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons] at h
    change 3^2 * (7^a7 * (11^a11 * number xs)) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 2 * (powerSum 7 a7 * (powerSum 11 a11 * divisorSum xs)) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 2 = 13 by decide] at h
    linarith
  have abundant : 2 * (9 * 7^a7 * 11^a11 * number xs) <
      13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have cap : 693 * number xs < 10^21 := by
    have hle : 693 ≤ 9 * 7^a7 * 11^a11 := by nlinarith
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 1080 * number xs < 1001 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) ≤ (7 * 7^a7) * (11 * 11^a11) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 60)
    have h1 : 60 * (13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs) =
        13 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11)) * divisorSum xs := by ring
    have h2 : 13 * ((7 * 7^a7) * (11 * 11^a11)) * divisorSum xs =
        (7^a7 * 11^a11) * (1001 * divisorSum xs) := by ring
    have h3' : 60 * (2 * (9 * 7^a7 * 11^a11 * number xs)) =
        (7^a7 * 11^a11) * (1080 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 13 gprod)
    rw [h3', h1] at hmul
    have hlt := hmul.trans_le (hle.trans_eq h2)
    exact Nat.lt_of_mul_lt_mul_left hlt
  have half : 4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
    have bprop : b ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right b q,
      by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (by omega : 0 < b)⟩
    have bdef := hprim b bprop
    have bsig : ∑ d ∈ b.divisors, d < 2 * b := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at bdef
      omega
    have nsig : ∑ d ∈ n.divisors, d = (∑ d ∈ b.divisors, d) * (q + 1) := by
      dsimp only [n]
      rw [hcop.sum_divisors_mul, hq.divisors, Finset.sum_pair hq.ne_one.symm]
      ring
    have hq8 : 8 ≤ q := by
      have h7lt := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide, h7b, by omega⟩)
      omega
    have hdiff : (∑ d ∈ n.divisors, d) - 2 * n ≤ 2 * b := by
      rw [nsig]; dsimp only [n]; exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
    have h4 : 4 * (2 * b) ≤ b * q := by nlinarith
    exact (Nat.mul_le_mul_left 4 hdiff).trans h4
  exact ⟨nEq, mp, cap, low, sigmaEq, half⟩

theorem first_lift {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) :
    Scaled C (9*7^a7*11^a11*C.p^i) := by
  have bp : 0 < C.base := Nat.mul_pos (by decide) pp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    pp (small_reserve hm pp (by simp)) (i-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  rw [e7, e11, ep]
  unfold Case.base at sp
  convert sp using 1
  ring

theorem scan_extract {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (lt : 9*7^a7*11^a11*C.p^i*C.p^7 < 10^21) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    bootstrap 8 (C.p+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 7 (C.p+2) m s = true := by
  have pl := hm.lower
  have qpow : 0 < C.p^7 := by positivity
  have cap : (10^21-1)/C.p^7+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) (C.p^7); omega
  have small : 9*7^a7*11^a11*C.p^i < (10^21-1)/C.p^7+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have pp : 0 < C.p^i := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) b₀
  have b₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small b₁
  refine ⟨b₂, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) g₀
  have x := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 i t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (fit : TailFits (C.p+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (9*7^a7*11^a11*C.p^i*number ((t,e)::xs))) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  have pl := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.p+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h₃ := h.extend (j:=2) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have hp := h₁₁.extend (j:=i) (by omega : 11+2 ≤ C.p) pp
    simpa only [one_mul, show (3:ℕ)^2 = 9 by decide, show powerSum 3 2 = 13 by decide] using hp
  have cap : m*C.p^7 < 10^21 := by
    have lb := fit.1
    have pc : C.p^7 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.p ≤ t) 7).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 7 ≤ xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 ip cap
  have init := first_lift hm pp h7 h11 ip
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have vp : 13 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have h : 9009 ≤ m := by
      dsimp only [m]
      calc 9009 = 9 * 7 * 11 * 13 := by decide
        _ ≤ 9 * 7^a7 * 11^a11 * C.p^i := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 13*7 ≤ 13*powerSum 7 a7 := Nat.mul_le_mul_left 13 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 13*7*11 ≤ 13*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (13*powerSum 7 a7*powerSum 11 a11) (sPos pp.pos i)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [← mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v, hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u, hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p t i e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(p,i)::(t,e)::xs)
    (fit : TailFits 13 ((p,i)::(t,e)::xs)) (hpeq : p = 31) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 coords
  obtain ⟨pl, _, pp, _, ip, tl⟩ := fit
  obtain ⟨C, mem, rfl⟩ := chooseCase hpeq
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 9*7^(n.factorization 7)*11^(n.factorization 11)*C.p^i*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp h7 h11 ip tl rep ll lu zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3eq : b.factorization 3 = 2) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (hnd13 : ¬ 13 ∣ b) (hnd17 : ¬ 17 ∣ b) (hnd19 : ¬ 19 ∣ b) (hnd23 : ¬ 23 ∣ b) (hnd29 : ¬ 29 ∣ b) (hd31 : 31 ∣ b)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (hcard_lb : 11 ≤ (b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩
  have hq11 : 11 < q := largest 11 h11mem
  have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have h3n : 3 ∣ n := dvd_mul_of_dvd_left h3b _
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; omega
  obtain ⟨xs, coords, h13⟩ := primeCoordinates_693 odd h3n h5n h7n h11n
  have h3eq' : n.factorization 3 = 2 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq
  have h7pos : 0 < n.factorization 7 := ((show Nat.Prime 7 by decide).dvd_iff_one_le_factorization np.ne').mp h7n
  have h11pos : 0 < n.factorization 11 := ((show Nat.Prime 11 by decide).dvd_iff_one_le_factorization np.ne').mp h11n
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q ∣ b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no, hq.factorization]
    simp
  have qmem : (q, n.factorization q) ∈ xs := by
    have h : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega), np.ne'⟩, rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h | h
    · have := congrArg Prod.fst h; change q = 3 at this; omega
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change q = 7 at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change q = 11 at this; omega
        · exact h
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2).2
  have single := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 13 xs := tailFits_of_sorted (by decide) h13 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons, List.length_cons, List.length_cons] at h
    dsimp only [n] at h
    omega
  obtain _ | ⟨⟨p, i⟩, xs⟩ := xs
  · simp at len
  obtain _ | ⟨⟨t, e⟩, ys⟩ := xs
  · simp at len
  have hlen_lo : 7 ≤ ys.length + 1 := by
    have h := primeCoordinates_length n
    rw [coords] at h; simp only [List.length_cons] at h; dsimp only [n] at h; omega
  have hlen_hi : ys.length + 1 ≤ 11 := by
    by_contra! bad
    obtain ⟨_, _, cap, _, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos coords
    have ub := pMin_le tail
    have ld : 13 ≤ ((p,i)::(t,e)::ys).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 13) ld).trans ub
    have h693 := Nat.mul_le_mul_left 693 h
    have hbig : 10^21 ≤ 693 * pMin 13 13 := by decide +kernel
    omega
  have hp_eq : p = 31 := by
    have h31q : 31 < q := largest 31 (Nat.mem_primeFactors.mpr ⟨by decide, hd31, by omega⟩)
    have h13n : ¬ 13 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 13).dvd_mul.mp h with hb13 | hq13
      · exact hnd13 hb13
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq13; linarith
    have h17n : ¬ 17 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 17).dvd_mul.mp h with hb17 | hq17
      · exact hnd17 hb17
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq17; linarith
    have h19n : ¬ 19 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 19).dvd_mul.mp h with hb19 | hq19
      · exact hnd19 hb19
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq19; linarith
    have h23n : ¬ 23 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 23).dvd_mul.mp h with hb23 | hq23
      · exact hnd23 hb23
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq23; linarith
    have h29n : ¬ 29 ∣ n := fun h => by
      rcases (by decide : Nat.Prime 29).dvd_mul.mp h with hb29 | hq29
      · exact hnd29 hb29
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hq29; linarith
    have h31n : 31 ∣ n := dvd_mul_of_dvd_left hd31 q
    have h31m : (31, n.factorization 31) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h31n, odd.pos.ne'⟩, rfl⟩
    rw [coords] at h31m
    rcases List.mem_cons.mp h31m with h | h
    · exact absurd (congrArg Prod.fst h) (by simp)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · exact (congrArg Prod.fst h).symm
          · have hlt : p < 31 := (List.pairwise_cons.mp sorted).1 _ h
            have hge : 13 ≤ p := tail.1
            have hpm : (p, i) ∈ primeCoordinates n := by
              rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hppr : Nat.Prime p := (primeCoordinates_prime_pos hpm).1
            have hpdvd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpm).1
            have hpne13 : p ≠ 13 := fun h => h13n (h ▸ hpdvd)
            have hpne17 : p ≠ 17 := fun h => h17n (h ▸ hpdvd)
            have hpne19 : p ≠ 19 := fun h => h19n (h ▸ hpdvd)
            have hpne23 : p ≠ 23 := fun h => h23n (h ▸ hpdvd)
            have hpne29 : p ≠ 29 := fun h => h29n (h ▸ hpdvd)
            have hpne15 : p ≠ 15 := fun h => by subst h; exact absurd hppr (by decide)
            have hpne21 : p ≠ 21 := fun h => by subst h; exact absurd hppr (by decide)
            have hpne25 : p ≠ 25 := fun h => by subst h; exact absurd hppr (by decide)
            have hpne27 : p ≠ 27 := fun h => by subst h; exact absurd hppr (by decide)
            obtain ⟨k, hk⟩ := primeCoordinates_odd odd hpm
            clear h7b h11b hd31; omega
  exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos bound odd abundant primitive coords tail hp_eq single hlen_lo hlen_hi

set_option maxHeartbeats 40000000 in
private def seed31_pl : PLift (Seeded case31) := ⟨
  start (g:=26) (k:=89) (n:=5809) (last:=33)
    (L:=[1, 3, 7, 9, 11, 21, 31, 33]) (D:=[63, 77, 93, 99, 217, 231, 279, 341, 651, 693, 1023, 1953]) (by decide +kernel)⟩
theorem seed31 : Seeded case31 := seed31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_bodd_8_pl : PLift (testOdd (bootStepPred 7 21483 39936) 7 33 = true) := ⟨by decide +kernel⟩
theorem boot31_bodd_8 : testOdd (bootStepPred 7 21483 39936) 7 33 = true := boot31_bodd_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_bodd_9_pl : PLift (testOdd (bootStepPred 7 21483 39936) 37 47 = true) := ⟨by decide +kernel⟩
theorem boot31_bodd_9 : testOdd (bootStepPred 7 21483 39936) 37 47 = true := boot31_bodd_9_pl.down

theorem boot31_bcomb_10 : testOdd (bootStepPred 7 21483 39936) 44 33 = true :=
  testOdd_split_eq (by decide) (by decide) boot31_bodd_8 boot31_bodd_9

theorem boot31_b8_7 : bootstrap 8 (case31.p+2) 21483 39936 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot31_bcomb_10

theorem boot31_BL2h1_6 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 21483 || (bootBody case31) 21483 39936) = true :=
  or_right_true boot31_b8_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_BL2h2_11_pl : PLift (powLoop case31.p ((10^21-1)/(case31.p^7)+1) (bootBody case31) 29 21483 39936 1248 = true) := ⟨by decide +kernel⟩
theorem boot31_BL2h2_11 : powLoop case31.p ((10^21-1)/(case31.p^7)+1) (bootBody case31) 29 21483 39936 1248 = true := boot31_BL2h2_11_pl.down

theorem boot31_BL2_5 : powLoop case31.p ((10^21-1)/(case31.p^7)+1) (bootBody case31) 30 693 1248 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot31_BL2h1_6 boot31_BL2h2_11

theorem boot31_BL1h1_4 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 693 || (bootP case31) 693 1248) = true :=
  or_right_true boot31_BL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_bodd_17_pl : PLift (testOdd (bootStepPred 7 236313 442624) 17 33 = true) := ⟨by decide +kernel⟩
theorem boot31_bodd_17 : testOdd (bootStepPred 7 236313 442624) 17 33 = true := boot31_bodd_17_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_bodd_18_pl : PLift (testOdd (bootStepPred 7 236313 442624) 23 67 = true) := ⟨by decide +kernel⟩
theorem boot31_bodd_18 : testOdd (bootStepPred 7 236313 442624) 23 67 = true := boot31_bodd_18_pl.down

theorem boot31_bcomb_19 : testOdd (bootStepPred 7 236313 442624) 40 33 = true :=
  testOdd_split_eq (by decide) (by decide) boot31_bodd_17 boot31_bodd_18

theorem boot31_b8_16 : bootstrap 8 (case31.p+2) 236313 442624 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot31_bcomb_19

theorem boot31_BL2h1_15 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 236313 || (bootBody case31) 236313 442624) = true :=
  or_right_true boot31_b8_16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_BL2h2_20_pl : PLift (powLoop case31.p ((10^21-1)/(case31.p^7)+1) (bootBody case31) 29 236313 442624 13832 = true) := ⟨by decide +kernel⟩
theorem boot31_BL2h2_20 : powLoop case31.p ((10^21-1)/(case31.p^7)+1) (bootBody case31) 29 236313 442624 13832 = true := boot31_BL2h2_20_pl.down

theorem boot31_BL2_14 : powLoop case31.p ((10^21-1)/(case31.p^7)+1) (bootBody case31) 30 7623 13832 13832 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot31_BL2h1_15 boot31_BL2h2_20

theorem boot31_BL1h1_13 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 7623 || (bootP case31) 7623 13832) = true :=
  or_right_true boot31_BL2_14

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_BL1h2_21_pl : PLift (powLoop 11 ((10^21-1)/(case31.p^7)+1) (bootP case31) 28 7623 13832 104 = true) := ⟨by decide +kernel⟩
theorem boot31_BL1h2_21 : powLoop 11 ((10^21-1)/(case31.p^7)+1) (bootP case31) 28 7623 13832 104 = true := boot31_BL1h2_21_pl.down

theorem boot31_BL1h2_12 : powLoop 11 ((10^21-1)/(case31.p^7)+1) (bootP case31) 29 693 1248 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot31_BL1h1_13 boot31_BL1h2_21

theorem boot31_BL1_3 : powLoop 11 ((10^21-1)/(case31.p^7)+1) (bootP case31) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot31_BL1h1_4 boot31_BL1h2_12

theorem boot31_BL0h1_2 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 63 || (boot11 case31) 63 104) = true :=
  or_right_true boot31_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_bodd_29_pl : PLift (testOdd (bootStepPred 7 150381 284544) 5 33 = true) := ⟨by decide +kernel⟩
theorem boot31_bodd_29 : testOdd (bootStepPred 7 150381 284544) 5 33 = true := boot31_bodd_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_bodd_30_pl : PLift (testOdd (bootStepPred 7 150381 284544) 9 43 = true) := ⟨by decide +kernel⟩
theorem boot31_bodd_30 : testOdd (bootStepPred 7 150381 284544) 9 43 = true := boot31_bodd_30_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_bodd_31_pl : PLift (testOdd (bootStepPred 7 150381 284544) 36 61 = true) := ⟨by decide +kernel⟩
theorem boot31_bodd_31 : testOdd (bootStepPred 7 150381 284544) 36 61 = true := boot31_bodd_31_pl.down

theorem boot31_bcomb_32 : testOdd (bootStepPred 7 150381 284544) 14 33 = true :=
  testOdd_split_eq (by decide) (by decide) boot31_bodd_29 boot31_bodd_30

theorem boot31_bcomb_33 : testOdd (bootStepPred 7 150381 284544) 50 33 = true :=
  testOdd_split_eq (by decide) (by decide) boot31_bcomb_32 boot31_bodd_31

theorem boot31_b8_28 : bootstrap 8 (case31.p+2) 150381 284544 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot31_bcomb_33

theorem boot31_BL2h1_27 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 150381 || (bootBody case31) 150381 284544) = true :=
  or_right_true boot31_b8_28

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_BL2h2_34_pl : PLift (powLoop case31.p ((10^21-1)/(case31.p^7)+1) (bootBody case31) 29 150381 284544 8892 = true) := ⟨by decide +kernel⟩
theorem boot31_BL2h2_34 : powLoop case31.p ((10^21-1)/(case31.p^7)+1) (bootBody case31) 29 150381 284544 8892 = true := boot31_BL2h2_34_pl.down

theorem boot31_BL2_26 : powLoop case31.p ((10^21-1)/(case31.p^7)+1) (bootBody case31) 30 4851 8892 8892 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot31_BL2h1_27 boot31_BL2h2_34

theorem boot31_BL1h1_25 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 4851 || (bootP case31) 4851 8892) = true :=
  or_right_true boot31_BL2_26

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_BL1h2_35_pl : PLift (powLoop 11 ((10^21-1)/(case31.p^7)+1) (bootP case31) 29 4851 8892 741 = true) := ⟨by decide +kernel⟩
theorem boot31_BL1h2_35 : powLoop 11 ((10^21-1)/(case31.p^7)+1) (bootP case31) 29 4851 8892 741 = true := boot31_BL1h2_35_pl.down

theorem boot31_BL1_24 : powLoop 11 ((10^21-1)/(case31.p^7)+1) (bootP case31) 30 441 741 741 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot31_BL1h1_25 boot31_BL1h2_35

theorem boot31_BL0h1_23 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 441 || (boot11 case31) 441 741) = true :=
  or_right_true boot31_BL1_24

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot31_BL0h2_36_pl : PLift (powLoop 7 ((10^21-1)/(case31.p^7)+1) (boot11 case31) 28 441 741 13 = true) := ⟨by decide +kernel⟩
theorem boot31_BL0h2_36 : powLoop 7 ((10^21-1)/(case31.p^7)+1) (boot11 case31) 28 441 741 13 = true := boot31_BL0h2_36_pl.down

theorem boot31_BL0h2_22 : powLoop 7 ((10^21-1)/(case31.p^7)+1) (boot11 case31) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot31_BL0h1_23 boot31_BL0h2_36

theorem boot31_btop_1 : powLoop 7 ((10^21-1)/(case31.p^7)+1) (boot11 case31) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot31_BL0h1_2 boot31_BL0h2_22

theorem boot31 : scanBoot case31 = true := boot31_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_2_1_pl : PLift (scanGap1 case31 2 = true) := ⟨by decide +kernel⟩
theorem gap31_2_1 : scanGap1 case31 2 = true := gap31_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_2_2_pl : PLift (scanGap2 case31 2 = true) := ⟨by decide +kernel⟩
theorem gap31_2_2 : scanGap2 case31 2 = true := gap31_2_2_pl.down

theorem gap31_2 : scanGap case31 2 = true := powers_split gap31_2_1 gap31_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_5_1_pl : PLift (scanGap1 case31 5 = true) := ⟨by decide +kernel⟩
theorem gap31_5_1 : scanGap1 case31 5 = true := gap31_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_5_2_pl : PLift (scanGap2 case31 5 = true) := ⟨by decide +kernel⟩
theorem gap31_5_2 : scanGap2 case31 5 = true := gap31_5_2_pl.down

theorem gap31_5 : scanGap case31 5 = true := powers_split gap31_5_1 gap31_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_6_wodd_8_pl : PLift (testOdd (walkStepPred 6 10 7 21483 39936) 13 33 = true) := ⟨by decide +kernel⟩
theorem gap31_6_wodd_8 : testOdd (walkStepPred 6 10 7 21483 39936) 13 33 = true := gap31_6_wodd_8_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_6_wodd_9_pl : PLift (testOdd (walkStepPred 6 10 7 21483 39936) 31 59 = true) := ⟨by decide +kernel⟩
theorem gap31_6_wodd_9 : testOdd (walkStepPred 6 10 7 21483 39936) 31 59 = true := gap31_6_wodd_9_pl.down

theorem gap31_6_wcomb_10 : testOdd (walkStepPred 6 10 7 21483 39936) 44 33 = true :=
  testOdd_split_eq (by decide) (by decide) gap31_6_wodd_8 gap31_6_wodd_9

theorem gap31_6_wtop_7 : walk 6 11 7 (case31.p+2) 21483 39936 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap31_6_wcomb_10

theorem gap31_6_GL2h1_6 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 21483 || (gapBody case31 6) 21483 39936) = true :=
  or_right_true (or_right_true gap31_6_wtop_7)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_6_GL2h2_11_pl : PLift (powLoop case31.p ((10^21-1)/(case31.p^7)+1) (gapBody case31 6) 29 21483 39936 1248 = true) := ⟨by decide +kernel⟩
theorem gap31_6_GL2h2_11 : powLoop case31.p ((10^21-1)/(case31.p^7)+1) (gapBody case31 6) 29 21483 39936 1248 = true := gap31_6_GL2h2_11_pl.down

theorem gap31_6_GL2_5 : powLoop case31.p ((10^21-1)/(case31.p^7)+1) (gapBody case31 6) 30 693 1248 1248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap31_6_GL2h1_6 gap31_6_GL2h2_11

theorem gap31_6_GL1h1_4 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 693 || (gapP case31 6) 693 1248) = true :=
  or_right_true gap31_6_GL2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_6_GL1h2_12_pl : PLift (powLoop 11 ((10^21-1)/(case31.p^7)+1) (gapP case31 6) 29 693 1248 104 = true) := ⟨by decide +kernel⟩
theorem gap31_6_GL1h2_12 : powLoop 11 ((10^21-1)/(case31.p^7)+1) (gapP case31 6) 29 693 1248 104 = true := gap31_6_GL1h2_12_pl.down

theorem gap31_6_GL1_3 : powLoop 11 ((10^21-1)/(case31.p^7)+1) (gapP case31 6) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap31_6_GL1h1_4 gap31_6_GL1h2_12

theorem gap31_6_GL0h1_2 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 63 || (gap11 case31 6) 63 104) = true :=
  or_right_true gap31_6_GL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_6_GL0h1_14_pl : PLift ((Nat.ble ((10^21-1)/(case31.p^7)+1) 441 || (gap11 case31 6) 441 741) = true) := ⟨by decide +kernel⟩
theorem gap31_6_GL0h1_14 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 441 || (gap11 case31 6) 441 741) = true := gap31_6_GL0h1_14_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_6_GL1h1_18_pl : PLift ((Nat.ble ((10^21-1)/(case31.p^7)+1) 33957 || (gapP case31 6) 33957 62400) = true) := ⟨by decide +kernel⟩
theorem gap31_6_GL1h1_18 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 33957 || (gapP case31 6) 33957 62400) = true := gap31_6_GL1h1_18_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_6_GL1h2_19_pl : PLift (powLoop 11 ((10^21-1)/(case31.p^7)+1) (gapP case31 6) 29 33957 62400 5200 = true) := ⟨by decide +kernel⟩
theorem gap31_6_GL1h2_19 : powLoop 11 ((10^21-1)/(case31.p^7)+1) (gapP case31 6) 29 33957 62400 5200 = true := gap31_6_GL1h2_19_pl.down

theorem gap31_6_GL1_17 : powLoop 11 ((10^21-1)/(case31.p^7)+1) (gapP case31 6) 30 3087 5200 5200 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap31_6_GL1h1_18 gap31_6_GL1h2_19

theorem gap31_6_GL0h1_16 : (Nat.ble ((10^21-1)/(case31.p^7)+1) 3087 || (gap11 case31 6) 3087 5200) = true :=
  or_right_true gap31_6_GL1_17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_6_GL0h2_20_pl : PLift (powLoop 7 ((10^21-1)/(case31.p^7)+1) (gap11 case31 6) 27 3087 5200 13 = true) := ⟨by decide +kernel⟩
theorem gap31_6_GL0h2_20 : powLoop 7 ((10^21-1)/(case31.p^7)+1) (gap11 case31 6) 27 3087 5200 13 = true := gap31_6_GL0h2_20_pl.down

theorem gap31_6_GL0h2_15 : powLoop 7 ((10^21-1)/(case31.p^7)+1) (gap11 case31 6) 28 441 741 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap31_6_GL0h1_16 gap31_6_GL0h2_20

theorem gap31_6_GL0h2_13 : powLoop 7 ((10^21-1)/(case31.p^7)+1) (gap11 case31 6) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap31_6_GL0h1_14 gap31_6_GL0h2_15

theorem gap31_6_gtop_1 : powLoop 7 ((10^21-1)/(case31.p^7)+1) (gap11 case31 6) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap31_6_GL0h1_2 gap31_6_GL0h2_13

theorem gap31_6 : scanGap case31 6 = true := gap31_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_26_1_pl : PLift (scanGap1 case31 26 = true) := ⟨by decide +kernel⟩
theorem gap31_26_1 : scanGap1 case31 26 = true := gap31_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap31_26_2_pl : PLift (scanGap2 case31 26 = true) := ⟨by decide +kernel⟩
theorem gap31_26_2 : scanGap2 case31 26 = true := gap31_26_2_pl.down

theorem gap31_26 : scanGap case31 26 = true := powers_split gap31_26_1 gap31_26_2

theorem scan31 : ScanOK case31 := ⟨boot31, fun z hz => by
  simp only [case31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap31_2
  · exact gap31_5
  · exact gap31_6
  · exact gap31_26
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed31, scan31⟩, by simp⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T, sub, s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.cast_sum, s, Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T, ?_, val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd, ?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.NineSevenElevenSieveChild2

theorem omaChildProof2 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro b q h3eq h5b hcard h7b h11b hnd13 hnd17 hnd19 hnd23 hnd29 hd31 hb hq _hq3 hcop largest _n bound odd abundant primitive _three _many _E _P _R _G _gap _dvd _pos _cover
  exact OMA.NineSevenElevenSieveChild2.filtered abundant (OMA.NineSevenElevenSieveChild2.represent OMA.NineSevenElevenSieveChild2.verified
    b q hb hq hcop largest h3eq h5b h7b h11b hnd13 hnd17 hnd19 hnd23 hnd29 hd31 bound odd abundant primitive hcard)

end

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4: v_3=2, 5∤, 7∣, 11∣, omega >= 11
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/-! The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 220000000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.NineSevenElevenSieveChild3
open Finset
abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

def LastSingle : Coordinates → Prop
  | [] => True
  | [x] => x.2 = 1
  | _ :: y :: ys => LastSingle (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      simpa [tailMinimum, number] using hpq.trans (Nat.le_self_pow he.ne' q)
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht)
      exact Nat.mul_le_mul first rest

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if primeTest p then p else advance fuel (p+1)

theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((primeTest_true p).mpr prime)
      exact ih (by omega)

theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

def pMin : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q*pMin (q+1) r

theorem pMin_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    pMin p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [pMin,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have base := lower.trans (Nat.le_self_pow positive.ne' q)
    have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact Nat.mul_le_mul base tail

def pCeil : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*pCeil (q+1) r

theorem pCeil_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ pCeil p r := by
  induction r generalizing p with
  | zero => simp [pCeil]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_pCeil {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ pCeil p xs.length := by
  induction xs generalizing p with
  | nil => simp [pCeil]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

def pNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * pNum (q+1) r

def pDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * pDen (q+1) r

theorem pDen_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<pDen p r := by
  induction r generalizing p with
  | zero => simp [pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem pCeil_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    pCeil p r = (pNum p r : ℚ) / pDen p r := by
  induction r generalizing p with
  | zero => simp [pCeil,pNum,pDen]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [pCeil,pNum,pDen]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)]; rfl


theorem pMin_mono_length {p : ℕ} (hp : 1 ≤ p) : Monotone (pMin p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r generalizing p with
  | zero =>
    simp only [pMin, mul_one]
    exact hp.trans (advance_ge p 32)
  | succ r ih =>
    simp only [pMin]
    exact Nat.mul_le_mul_left _ (ih (by omega))

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

theorem primeCoordinates_693 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: xs ∧
      ∀ x ∈ xs, 13 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have ht3 (p : ℕ) (hp' : p ∈ t3) : 13 ≤ p := by
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := fun p hp' => (by decide : 11 ≤ 13).trans (ht3 p hp')
  have hlo7 : ∀ p ∈ t2, 7 ≤ p := by
    intro p hp'; by_cases h : p = 11; · omega
    exact (by decide : 7 ≤ 11).trans (hlo11 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  have hlo3 : ∀ p ∈ t1, 3 ≤ p := by
    intro p hp'; by_cases h : p = 7; · omega
    exact (by decide : 3 ≤ 7).trans (hlo7 p (Finset.mem_erase.mpr ⟨h, hp'⟩))
  refine ⟨t3.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp3, Finset.sort_insert (· ≤ ·) hlo3 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h7t1, Finset.sort_insert (· ≤ ·) hlo7 (Finset.notMem_erase _ _),
      ← Finset.insert_erase h11t2, Finset.sort_insert (· ≤ ·) hlo11 (Finset.notMem_erase _ _)]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ht3 p ((Finset.mem_sort (· ≤ ·)).mp hp)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem lastSingle_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : e=1) : LastSingle xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastSingle,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

private theorem beq_false_iff {a b : ℕ} : (Nat.beq a b = false) ↔ a ≠ b :=
  ⟨fun h hab => by subst hab; exact Bool.noConfusion (h.symm.trans (Nat.beq_refl a)),
   fun h => Bool.eq_false_iff.mpr (fun ht => h (Nat.beq_eq.mp ht))⟩

def multiplier (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if Nat.beq (m%n) 0 then 1 else
    let u := multiplier (m%n) n k
    m - m*u/n

def sieve (m s z : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  !(Nat.beq (z % Nat.gcd (2*m) s) 0) ||
  (let c := multiplier (2*m) s 105
   let a := (c*(2*m))%s
   let b := (c*z)%s
   (Nat.blt 0 a && Nat.blt 0 b) && next a b ((a*(10^21/m)+b)/s))


def powLoop (p cap : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, m, s, s₀ =>
    let x := m*p
    let y := s*p+s₀
    Nat.ble cap x || (f x y && powLoop p cap f k x y s₀)

def powers (p cap m s : ℕ) (f : ℕ → ℕ → Bool) : Bool := powLoop p cap f 30 m s s

theorem powers_split {p cap m s : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s)) = true)
    (h2 : powLoop p cap f 29 (m*p) (s*p + s) s = true) :
    powers p cap m s f = true := by
  rw [powers, powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩
def ceiling (m u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if Nat.blt (m*(i*u)^(i+1)) (10^21) then (i+1)*u else ceiling m u i

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]

def hasSmallFactor (lim y : ℕ) : Bool :=
  smallPrimes.any fun q => Nat.ble q lim && Nat.beq (y % q) 0

def rough (p : ℕ) : Bool :=
  !(Nat.beq (p % 3) 0) && !(Nat.beq (p % 5) 0) && !(Nat.beq (p % 7) 0) &&
  (Nat.ble p 101 ||
    (!(Nat.beq (p % 11) 0) && !(Nat.beq (p % 13) 0) && !(Nat.beq (p % 17) 0) &&
     !(Nat.beq (p % 19) 0) && !(Nat.beq (p % 23) 0) && !(Nat.beq (p % 29) 0) &&
     !(Nat.beq (p % 31) 0) && !(Nat.beq (p % 37) 0) && !(Nat.beq (p % 41) 0) &&
     !(Nat.beq (p % 43) 0) && !(Nat.beq (p % 47) 0) && !(Nat.beq (p % 53) 0) &&
     !(Nat.beq (p % 59) 0) && !(Nat.beq (p % 61) 0) && !(Nat.beq (p % 67) 0) &&
     !(Nat.beq (p % 71) 0) && !(Nat.beq (p % 73) 0) && !(Nat.beq (p % 79) 0) &&
     !(Nat.beq (p % 83) 0) && !(Nat.beq (p % 89) 0) && !(Nat.beq (p % 97) 0) &&
     !(Nat.beq (p % 101) 0)))

def testOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, t => f t && testOdd f k (t + 2)

def testRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  let s := if Nat.beq (lo % 2) 1 then lo else lo + 1
  testOdd f ((hi - s + 1) / 2) s

def noSuffix (s lo a b top : ℕ) : Bool :=
  Nat.ble top 4 && (List.range top).all fun j =>
    let y := (s*(j+1)-b)/a
    Nat.blt y (lo*lo) || hasSmallFactor (min (lo-1) 101) y

def step (z minRem : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 11) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, minRem, q, m, s =>
    if Nat.beq k 0 then
      Nat.ble (2*m) s ||
      (let d := 2*m - s
       Nat.blt 1 minRem || !(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d)))
    else
      step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    bootstrap 8 (C.p+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      bootstrap 8 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powers 7 cap 9 13 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  Nat.ble cap (9*7) ||
    powers 11 cap (9*7) (13*7 + 13) fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/(C.p^7)+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s) 29 (9*7) (13*7 + 13) 13

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true

theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2⟩

theorem powLoop_split_eq {p cap k k1 m s s₀ m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * p = m1) (hs : s * p + s₀ = s1)
    (h1 : (Nat.ble cap m1 || f m1 s1) = true)
    (h2 : powLoop p cap f k m1 s1 s₀ = true) :
    powLoop p cap f k1 m s s₀ = true := by
  subst hk; subst hm; subst hs; exact powLoop_split h1 h2

theorem or_right_true {a b : Bool} (hb : b = true) : (a || b) = true := by
  simp [hb]

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa [testOdd] using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, testOdd]
    rw [testOdd, Bool.and_eq_true] at h1
    rw [Bool.and_eq_true]
    exact ⟨h1.1, ih h1.2 (by simpa [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2)⟩

theorem testOdd_split_eq {f : ℕ → Bool} {a b c s s2 : ℕ}
    (hc : a + b = c) (hs : s + 2 * a = s2)
    (h1 : testOdd f a s = true) (h2 : testOdd f b s2 = true) :
    testOdd f c s = true := by
  subst hc; subst hs; exact testOdd_split h1 h2

theorem testOdd_one {f : ℕ → Bool} {s : ℕ} (h : f s = true) :
    testOdd f 1 s = true := by
  simp [testOdd, h]

def bootBody (C : Case) (m s : ℕ) : Bool :=
  bootstrap 8 (C.p+2) m s

def bootP (C : Case) (m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (bootBody C)

def boot11 (C : Case) (m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (bootP C)

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 7 (C.p+2) m s

def gapP (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/(C.p^7)+1) m s (gapBody C z)

def gap11 (C : Case) (z m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/(C.p^7)+1) m s (gapP C z)

def bootStepPred (i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))

theorem boot_from_testOdd {i b m s count start : ℕ}
    (hpre : (Nat.ble 9009 m && (Nat.ble (s+1152) (2*m) || Nat.ble (24 * ceiling m (s/(2*m-s)+1+1) 11) m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11) - start + 1) / 2) = count)
    (hodd : testOdd (bootStepPred i m s) count start = true) :
    bootstrap (i + 1) b m s = true := by
  have hr : testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 11))
      (fun t => !(rough t) || powers t 220000000000 m s (bootstrap i (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold bootstrap
  rw [hpre, hr]
  simp

def walkStepPred (z k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))

theorem walk_from_testOdd {z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hst : (if Nat.beq ((max q (s/(2*m-s)+1)) % 2) 1 then max q (s/(2*m-s)+1) else max q (s/(2*m-s)+1) + 1) = start)
    (hcnt : ((ceiling m (s/(2*m-s)+1+1) 11 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z (k+1) minRem m s) count start = true) :
    walk z (k + 2) minRem q m s = true := by
  have hr : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 11)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z (k+1) (minRem - 1) (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk
  change step z minRem (walk z (k+1) (minRem - 1)) q m s = true
  unfold step
  dsimp only
  rw [hhead, hr]
  simp

theorem sieve_sound {m s z y : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (ob : sieve m s z next = true)
    (hm : 0 < m) (hs : 0 < s) (lt : m*y < 10^21) (dv : s ∣ 2*(m*y)+z) :
    ∃ a b top j : ℕ, next a b top = true ∧ j < top ∧ (s*(j+1)-b)/a = y := by
  simp only [sieve,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_false_iff,Nat.blt_eq] at ob
  rcases ob with bad|⟨⟨ap,bp⟩,rest⟩
  · exfalso
    apply bad
    have aux := (Nat.gcd_dvd_right (2*m) s).trans dv
    rw [← mul_assoc 2] at aux
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) s) y)).mpr aux)
  let c := multiplier (2*m) s 105
  let a := (c*(2*m))%s
  let b := (c*z)%s
  change 0 < a at ap
  change 0 < b at bp
  have hm' : s ∣ a*y+b := by
    have h := dvd_mul_of_dvd_right dv c
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
      Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h
  obtain ⟨j,ej⟩ := hm'
  have xu : y ≤ 10^21/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact lt.le)
  have jl : 1 ≤ j := by by_contra! hj; rw [show j=0 by omega,mul_zero] at ej; omega
  have ju : j ≤ (a*(10^21/m)+b)/s := (Nat.le_div_iff_mul_le hs).mpr (by
    rw [mul_comm,← ej]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ xu) _)
  refine ⟨a,b,(a*(10^21/m)+b)/s,j-1,rest,by omega,?_⟩
  rw [show j-1+1=j by omega,← ej, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap]

theorem sPos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; exact Nat.add_pos_right _ (pow_pos hp _)
theorem pow_le_sum (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact Nat.le_add_left ..

theorem tail_pos {b : ℕ} {xs : Coordinates} (fit : TailFits b xs) : 0 < number xs := by
  induction xs generalizing b with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    obtain ⟨p,e⟩ := x
    exact Nat.mul_pos (pow_pos fit.2.2.1.pos _) (ih fit.2.2.2.2.2)

theorem sum_large (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.mul_le_mul (pow_le_sum x.1 x.2) ih

theorem strict_sum {p e b : ℕ} {xs : Coordinates} (fit : TailFits b ((p,e)::xs)) :
    number ((p,e)::xs) < divisorSum ((p,e)::xs) := by
  obtain ⟨_,_,pr,_,ep,tl⟩ := fit
  cases e with
  | zero => omega
  | succ e =>
    have lt : p^(e+1) < powerSum p (e+1) := Nat.lt_add_of_pos_left (sPos pr.pos e)
    exact (Nat.mul_lt_mul_of_pos_right lt (tail_pos tl)).trans_le
      (Nat.mul_le_mul_left _ (sum_large xs))

/-- Compare each geometric factor with p/(p-1), then sum the losses. -/
theorem slope {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
  induction xs generalizing p with
  | nil => simp [number, divisorSum]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨pt,_,_,_,_,tl⟩ := fit
    have h : p * powerSum t e ≤ p*t^e + powerSum t e := by
      have eq := powerSum_succ_mul t e
      rw [powerSum,pow_succ] at eq
      obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le pt
      nlinarith only [eq, Nat.mul_le_mul_left k (pow_le_sum t e),
        congrArg (fun v => v * powerSum t e) ek,congrArg (fun v => v * t^e) ek]
    have ht : p*divisorSum xs ≤ p*number xs + xs.length*divisorSum xs := by
      have sub : TailFits p xs := by
        cases xs with
        | nil => trivial
        | cons x xs => obtain ⟨u,f⟩ := x; exact ⟨by have := tl.1; omega,tl.2⟩
      exact ih sub
    change p*(powerSum t e*divisorSum xs) ≤ p*(t^e*number xs) + (xs.length+1)*(powerSum t e*divisorSum xs)
    nlinarith only [Nat.mul_le_mul_right (divisorSum xs) h, Nat.mul_le_mul_left (t^e) ht,
      Nat.mul_le_mul_right (xs.length*divisorSum xs) (pow_le_sum t e)]

theorem next_bound {m s b t e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (defic : s < 2*m)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) :
    (2*m-s)*t < 2*m*(xs.length+1) := by
  have r := slope (p:=t) (xs:=(t,e)::xs) ⟨le_rfl,fit.2⟩
  rw [List.length_cons] at r
  have h := Nat.mul_lt_mul_of_pos_left ab fit.2.2.1.pos
  have hs := Nat.mul_le_mul_left (2*m) r
  suffices hb : (2*m-s)*t*divisorSum ((t,e)::xs)<2*m*(xs.length+1)*divisorSum ((t,e)::xs) from
    Nat.lt_of_mul_lt_mul_right hb
  nlinarith only [h,hs,congrArg (fun x => x*t*divisorSum ((t,e)::xs)) (Nat.sub_add_cancel defic.le)]

theorem pow_loop {k p cap s₀ m₀ d e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (low : d<e) (hi : e≤d+k) (bound : m₀*p^e < cap)
    (ok : powLoop p cap f k (m₀*p^d) (s₀*powerSum p d) s₀ = true) :
    f (m₀*p^e) (s₀*powerSum p e) = true := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have lt : m₀*p^(d+1) < cap :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp low)).trans_lt bound
    rw [powLoop, mul_assoc m₀, ← pow_succ, show s₀*powerSum p d*p+s₀ = s₀*powerSum p (d+1) by
      rw [powerSum_succ_mul]; ring] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,not_le.mpr lt,false_or] at ok
    rcases (show d+1≤e from low).eq_or_lt with h|h
    · simpa only [h] using ok.1
    · exact ih h (by omega) ok.2

theorem powers_sound {p cap m s e : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 5≤p) (ep : 0<e) (mp : 0 < m) (capH : cap≤10^21) (ub : m*p^e<cap)
    (ok : powers p cap m s f = true) : f (m*p^e) (s*powerSum p e) = true := by
  have eu : e ≤ 30 := by
    by_contra! bad
    have lt : 5^31 ≤ m*p^e := (Nat.pow_le_pow_left hp _).trans
      ((Nat.pow_le_pow_right (by omega : 0<p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    exact (by decide : ¬5^31<10^21) (lt.trans_lt (ub.trans_le capH))
  apply pow_loop (k:=30) (d:=0) (f:=f) (by omega) ep eu ub
  simpa [powers, powerSum] using ok

theorem hasSmallFactor_sound {lim y : ℕ} (h : hasSmallFactor lim y = true) :
    ¬ y.Coprime lim.factorial := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨q, hqm, hqle, hqmod⟩ := h
  have hqp : q.Prime := by
    revert hqm
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  have hqd1 : q ∣ y := Nat.dvd_of_mod_eq_zero hqmod
  have hqd2 : q ∣ lim.factorial := hqp.dvd_factorial.mpr hqle
  intro hcop
  have h1 := Nat.dvd_gcd hqd1 hqd2
  rw [hcop.gcd_eq_one] at h1
  exact hqp.not_dvd_one h1

theorem not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    (!(Nat.beq (p % q) 0)) = true := by
  simp only [Bool.not_eq_true', beq_false_iff]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

theorem rough_sound {p : ℕ} (hp : p.Prime) (lb : 7 < p) : rough p = true := by
  unfold rough
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨not_mod_zero_of_prime hp (by decide) (by omega),
            not_mod_zero_of_prime hp (by decide) (by omega)⟩,
            not_mod_zero_of_prime hp (by decide) (by omega)⟩, ?_⟩
  by_cases h101 : p ≤ 101
  · exact Or.inl h101
  · right
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      not_mod_zero_of_prime hp (by decide) (by omega),
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩,
      not_mod_zero_of_prime hp (by decide) (by omega)⟩

theorem ceiling_bound {t m u l k : ℕ} (lk : l≤k)
    (tp : 0 < t) (size : m*t^l<10^21) (lt : t<l*u) : t<ceiling m u k := by
  induction k generalizing l with
  | zero => simp only [show l=0 by omega,zero_mul] at lt;omega
  | succ k ih =>
    rw [ceiling]
    simp only [Nat.blt_eq]
    split
    · exact lt.trans_le (Nat.mul_le_mul_right u lk)
    · rename_i bad
      by_cases h : l≤k
      · exact ih h size lt
      have eq : l=k+1 := by omega
      subst l
      have hl : t<k*u := by
        by_contra! h
        exact bad ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left h _)).trans_lt size)
      apply ih (l:=k) le_rfl _ hl
      exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right tp (Nat.le_succ _))).trans_lt size

theorem power_lower {p e b : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ []) :
    (p+1)*p^e*number xs < divisorSum ((p,e+1)::xs) := by
  change _ < powerSum p (e+1)*divisorSum xs
  have le : (p+1)*p^e ≤ powerSum p (e+1) := by
    rw [powerSum, pow_succ];nlinarith only [pow_le_sum p e]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨q,f⟩ := x
    exact (Nat.mul_lt_mul_of_pos_left (strict_sum fit.2.2.2.2.2) (by have := fit.2.2.1.pos; positivity : 0<(p+1)*p^e)).trans_le (Nat.mul_le_mul_right _ le)

theorem first_lower {p e b s m z : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e+1)::xs)) (ne : xs ≠ [])
    (sz : z<s) (eq : s*divisorSum ((p,e+1)::xs) = 2*(m*number ((p,e+1)::xs))+z) :
    s<2*m ∧ s/(2*m-s)+1≤p := by
  have lower := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (power_lower fit ne))
  rw [eq,Nat.succ_eq_add_one,mul_add,mul_one, number_cons] at lower
  dsimp only at lower
  have pl : s*(p+1)<2*m*p := by
    by_contra! bad
    have v := Nat.mul_le_mul_right (p^e*number xs) bad
    rw [pow_succ] at lower
    nlinarith only [lower,sz,v]
  have lt : s<2*m := by nlinarith only [pl, Nat.zero_le s]
  refine ⟨lt, (Nat.div_lt_iff_lt_mul (by omega : 0<2*m-s)).mpr ?_⟩
  nlinarith only [pl, congrArg (fun x => p*x) (Nat.sub_add_cancel lt.le)]

theorem power_min {b p e : ℕ} {xs : Coordinates}
    (fit : TailFits b ((p,e)::xs)) :
    p^(xs.length+1) ≤ number ((p,e)::xs) := by
  induction xs generalizing b p e with
  | nil => simpa [number] using Nat.le_self_pow fit.2.2.2.2.1.ne' p
  | cons x xs ih =>
    obtain ⟨t,k⟩ := x
    have ht := fit.2.2.2.2.2
    have tb := ht.1
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.le_self_pow fit.2.2.2.2.1.ne' p)
      ((Nat.pow_le_pow_left (by omega : p≤t) _).trans (ih ht))

theorem single_upper {m s t b e r : ℕ} {xs : Coordinates}
    (fit : TailFits b ((t,e)::xs)) (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs))
    (df : s<2*m) (er : r=xs.length+1) : t < r*(s/(2*m-s)+1+1) ∧ (r=1 → t ≤ s / (2*m-s)+1) := by
  have bound := next_bound fit df ab
  rw [←er] at bound
  have dp : 0<2*m-s := by omega
  have v : s < (s/(2*m-s)+1)*(2*m-s) := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have q : 2*m < (s/(2*m-s)+1+1)*(2*m-s) := by rw [add_mul,one_mul];omega
  have u := bound.trans (Nat.mul_lt_mul_of_pos_right q (by omega : 0<r))
  have l : t < r*(s/(2*m-s)+1+1) := by
    have e : (s/(2*m-s)+1+1)*(2*m-s)*r=(2*m-s)*(r*(s/(2*m-s)+1+1)) := by ring
    rw [e] at u
    exact Nat.lt_of_mul_lt_mul_left u
  exact ⟨l,fun hr => by rw [hr,one_mul] at l;omega⟩

theorem testOdd_sound {f : ℕ → Bool} {k s t : ℕ} (ok : testOdd f k s = true)
    (hs : s % 2 = 1) (ht : t % 2 = 1) (lb : s ≤ t) (ub : t < s + 2 * k) : f t = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testOdd, Bool.and_eq_true] at ok
    by_cases heq : t = s
    · exact heq ▸ ok.1
    · exact ih ok.2 (by omega) (by omega) (by omega)

theorem range_sound {lo hi t : ℕ} {f : ℕ → Bool} (ok : testRange lo hi f = true)
    (ht : Odd t) (lb : lo ≤ t) (ub : t < hi) : f t = true := by
  obtain ⟨m, hm⟩ := ht
  have htm : t % 2 = 1 := by omega
  unfold testRange at ok
  dsimp only at ok
  split at ok
  · rename_i h
    have hsm : lo % 2 = 1 := Nat.beq_eq.mp h
    exact testOdd_sound ok hsm htm lb (by omega)
  · rename_i h
    have hsm : lo % 2 ≠ 1 := fun h1 => h (Nat.beq_eq.mpr h1)
    exact testOdd_sound ok (by omega) htm (by omega) (by omega)

theorem coprime_suffix {b d : ℕ} {xs : Coordinates} (fit : TailFits b xs) (lt : d < b) :
    (number xs).Coprime d.factorial := by
  induction xs generalizing b with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    obtain ⟨bt,_,tp,_,_,tl⟩ := fit
    have cp := tp.coprime_iff_not_dvd.mpr (fun dv : t ∣ d.factorial => (lt.trans_le bt).not_ge (tp.dvd_factorial.mp dv))
    rw [number_cons]
    exact (cp.pow_left _).mul_left (ih tl (by omega))

theorem walk_sound {z k minRem b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k minRem b m s = true) (hmin : minRem ≤ xs.length+1) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤11) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing minRem b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    cases xs with
    | nil =>
      have ep1 : e=1 := rep
      subst e
      simp only [divisorSum,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,pow_one,powerSum,zero_add] at eq lt
      have df : s<2*m := by
        by_contra! bad
        nlinarith only [eq,sz,Nat.mul_le_mul_right t bad]
      have prod : s-z = t*(2*m-s) := by
        have h := congrArg (fun x => t*x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s-z)/(2*m-s) = t := by rw [prod,Nat.mul_div_cancel _ (by omega : 0<2*m-s)]
      have rem : (s-z)%(2*m-s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod,mul_comm]⟩
      simp only [List.length_nil] at hmin
      by_cases hk : k = 0
      · subst hk
        simp only [walk, Nat.beq_refl, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
          Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
      · simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
        rw [div] at ok
        omega
    | cons x xs =>
      have hk : k ≠ 0 := by simp only [List.length_cons] at fuel; omega
      simp only [walk, beq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, step, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
      obtain ⟨p,j⟩ := x
      obtain ⟨df,low⟩ : s<2*m ∧ s/(2*m-s)+1≤t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r:=((p,j)::xs).length+1) rfl
      have many := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow len fuel us
      have ll : max b (s/(2*m-s)+1) ≤ t := max_le bt low
      have powlim : m*t^(xs.length+1+1)<10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have square : m * (max b (s/(2*m-s)+1) * max b (s/(2*m-s)+1)) < 10^21 := by
        rw [← sq]
        exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left ll 2).trans
          (Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)))).trans_lt powlim
      rcases many with (bad|inv)|ok
      · omega
      · obtain ⟨a,c,top,v,h,hv,he⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
        simp only [noSuffix,Bool.and_eq_true] at h
        have w := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
        simp only [Bool.or_eq_true, Nat.blt_eq, he] at w
        have low2 : (max b (s/(2*m-s)+1)) * (max b (s/(2*m-s)+1)) ≤ number ((t,e)::(p,j)::xs) := by
          rw [← sq]
          exact (Nat.pow_le_pow_left ll 2).trans ((Nat.pow_le_pow_right tp (by omega : 2≤xs.length+1+1)).trans minpow)
        exact hasSmallFactor_sound (w.resolve_left low2.not_gt) (coprime_suffix (b:=t) ⟨le_refl _,fit.2⟩ (by omega))
      have up := ceiling_bound len tp powlim us.1
      have next := range_sound ok fit.2.2.2.1 ll up
      simp only [Bool.or_eq_true,rough_sound fit.2.2.1 (by omega)] at next
      replace next := next.resolve_left (by decide)
      have limit : (10^21-1)/t+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) t;omega
      have lt' : m*t^e*number ((p,j)::xs)<10^21 := by simpa only [number_cons,mul_assoc] using lt
      have pt := tl.1
      have power : t ≤ number ((p,j)::xs) := (show t≤p by omega).trans
        ((Nat.le_self_pow (by omega : xs.length+1≠0) p).trans (power_min tl))
      have l : m*t^e<(10^21-1)/t+1 := by
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le tp).mpr
        have := (Nat.mul_le_mul_left (m*t^e) power).trans_lt lt'
        omega
      have child := powers_sound (by omega) ep mp limit l next
      exact ih child (by simp only [List.length_cons] at hmin ⊢; omega) (by omega) (Nat.mul_pos mp (pow_pos tp _))
        (sz.trans_le (Nat.le_mul_of_pos_right _ (sPos tp e))) tl rep (by omega) (by omega) lt'
        (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using eq)

/-- The prefix has exactly this divisor sum and contains only primes below b. -/
structure Prefix (b m s : ℕ) : Prop where
  eq : s = ∑ d ∈ m.divisors, d
  lt : ∀ t : ℕ, t.Prime → t ∣ m → t<b

theorem Prefix.extend {m s b p j : ℕ} (h : Prefix b m s) (bp : b≤p) (hp : p.Prime) :
    Prefix (p+2) (m*p^j) (s*powerSum p j) := by
  have cp : m.Coprime (p^j) := (hp.coprime_iff_not_dvd.mpr (fun d => (not_lt.mpr bp) (h.lt _ hp d))).symm.pow_right _
  constructor
  · rw [cp.sum_divisors_mul,h.eq, ← ArithmeticFunction.sigma_one_apply (p^j),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,powerSum_eq_sum]
  · intro t tp dv
    rcases tp.dvd_mul.mp dv with d|d
    · have := h.lt _ tp d; omega
    · have := (Nat.prime_dvd_prime_iff_eq tp hp).mp (tp.dvd_of_dvd_pow d);omega

theorem Prefix.small {m s b n : ℕ} (h : Prefix b m s)
    (prim : ∀ d∈n.properDivisors,d.Deficient) (dv : m ∣ n) (lt : m<n) : s<2*m := by
  have defic := prim m (Nat.mem_properDivisors.mpr ⟨dv,lt⟩)
  rw [h.eq,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at defic
  omega

theorem bootstrap_bound {b m s i : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) : 9009 ≤ m ∧ (s+1152≤2*m ∨ 24 * ceiling m (s/(2*m-s)+1+1) 11 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 11)
    (le : m*t^e<220000000000) : bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have ub : t≤220000000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 693*C.p

def Covers (C : Case) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ∉ C.gaps → ∃ T ⊆ A, ∑ x ∈ T, x = z

def Scaled (C : Case) (m : ℕ) := ∃ n : ℕ, m ≤ 4*n ∧ Covers C m.properDivisors n

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def grow (g m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+g ≤ n) && grow g m t (n+d) d L

private theorem enlarge {C : Case} {g : ℕ} (gb : ∀ z ∈ C.gaps, z ≤ g) {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers C S n) (h : grow g m t n last L = true) : Covers C m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (fun hz => by have := gb _ hz; omega)
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def bank (B : List ℕ) (p : ℕ) := B.filter (fun d => decide (¬p ∣ d))

private def bankOK (B : List ℕ) (m p : ℕ) :=
  (bank B p).Nodup ∧ (∀ d ∈ bank B p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ List.range p, ∃ j ∈ List.range 9, possible (bank B p) (r+j*p) = true

private instance (B : List ℕ) (m p : ℕ) : Decidable (bankOK B m p) := by
  unfold bankOK; infer_instance

structure Seeded (C : Case) : Prop where
  lower : 13 ≤ C.p
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 2*(C.p+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,C.p], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (13 ≤ C.p) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 2*(C.p+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 3, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,C.p], bankOK ((L++D).take 12) C.base p

private instance (C : Case) (g k n last : ℕ) (L D : List ℕ) :
    Decidable (seedCheck C g k n last L D) := by unfold seedCheck; infer_instance

private theorem start {C : Case} {g k n last : ℕ} {L D : List ℕ}
    (check : seedCheck C g k n last L D) : Seeded C := by
  obtain ⟨low,gg,gb,safe,tiny,sparse,nd,h,ok,cert,le,bank⟩ := check
  have init : Covers C L.toFinset k := by
    intro z hz s
    have a := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    exact possible_sound nd (a.resolve_left s)
  refine ⟨low,fun z hz => (gb z hz).trans gg,safe,tiny,sparse,⟨n,le,enlarge gb ?_ ?_ init cert⟩,⟨_,bank⟩⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

def Reserve (C : Case) (B p : ℕ) : Prop :=
  ∀ z : ℕ, B ≤ 4*z → ∃ v : ℕ, v ≤ z/p ∧ z/p-v ∉ C.gaps ∧
    ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬p ∣ d) ∧ ∑ d ∈ T, d = z%p+v*p

private theorem small_reserve {C : Case} {p : ℕ} (hm : Seeded C) (hp : p.Prime)
    (mem : p ∈ [7,11,C.p]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 9≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨B,bb⟩ := hm.bank
  obtain ⟨nd,facts,sh⟩ := bb p mem
  obtain ⟨v,hv,c⟩ := sh (z%p) (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  have := List.mem_range.mp hv
  refine ⟨v,by omega,?_,T,?_,?_,eT⟩
  · intro h
    have w := hm.safe _ h p mem
    have x : z/p-v+9 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    omega
  · intro d hd
    obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd dv => (facts d (List.mem_toFinset.mp (hT hd))).2.2 dv

private theorem reserve_at {C : Case} {p B a : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (size : 4*((a+3)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+3 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 3, z/p-(a+2)+i ∉ C.gaps := by
    by_cases h : z/p-(a+2) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+2-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+2-i≤a+2 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+3*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+2-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+2-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+2-i)=z/p-(a+2)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.p+2≤p) (size : 9009 ≤ B ∧ 24*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz; omega)

private theorem lift {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) : Scaled C (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v,vb,out,T,hT,rsv,eT⟩ := reserve z (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powers {C : Case} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : Scaled C A) (hp : p.Prime) (reserve : Reserve C B p) (e : ℕ) : Scaled C (A*p^e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ,←mul_assoc]
    exact lift (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

def case13 : Case := ⟨13,[2, 5, 6]⟩
def case17 : Case := ⟨17,[2, 5, 6]⟩
def case19 : Case := ⟨19,[2, 5, 6]⟩
def case23 : Case := ⟨23,[2, 5, 6]⟩
def case29 : Case := ⟨29,[2, 5, 6, 26]⟩
def case31 : Case := ⟨31,[2, 5, 6, 26]⟩
def case37 : Case := ⟨37,[2, 5, 6, 26]⟩
def case41 : Case := ⟨41,[2, 5, 6, 26]⟩
def case43 : Case := ⟨43,[2, 5, 6, 26]⟩
def case47 : Case := ⟨47,[2, 5, 6, 26]⟩
def case53 : Case := ⟨53,[2, 5, 6, 26, 59]⟩
def case59 : Case := ⟨59,[2, 5, 6, 26]⟩
def case61 : Case := ⟨61,[2, 5, 6, 26, 59]⟩
def case67 : Case := ⟨67,[2, 5, 6, 26, 59]⟩
def case71 : Case := ⟨71,[2, 5, 6, 26, 59]⟩
def case73 : Case := ⟨73,[2, 5, 6, 26, 59]⟩
def case79 : Case := ⟨79,[2, 5, 6, 26, 59]⟩
def case83 : Case := ⟨83,[2, 5, 6, 26, 59]⟩
def case89 : Case := ⟨89,[2, 5, 6, 26, 59]⟩
def casesList := [case37, case41, case43, case47, case53, case59, case61, case67, case71, case73, case79, case83, case89]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤11) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 9009 ≤ m ∧ 24*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 9009 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 24 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have hlen12 : xs.length + 1 ≤ 12 := by omega
    have h48 : m < 48 * t := by omega
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) hlen12]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 24 * t ≤ 24 * ceiling m (s/(2*m-s)+1+1) 11 := Nat.mul_le_mul_left 24 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.p+2≤b)
    (fit : TailFits b xs) (len : xs.length≤11)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower
    have tlow := ql.trans bt
    have powL : 9≤t^e := (show 9≤t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t,e)::xs) from (show 1<t^e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := width ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<220000000000 → bootstrap (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possibleP (a c : ℕ) := ∃ r ∈ List.range 12, 3 ≤ r ∧
    693*a*pMin c r < 10^21 ∧
    1080*((a-1)*pDen c r) < 1001*(a*pNum c r)

instance (a c : ℕ) : Decidable (possibleP a c) := by unfold possibleP; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p i : ℕ} {xs : Coordinates}
    (pp : p.Prime) (ip : 0 < i)
    (len : 3 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::xs))
    (cap : 693*number ((p,i)::xs) < 10^21)
    (hi : 1080*number ((p,i)::xs) < 1001*divisorSum ((p,i)::xs))
    {a c : ℕ} (ap : 1 < a) (ac : 1 < c)
    (pl : a ≤ p) (fit : TailFits c xs) : possibleP a c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 693*(p^i*number xs) < 10^21 at cap
    have h1 : a*pMin c xs.length ≤ p^i*number xs :=
      Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p)) (pMin_le fit)
    have h2 : 693*a*pMin c xs.length = 693*(a*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 693 h1).trans_lt cap
  let ys := (p,i)::xs
  have low : (1080:ℚ)/1001 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 1001]; exact hi : 1080*number ys < divisorSum ys*1001)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans (limitingIndex_antitone ap pl))
    (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (by omega : 0<a-1) (pDen_pos ac xs.length)
  have ub : (1080:ℚ)/1001 < (↑a*↑(pNum c xs.length))/(↑(a-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (1001:ℚ)] at ub
  exact_mod_cast ub

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def candidates_pl : PLift (∀ p ∈ List.range 97, 37 ≤ p → p.Prime →
    possibleP p (p+2) → ∃ C ∈ casesList, p = C.p) := ⟨by decide +kernel⟩

theorem candidates : ∀ p ∈ List.range 97, 37 ≤ p → p.Prime →
    possibleP p (p+2) → ∃ C ∈ casesList, p = C.p := candidates_pl.down

theorem chooseCase {p : ℕ} (hpl : 37 ≤ p) (pp : p.Prime)
    (poss : ∀ a c : ℕ, 1 < a → 1 < c → a ≤ p → c ≤ p + 2 → possibleP a c) :
    ∃ C ∈ casesList, p = C.p := by
  have pu : p < 97 := by
    by_contra! bad
    exact (by decide +kernel : ¬ possibleP 97 99) (poss 97 99 (by decide) (by decide) bad (by omega))
  exact candidates p (List.mem_range.mpr pu) hpl pp (poss p _ (by omega) (by omega) le_rfl le_rfl)

theorem powerSum_lt_lim (p a : ℕ) (hp : 1 < p) : (p - 1) * powerSum p a < p * p^a := by
  have h : (p - 1) * powerSum p a + 1 = p^(a + 1) := by
    induction a with
    | zero => simp [powerSum]; omega
    | succ a ih =>
      rw [powerSum_succ_mul, mul_add, mul_one, pow_succ]
      have : (p - 1) * (p * powerSum p a) = p * ((p - 1) * powerSum p a) := by ring
      rw [this]
      have : (p - 1) + 1 = p := by omega
      nlinarith
  rw [pow_succ'] at h
  omega

theorem cofactor_facts {b q : ℕ} (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (h7b : 7 ∣ b)
    (hn : b*q < 10^21) (ha : (b*q).Abundant) (hprim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    n = 9 * 7^a7 * 11^a11 * number xs ∧
    0 < number xs ∧ 693 * number xs < 10^21 ∧ 1080 * number xs < 1001 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 9 * 7^a7 * 11^a11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons] at h
    change 3^2 * (7^a7 * (11^a11 * number xs)) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 2 * (powerSum 7 a7 * (powerSum 11 a11 * divisorSum xs)) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 2 = 13 by decide] at h
    linarith
  have abundant : 2 * (9 * 7^a7 * 11^a11 * number xs) <
      13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have cap : 693 * number xs < 10^21 := by
    have hle : 693 ≤ 9 * 7^a7 * 11^a11 := by nlinarith
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 1080 * number xs < 1001 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) ≤ (7 * 7^a7) * (11 * 11^a11) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 60)
    have h1 : 60 * (13 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs) =
        13 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11)) * divisorSum xs := by ring
    have h2 : 13 * ((7 * 7^a7) * (11 * 11^a11)) * divisorSum xs =
        (7^a7 * 11^a11) * (1001 * divisorSum xs) := by ring
    have h3' : 60 * (2 * (9 * 7^a7 * 11^a11 * number xs)) =
        (7^a7 * 11^a11) * (1080 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 13 gprod)
    rw [h3', h1] at hmul
    have hlt := hmul.trans_le (hle.trans_eq h2)
    exact Nat.lt_of_mul_lt_mul_left hlt
  have half : 4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
    have bprop : b ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right b q,
      by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (by omega : 0 < b)⟩
    have bdef := hprim b bprop
    have bsig : ∑ d ∈ b.divisors, d < 2 * b := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at bdef
      omega
    have nsig : ∑ d ∈ n.divisors, d = (∑ d ∈ b.divisors, d) * (q + 1) := by
      dsimp only [n]
      rw [hcop.sum_divisors_mul, hq.divisors, Finset.sum_pair hq.ne_one.symm]
      ring
    have hq8 : 8 ≤ q := by
      have h7lt := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide, h7b, by omega⟩)
      omega
    have hdiff : (∑ d ∈ n.divisors, d) - 2 * n ≤ 2 * b := by
      rw [nsig]; dsimp only [n]; exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
    have h4 : 4 * (2 * b) ≤ b * q := by nlinarith
    exact (Nat.mul_le_mul_left 4 hdiff).trans h4
  exact ⟨nEq, mp, cap, low, sigmaEq, half⟩

theorem first_lift {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) :
    Scaled C (9*7^a7*11^a11*C.p^i) := by
  have bp : 0 < C.base := Nat.mul_pos (by decide) pp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    pp (small_reserve hm pp (by simp)) (i-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  rw [e7, e11, ep]
  unfold Case.base at sp
  convert sp using 1
  ring

theorem scan_extract {C : Case} {a7 a11 i : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (lt : 9*7^a7*11^a11*C.p^i*C.p^7 < 10^21) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    bootstrap 8 (C.p+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 7 (C.p+2) m s = true := by
  have pl := hm.lower
  have qpow : 0 < C.p^7 := by positivity
  have cap : (10^21-1)/C.p^7+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) (C.p^7); omega
  have small : 9*7^a7*11^a11*C.p^i < (10^21-1)/C.p^7+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have pp : 0 < C.p^i := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) b₀
  have b₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small b₁
  refine ⟨b₂, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 9) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos p11 pp)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pp).trans_lt small) g₀
  have x := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 i t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i)
    (fit : TailFits (C.p+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (9*7^a7*11^a11*C.p^i*number ((t,e)::xs))) :
    let m := 9*7^a7*11^a11*C.p^i
    let s := 13*powerSum 7 a7*powerSum 11 a11*powerSum C.p i
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  have pl := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.p+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h₃ := h.extend (j:=2) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have hp := h₁₁.extend (j:=i) (by omega : 11+2 ≤ C.p) pp
    simpa only [one_mul, show (3:ℕ)^2 = 9 by decide, show powerSum 3 2 = 13 by decide] using hp
  have cap : m*C.p^7 < 10^21 := by
    have lb := fit.1
    have pc : C.p^7 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.p ≤ t) 7).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 7 ≤ xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 ip cap
  have init := first_lift hm pp h7 h11 ip
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have vp : 13 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have h : 9009 ≤ m := by
      dsimp only [m]
      calc 9009 = 9 * 7 * 11 * 13 := by decide
        _ ≤ 9 * 7^a7 * 11^a11 * C.p^i := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 13*7 ≤ 13*powerSum 7 a7 := Nat.mul_le_mul_left 13 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 13*7*11 ≤ 13*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (13*powerSum 7 a7*powerSum 11 a11) (sPos pp.pos i)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [← mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v, hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u, hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p t i e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 2) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(p,i)::(t,e)::xs)
    (fit : TailFits 13 ((p,i)::(t,e)::xs)) (hpl : 37 ≤ p) (rep : LastSingle ((t,e)::xs))
    (ll : 7 ≤ xs.length+1) (lu : xs.length+1 ≤ 11) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 coords
  obtain ⟨pl, _, pp, _, ip, tl⟩ := fit
  have poss : ∀ a c : ℕ, 1 < a → 1 < c → a ≤ p → c ≤ p + 2 → possibleP a c := fun a c ha' hc' ap cp =>
    window (xs := (t,e)::xs) pp ip (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) positive cap high ha' hc' ap ⟨cp.trans tl.1, tl.2⟩
  obtain ⟨C, mem, rfl⟩ := chooseCase hpl pp poss
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 9*7^(n.factorization 7)*11^(n.factorization 11)*C.p^i*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp h7 h11 ip tl rep ll lu zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3eq : b.factorization 3 = 2) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (hnd13 : ¬ 13 ∣ b) (hnd17 : ¬ 17 ∣ b) (hnd19 : ¬ 19 ∣ b) (hnd23 : ¬ 23 ∣ b) (hnd29 : ¬ 29 ∣ b) (hnd31 : ¬ 31 ∣ b)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (hcard_lb : 11 ≤ (b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩
  have hq11 : 11 < q := largest 11 h11mem
  have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have h3n : 3 ∣ n := dvd_mul_of_dvd_left h3b _
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; omega
  obtain ⟨xs, coords, h13⟩ := primeCoordinates_693 odd h3n h5n h7n h11n
  have h3eq' : n.factorization 3 = 2 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq
  have h7pos : 0 < n.factorization 7 := ((show Nat.Prime 7 by decide).dvd_iff_one_le_factorization np.ne').mp h7n
  have h11pos : 0 < n.factorization 11 := ((show Nat.Prime 11 by decide).dvd_iff_one_le_factorization np.ne').mp h11n
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q ∣ b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no, hq.factorization]
    simp
  have qmem : (q, n.factorization q) ∈ xs := by
    have h : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega), np.ne'⟩, rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h | h
    · have := congrArg Prod.fst h; change q = 3 at this; omega
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change q = 7 at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change q = 11 at this; omega
        · exact h
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2).2
  have single := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 13 xs := tailFits_of_sorted (by decide) h13 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons, List.length_cons, List.length_cons] at h
    dsimp only [n] at h
    omega
  obtain _ | ⟨⟨p, i⟩, xs⟩ := xs
  · simp at len
  obtain _ | ⟨⟨t, e⟩, ys⟩ := xs
  · simp at len
  have hlen_lo : 7 ≤ ys.length + 1 := by
    have h := primeCoordinates_length n
    rw [coords] at h; simp only [List.length_cons] at h; dsimp only [n] at h; omega
  have hlen_hi : ys.length + 1 ≤ 11 := by
    by_contra! bad
    obtain ⟨_, _, cap, _, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos coords
    have ub := pMin_le tail
    have ld : 13 ≤ ((p,i)::(t,e)::ys).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 13) ld).trans ub
    have h693 := Nat.mul_le_mul_left 693 h
    have hbig : 10^21 ≤ 693 * pMin 13 13 := by decide +kernel
    omega
  have hp_eq : 37 ≤ p := by
    have hge : 13 ≤ p := tail.1
    have hpm : (p, i) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hppr : Nat.Prime p := (primeCoordinates_prime_pos hpm).1
    have hpdvd : p ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hpm).1
    have hpt : p < t := (List.pairwise_cons.mp sorted).1 (t, e) List.mem_cons_self
    have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpb : p ∣ b := by
      rcases hppr.dvd_mul.mp hpdvd with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq hppr hq).mp h; linarith
    have hpne13 : p ≠ 13 := fun h => hnd13 (h ▸ hpb)
    have hpne17 : p ≠ 17 := fun h => hnd17 (h ▸ hpb)
    have hpne19 : p ≠ 19 := fun h => hnd19 (h ▸ hpb)
    have hpne23 : p ≠ 23 := fun h => hnd23 (h ▸ hpb)
    have hpne29 : p ≠ 29 := fun h => hnd29 (h ▸ hpb)
    have hpne31 : p ≠ 31 := fun h => hnd31 (h ▸ hpb)
    have hpne15 : p ≠ 15 := fun h => by subst h; exact absurd hppr (by decide)
    have hpne21 : p ≠ 21 := fun h => by subst h; exact absurd hppr (by decide)
    have hpne25 : p ≠ 25 := fun h => by subst h; exact absurd hppr (by decide)
    have hpne27 : p ≠ 27 := fun h => by subst h; exact absurd hppr (by decide)
    have hpne33 : p ≠ 33 := fun h => by subst h; exact absurd hppr (by decide)
    have hpne35 : p ≠ 35 := fun h => by subst h; exact absurd hppr (by decide)
    obtain ⟨k, hk⟩ := primeCoordinates_odd odd hpm
    clear h7b h11b; omega
  exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos bound odd abundant primitive coords tail hp_eq single hlen_lo hlen_hi

set_option maxHeartbeats 40000000 in
private def seed37_pl : PLift (Seeded case37) := ⟨
  start (g:=26) (k:=95) (n:=6697) (last:=37)
    (L:=[1, 3, 7, 9, 11, 21, 33, 37]) (D:=[63, 77, 99, 111, 231, 259, 333, 407, 693, 777, 1221, 2331]) (by decide +kernel)⟩
theorem seed37 : Seeded case37 := seed37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot37_BL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case37.p^7)+1) 693 || (bootP case37) 693 1248) = true) := ⟨by decide +kernel⟩
theorem boot37_BL1h1_4 : (Nat.ble ((10^21-1)/(case37.p^7)+1) 693 || (bootP case37) 693 1248) = true := boot37_BL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot37_BL1h2_5_pl : PLift (powLoop 11 ((10^21-1)/(case37.p^7)+1) (bootP case37) 29 693 1248 104 = true) := ⟨by decide +kernel⟩
theorem boot37_BL1h2_5 : powLoop 11 ((10^21-1)/(case37.p^7)+1) (bootP case37) 29 693 1248 104 = true := boot37_BL1h2_5_pl.down

theorem boot37_BL1_3 : powLoop 11 ((10^21-1)/(case37.p^7)+1) (bootP case37) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot37_BL1h1_4 boot37_BL1h2_5

theorem boot37_BL0h1_2 : (Nat.ble ((10^21-1)/(case37.p^7)+1) 63 || (boot11 case37) 63 104) = true :=
  or_right_true boot37_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot37_bodd_13_pl : PLift (testOdd (bootStepPred 7 179487 337896) 11 39 = true) := ⟨by decide +kernel⟩
theorem boot37_bodd_13 : testOdd (bootStepPred 7 179487 337896) 11 39 = true := boot37_bodd_13_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot37_bodd_14_pl : PLift (testOdd (bootStepPred 7 179487 337896) 33 61 = true) := ⟨by decide +kernel⟩
theorem boot37_bodd_14 : testOdd (bootStepPred 7 179487 337896) 33 61 = true := boot37_bodd_14_pl.down

theorem boot37_bcomb_15 : testOdd (bootStepPred 7 179487 337896) 44 39 = true :=
  testOdd_split_eq (by decide) (by decide) boot37_bodd_13 boot37_bodd_14

theorem boot37_b8_12 : bootstrap 8 (case37.p+2) 179487 337896 = true :=
  boot_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) boot37_bcomb_15

theorem boot37_BL2h1_11 : (Nat.ble ((10^21-1)/(case37.p^7)+1) 179487 || (bootBody case37) 179487 337896) = true :=
  or_right_true boot37_b8_12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot37_BL2h2_16_pl : PLift (powLoop case37.p ((10^21-1)/(case37.p^7)+1) (bootBody case37) 29 179487 337896 8892 = true) := ⟨by decide +kernel⟩
theorem boot37_BL2h2_16 : powLoop case37.p ((10^21-1)/(case37.p^7)+1) (bootBody case37) 29 179487 337896 8892 = true := boot37_BL2h2_16_pl.down

theorem boot37_BL2_10 : powLoop case37.p ((10^21-1)/(case37.p^7)+1) (bootBody case37) 30 4851 8892 8892 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot37_BL2h1_11 boot37_BL2h2_16

theorem boot37_BL1h1_9 : (Nat.ble ((10^21-1)/(case37.p^7)+1) 4851 || (bootP case37) 4851 8892) = true :=
  or_right_true boot37_BL2_10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot37_BL1h2_17_pl : PLift (powLoop 11 ((10^21-1)/(case37.p^7)+1) (bootP case37) 29 4851 8892 741 = true) := ⟨by decide +kernel⟩
theorem boot37_BL1h2_17 : powLoop 11 ((10^21-1)/(case37.p^7)+1) (bootP case37) 29 4851 8892 741 = true := boot37_BL1h2_17_pl.down

theorem boot37_BL1_8 : powLoop 11 ((10^21-1)/(case37.p^7)+1) (bootP case37) 30 441 741 741 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot37_BL1h1_9 boot37_BL1h2_17

theorem boot37_BL0h1_7 : (Nat.ble ((10^21-1)/(case37.p^7)+1) 441 || (boot11 case37) 441 741) = true :=
  or_right_true boot37_BL1_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot37_BL0h2_18_pl : PLift (powLoop 7 ((10^21-1)/(case37.p^7)+1) (boot11 case37) 28 441 741 13 = true) := ⟨by decide +kernel⟩
theorem boot37_BL0h2_18 : powLoop 7 ((10^21-1)/(case37.p^7)+1) (boot11 case37) 28 441 741 13 = true := boot37_BL0h2_18_pl.down

theorem boot37_BL0h2_6 : powLoop 7 ((10^21-1)/(case37.p^7)+1) (boot11 case37) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot37_BL0h1_7 boot37_BL0h2_18

theorem boot37_btop_1 : powLoop 7 ((10^21-1)/(case37.p^7)+1) (boot11 case37) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot37_BL0h1_2 boot37_BL0h2_6

theorem boot37 : scanBoot case37 = true := boot37_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_2_1_pl : PLift (scanGap1 case37 2 = true) := ⟨by decide +kernel⟩
theorem gap37_2_1 : scanGap1 case37 2 = true := gap37_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_2_2_pl : PLift (scanGap2 case37 2 = true) := ⟨by decide +kernel⟩
theorem gap37_2_2 : scanGap2 case37 2 = true := gap37_2_2_pl.down

theorem gap37_2 : scanGap case37 2 = true := powers_split gap37_2_1 gap37_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_5_1_pl : PLift (scanGap1 case37 5 = true) := ⟨by decide +kernel⟩
theorem gap37_5_1 : scanGap1 case37 5 = true := gap37_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_5_2_pl : PLift (scanGap2 case37 5 = true) := ⟨by decide +kernel⟩
theorem gap37_5_2 : scanGap2 case37 5 = true := gap37_5_2_pl.down

theorem gap37_5 : scanGap case37 5 = true := powers_split gap37_5_1 gap37_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_6_GL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/(case37.p^7)+1) 63 || (gap11 case37 6) 63 104) = true) := ⟨by decide +kernel⟩
theorem gap37_6_GL0h1_2 : (Nat.ble ((10^21-1)/(case37.p^7)+1) 63 || (gap11 case37 6) 63 104) = true := gap37_6_GL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_6_GL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case37.p^7)+1) 441 || (gap11 case37 6) 441 741) = true) := ⟨by decide +kernel⟩
theorem gap37_6_GL0h1_4 : (Nat.ble ((10^21-1)/(case37.p^7)+1) 441 || (gap11 case37 6) 441 741) = true := gap37_6_GL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_6_GL0h2_5_pl : PLift (powLoop 7 ((10^21-1)/(case37.p^7)+1) (gap11 case37 6) 28 441 741 13 = true) := ⟨by decide +kernel⟩
theorem gap37_6_GL0h2_5 : powLoop 7 ((10^21-1)/(case37.p^7)+1) (gap11 case37 6) 28 441 741 13 = true := gap37_6_GL0h2_5_pl.down

theorem gap37_6_GL0h2_3 : powLoop 7 ((10^21-1)/(case37.p^7)+1) (gap11 case37 6) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap37_6_GL0h1_4 gap37_6_GL0h2_5

theorem gap37_6_gtop_1 : powLoop 7 ((10^21-1)/(case37.p^7)+1) (gap11 case37 6) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap37_6_GL0h1_2 gap37_6_GL0h2_3

theorem gap37_6 : scanGap case37 6 = true := gap37_6_gtop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_26_1_pl : PLift (scanGap1 case37 26 = true) := ⟨by decide +kernel⟩
theorem gap37_26_1 : scanGap1 case37 26 = true := gap37_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap37_26_2_pl : PLift (scanGap2 case37 26 = true) := ⟨by decide +kernel⟩
theorem gap37_26_2 : scanGap2 case37 26 = true := gap37_26_2_pl.down

theorem gap37_26 : scanGap case37 26 = true := powers_split gap37_26_1 gap37_26_2

theorem scan37 : ScanOK case37 := ⟨boot37, fun z hz => by
  simp only [case37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap37_2
  · exact gap37_5
  · exact gap37_6
  · exact gap37_26
⟩

set_option maxHeartbeats 40000000 in
private def seed41_pl : PLift (Seeded case41) := ⟨
  start (g:=26) (k:=99) (n:=7289) (last:=41)
    (L:=[1, 3, 7, 9, 11, 21, 33, 41]) (D:=[63, 77, 99, 123, 231, 287, 369, 451, 693, 861, 1353, 2583]) (by decide +kernel)⟩
theorem seed41 : Seeded case41 := seed41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot41_BL1h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case41.p^7)+1) 693 || (bootP case41) 693 1248) = true) := ⟨by decide +kernel⟩
theorem boot41_BL1h1_4 : (Nat.ble ((10^21-1)/(case41.p^7)+1) 693 || (bootP case41) 693 1248) = true := boot41_BL1h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot41_BL1h2_5_pl : PLift (powLoop 11 ((10^21-1)/(case41.p^7)+1) (bootP case41) 29 693 1248 104 = true) := ⟨by decide +kernel⟩
theorem boot41_BL1h2_5 : powLoop 11 ((10^21-1)/(case41.p^7)+1) (bootP case41) 29 693 1248 104 = true := boot41_BL1h2_5_pl.down

theorem boot41_BL1_3 : powLoop 11 ((10^21-1)/(case41.p^7)+1) (bootP case41) 30 63 104 104 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot41_BL1h1_4 boot41_BL1h2_5

theorem boot41_BL0h1_2 : (Nat.ble ((10^21-1)/(case41.p^7)+1) 63 || (boot11 case41) 63 104) = true :=
  or_right_true boot41_BL1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot41_BL1h1_9_pl : PLift ((Nat.ble ((10^21-1)/(case41.p^7)+1) 4851 || (bootP case41) 4851 8892) = true) := ⟨by decide +kernel⟩
theorem boot41_BL1h1_9 : (Nat.ble ((10^21-1)/(case41.p^7)+1) 4851 || (bootP case41) 4851 8892) = true := boot41_BL1h1_9_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot41_BL1h2_10_pl : PLift (powLoop 11 ((10^21-1)/(case41.p^7)+1) (bootP case41) 29 4851 8892 741 = true) := ⟨by decide +kernel⟩
theorem boot41_BL1h2_10 : powLoop 11 ((10^21-1)/(case41.p^7)+1) (bootP case41) 29 4851 8892 741 = true := boot41_BL1h2_10_pl.down

theorem boot41_BL1_8 : powLoop 11 ((10^21-1)/(case41.p^7)+1) (bootP case41) 30 441 741 741 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot41_BL1h1_9 boot41_BL1h2_10

theorem boot41_BL0h1_7 : (Nat.ble ((10^21-1)/(case41.p^7)+1) 441 || (boot11 case41) 441 741) = true :=
  or_right_true boot41_BL1_8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot41_BL0h2_11_pl : PLift (powLoop 7 ((10^21-1)/(case41.p^7)+1) (boot11 case41) 28 441 741 13 = true) := ⟨by decide +kernel⟩
theorem boot41_BL0h2_11 : powLoop 7 ((10^21-1)/(case41.p^7)+1) (boot11 case41) 28 441 741 13 = true := boot41_BL0h2_11_pl.down

theorem boot41_BL0h2_6 : powLoop 7 ((10^21-1)/(case41.p^7)+1) (boot11 case41) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot41_BL0h1_7 boot41_BL0h2_11

theorem boot41_btop_1 : powLoop 7 ((10^21-1)/(case41.p^7)+1) (boot11 case41) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot41_BL0h1_2 boot41_BL0h2_6

theorem boot41 : scanBoot case41 = true := boot41_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap41_2_1_pl : PLift (scanGap1 case41 2 = true) := ⟨by decide +kernel⟩
theorem gap41_2_1 : scanGap1 case41 2 = true := gap41_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap41_2_2_pl : PLift (scanGap2 case41 2 = true) := ⟨by decide +kernel⟩
theorem gap41_2_2 : scanGap2 case41 2 = true := gap41_2_2_pl.down

theorem gap41_2 : scanGap case41 2 = true := powers_split gap41_2_1 gap41_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap41_5_1_pl : PLift (scanGap1 case41 5 = true) := ⟨by decide +kernel⟩
theorem gap41_5_1 : scanGap1 case41 5 = true := gap41_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap41_5_2_pl : PLift (scanGap2 case41 5 = true) := ⟨by decide +kernel⟩
theorem gap41_5_2 : scanGap2 case41 5 = true := gap41_5_2_pl.down

theorem gap41_5 : scanGap case41 5 = true := powers_split gap41_5_1 gap41_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap41_6_1_pl : PLift (scanGap1 case41 6 = true) := ⟨by decide +kernel⟩
theorem gap41_6_1 : scanGap1 case41 6 = true := gap41_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap41_6_2_pl : PLift (scanGap2 case41 6 = true) := ⟨by decide +kernel⟩
theorem gap41_6_2 : scanGap2 case41 6 = true := gap41_6_2_pl.down

theorem gap41_6 : scanGap case41 6 = true := powers_split gap41_6_1 gap41_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap41_26_1_pl : PLift (scanGap1 case41 26 = true) := ⟨by decide +kernel⟩
theorem gap41_26_1 : scanGap1 case41 26 = true := gap41_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap41_26_2_pl : PLift (scanGap2 case41 26 = true) := ⟨by decide +kernel⟩
theorem gap41_26_2 : scanGap2 case41 26 = true := gap41_26_2_pl.down

theorem gap41_26 : scanGap case41 26 = true := powers_split gap41_26_1 gap41_26_2

theorem scan41 : ScanOK case41 := ⟨boot41, fun z hz => by
  simp only [case41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap41_2
  · exact gap41_5
  · exact gap41_6
  · exact gap41_26
⟩

set_option maxHeartbeats 40000000 in
private def seed43_pl : PLift (Seeded case43) := ⟨
  start (g:=26) (k:=101) (n:=7585) (last:=43)
    (L:=[1, 3, 7, 9, 11, 21, 33, 43]) (D:=[63, 77, 99, 129, 231, 301, 387, 473, 693, 903, 1419, 2709]) (by decide +kernel)⟩
theorem seed43 : Seeded case43 := seed43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot43_BL0h1_2_pl : PLift ((Nat.ble ((10^21-1)/(case43.p^7)+1) 63 || (boot11 case43) 63 104) = true) := ⟨by decide +kernel⟩
theorem boot43_BL0h1_2 : (Nat.ble ((10^21-1)/(case43.p^7)+1) 63 || (boot11 case43) 63 104) = true := boot43_BL0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot43_BL0h1_4_pl : PLift ((Nat.ble ((10^21-1)/(case43.p^7)+1) 441 || (boot11 case43) 441 741) = true) := ⟨by decide +kernel⟩
theorem boot43_BL0h1_4 : (Nat.ble ((10^21-1)/(case43.p^7)+1) 441 || (boot11 case43) 441 741) = true := boot43_BL0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot43_BL0h2_5_pl : PLift (powLoop 7 ((10^21-1)/(case43.p^7)+1) (boot11 case43) 28 441 741 13 = true) := ⟨by decide +kernel⟩
theorem boot43_BL0h2_5 : powLoop 7 ((10^21-1)/(case43.p^7)+1) (boot11 case43) 28 441 741 13 = true := boot43_BL0h2_5_pl.down

theorem boot43_BL0h2_3 : powLoop 7 ((10^21-1)/(case43.p^7)+1) (boot11 case43) 29 63 104 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot43_BL0h1_4 boot43_BL0h2_5

theorem boot43_btop_1 : powLoop 7 ((10^21-1)/(case43.p^7)+1) (boot11 case43) 30 9 13 13 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) boot43_BL0h1_2 boot43_BL0h2_3

theorem boot43 : scanBoot case43 = true := boot43_btop_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap43_2_1_pl : PLift (scanGap1 case43 2 = true) := ⟨by decide +kernel⟩
theorem gap43_2_1 : scanGap1 case43 2 = true := gap43_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap43_2_2_pl : PLift (scanGap2 case43 2 = true) := ⟨by decide +kernel⟩
theorem gap43_2_2 : scanGap2 case43 2 = true := gap43_2_2_pl.down

theorem gap43_2 : scanGap case43 2 = true := powers_split gap43_2_1 gap43_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap43_5_1_pl : PLift (scanGap1 case43 5 = true) := ⟨by decide +kernel⟩
theorem gap43_5_1 : scanGap1 case43 5 = true := gap43_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap43_5_2_pl : PLift (scanGap2 case43 5 = true) := ⟨by decide +kernel⟩
theorem gap43_5_2 : scanGap2 case43 5 = true := gap43_5_2_pl.down

theorem gap43_5 : scanGap case43 5 = true := powers_split gap43_5_1 gap43_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap43_6_1_pl : PLift (scanGap1 case43 6 = true) := ⟨by decide +kernel⟩
theorem gap43_6_1 : scanGap1 case43 6 = true := gap43_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap43_6_2_pl : PLift (scanGap2 case43 6 = true) := ⟨by decide +kernel⟩
theorem gap43_6_2 : scanGap2 case43 6 = true := gap43_6_2_pl.down

theorem gap43_6 : scanGap case43 6 = true := powers_split gap43_6_1 gap43_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap43_26_1_pl : PLift (scanGap1 case43 26 = true) := ⟨by decide +kernel⟩
theorem gap43_26_1 : scanGap1 case43 26 = true := gap43_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap43_26_2_pl : PLift (scanGap2 case43 26 = true) := ⟨by decide +kernel⟩
theorem gap43_26_2 : scanGap2 case43 26 = true := gap43_26_2_pl.down

theorem gap43_26 : scanGap case43 26 = true := powers_split gap43_26_1 gap43_26_2

theorem scan43 : ScanOK case43 := ⟨boot43, fun z hz => by
  simp only [case43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap43_2
  · exact gap43_5
  · exact gap43_6
  · exact gap43_26
⟩

set_option maxHeartbeats 40000000 in
private def seed47_pl : PLift (Seeded case47) := ⟨
  start (g:=26) (k:=105) (n:=8177) (last:=47)
    (L:=[1, 3, 7, 9, 11, 21, 33, 47]) (D:=[63, 77, 99, 141, 231, 329, 423, 517, 693, 987, 1551, 2961]) (by decide +kernel)⟩
theorem seed47 : Seeded case47 := seed47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot47_1_pl : PLift (scanBoot1 case47 = true) := ⟨by decide +kernel⟩
theorem boot47_1 : scanBoot1 case47 = true := boot47_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot47_2_pl : PLift (scanBoot2 case47 = true) := ⟨by decide +kernel⟩
theorem boot47_2 : scanBoot2 case47 = true := boot47_2_pl.down

theorem boot47 : scanBoot case47 = true := powers_split boot47_1 boot47_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap47_2_1_pl : PLift (scanGap1 case47 2 = true) := ⟨by decide +kernel⟩
theorem gap47_2_1 : scanGap1 case47 2 = true := gap47_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap47_2_2_pl : PLift (scanGap2 case47 2 = true) := ⟨by decide +kernel⟩
theorem gap47_2_2 : scanGap2 case47 2 = true := gap47_2_2_pl.down

theorem gap47_2 : scanGap case47 2 = true := powers_split gap47_2_1 gap47_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap47_5_1_pl : PLift (scanGap1 case47 5 = true) := ⟨by decide +kernel⟩
theorem gap47_5_1 : scanGap1 case47 5 = true := gap47_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap47_5_2_pl : PLift (scanGap2 case47 5 = true) := ⟨by decide +kernel⟩
theorem gap47_5_2 : scanGap2 case47 5 = true := gap47_5_2_pl.down

theorem gap47_5 : scanGap case47 5 = true := powers_split gap47_5_1 gap47_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap47_6_1_pl : PLift (scanGap1 case47 6 = true) := ⟨by decide +kernel⟩
theorem gap47_6_1 : scanGap1 case47 6 = true := gap47_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap47_6_2_pl : PLift (scanGap2 case47 6 = true) := ⟨by decide +kernel⟩
theorem gap47_6_2 : scanGap2 case47 6 = true := gap47_6_2_pl.down

theorem gap47_6 : scanGap case47 6 = true := powers_split gap47_6_1 gap47_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap47_26_1_pl : PLift (scanGap1 case47 26 = true) := ⟨by decide +kernel⟩
theorem gap47_26_1 : scanGap1 case47 26 = true := gap47_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap47_26_2_pl : PLift (scanGap2 case47 26 = true) := ⟨by decide +kernel⟩
theorem gap47_26_2 : scanGap2 case47 26 = true := gap47_26_2_pl.down

theorem gap47_26 : scanGap case47 26 = true := powers_split gap47_26_1 gap47_26_2

theorem scan47 : ScanOK case47 := ⟨boot47, fun z hz => by
  simp only [case47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap47_2
  · exact gap47_5
  · exact gap47_6
  · exact gap47_26
⟩

set_option maxHeartbeats 40000000 in
private def seed53_pl : PLift (Seeded case53) := ⟨
  start (g:=59) (k:=141) (n:=13113) (last:=63)
    (L:=[1, 3, 7, 9, 11, 21, 33, 53, 63]) (D:=[77, 99, 159, 231, 371, 477, 583, 693, 1113, 1749, 3339, 4081]) (by decide +kernel)⟩
theorem seed53 : Seeded case53 := seed53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot53_1_pl : PLift (scanBoot1 case53 = true) := ⟨by decide +kernel⟩
theorem boot53_1 : scanBoot1 case53 = true := boot53_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot53_2_pl : PLift (scanBoot2 case53 = true) := ⟨by decide +kernel⟩
theorem boot53_2 : scanBoot2 case53 = true := boot53_2_pl.down

theorem boot53 : scanBoot case53 = true := powers_split boot53_1 boot53_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_2_1_pl : PLift (scanGap1 case53 2 = true) := ⟨by decide +kernel⟩
theorem gap53_2_1 : scanGap1 case53 2 = true := gap53_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_2_2_pl : PLift (scanGap2 case53 2 = true) := ⟨by decide +kernel⟩
theorem gap53_2_2 : scanGap2 case53 2 = true := gap53_2_2_pl.down

theorem gap53_2 : scanGap case53 2 = true := powers_split gap53_2_1 gap53_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_5_1_pl : PLift (scanGap1 case53 5 = true) := ⟨by decide +kernel⟩
theorem gap53_5_1 : scanGap1 case53 5 = true := gap53_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_5_2_pl : PLift (scanGap2 case53 5 = true) := ⟨by decide +kernel⟩
theorem gap53_5_2 : scanGap2 case53 5 = true := gap53_5_2_pl.down

theorem gap53_5 : scanGap case53 5 = true := powers_split gap53_5_1 gap53_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_6_1_pl : PLift (scanGap1 case53 6 = true) := ⟨by decide +kernel⟩
theorem gap53_6_1 : scanGap1 case53 6 = true := gap53_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_6_2_pl : PLift (scanGap2 case53 6 = true) := ⟨by decide +kernel⟩
theorem gap53_6_2 : scanGap2 case53 6 = true := gap53_6_2_pl.down

theorem gap53_6 : scanGap case53 6 = true := powers_split gap53_6_1 gap53_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_26_1_pl : PLift (scanGap1 case53 26 = true) := ⟨by decide +kernel⟩
theorem gap53_26_1 : scanGap1 case53 26 = true := gap53_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_26_2_pl : PLift (scanGap2 case53 26 = true) := ⟨by decide +kernel⟩
theorem gap53_26_2 : scanGap2 case53 26 = true := gap53_26_2_pl.down

theorem gap53_26 : scanGap case53 26 = true := powers_split gap53_26_1 gap53_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_59_1_pl : PLift (scanGap1 case53 59 = true) := ⟨by decide +kernel⟩
theorem gap53_59_1 : scanGap1 case53 59 = true := gap53_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap53_59_2_pl : PLift (scanGap2 case53 59 = true) := ⟨by decide +kernel⟩
theorem gap53_59_2 : scanGap2 case53 59 = true := gap53_59_2_pl.down

theorem gap53_59 : scanGap case53 59 = true := powers_split gap53_59_1 gap53_59_2

theorem scan53 : ScanOK case53 := ⟨boot53, fun z hz => by
  simp only [case53, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap53_2
  · exact gap53_5
  · exact gap53_6
  · exact gap53_26
  · exact gap53_59
⟩

set_option maxHeartbeats 40000000 in
private def seed59_pl : PLift (Seeded case59) := ⟨
  start (g:=26) (k:=117) (n:=14496) (last:=59)
    (L:=[1, 3, 7, 9, 11, 21, 33, 59]) (D:=[63, 77, 99, 177, 231, 413, 531, 649, 693, 1239, 1947, 3717, 4543]) (by decide +kernel)⟩
theorem seed59 : Seeded case59 := seed59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot59_1_pl : PLift (scanBoot1 case59 = true) := ⟨by decide +kernel⟩
theorem boot59_1 : scanBoot1 case59 = true := boot59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot59_2_pl : PLift (scanBoot2 case59 = true) := ⟨by decide +kernel⟩
theorem boot59_2 : scanBoot2 case59 = true := boot59_2_pl.down

theorem boot59 : scanBoot case59 = true := powers_split boot59_1 boot59_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap59_2_1_pl : PLift (scanGap1 case59 2 = true) := ⟨by decide +kernel⟩
theorem gap59_2_1 : scanGap1 case59 2 = true := gap59_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap59_2_2_pl : PLift (scanGap2 case59 2 = true) := ⟨by decide +kernel⟩
theorem gap59_2_2 : scanGap2 case59 2 = true := gap59_2_2_pl.down

theorem gap59_2 : scanGap case59 2 = true := powers_split gap59_2_1 gap59_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap59_5_1_pl : PLift (scanGap1 case59 5 = true) := ⟨by decide +kernel⟩
theorem gap59_5_1 : scanGap1 case59 5 = true := gap59_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap59_5_2_pl : PLift (scanGap2 case59 5 = true) := ⟨by decide +kernel⟩
theorem gap59_5_2 : scanGap2 case59 5 = true := gap59_5_2_pl.down

theorem gap59_5 : scanGap case59 5 = true := powers_split gap59_5_1 gap59_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap59_6_1_pl : PLift (scanGap1 case59 6 = true) := ⟨by decide +kernel⟩
theorem gap59_6_1 : scanGap1 case59 6 = true := gap59_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap59_6_2_pl : PLift (scanGap2 case59 6 = true) := ⟨by decide +kernel⟩
theorem gap59_6_2 : scanGap2 case59 6 = true := gap59_6_2_pl.down

theorem gap59_6 : scanGap case59 6 = true := powers_split gap59_6_1 gap59_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap59_26_1_pl : PLift (scanGap1 case59 26 = true) := ⟨by decide +kernel⟩
theorem gap59_26_1 : scanGap1 case59 26 = true := gap59_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap59_26_2_pl : PLift (scanGap2 case59 26 = true) := ⟨by decide +kernel⟩
theorem gap59_26_2 : scanGap2 case59 26 = true := gap59_26_2_pl.down

theorem gap59_26 : scanGap case59 26 = true := powers_split gap59_26_1 gap59_26_2

theorem scan59 : ScanOK case59 := ⟨boot59, fun z hz => by
  simp only [case59, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap59_2
  · exact gap59_5
  · exact gap59_6
  · exact gap59_26
⟩

set_option maxHeartbeats 40000000 in
private def seed61_pl : PLift (Seeded case61) := ⟨
  start (g:=59) (k:=149) (n:=14913) (last:=63)
    (L:=[1, 3, 7, 9, 11, 21, 33, 61, 63]) (D:=[77, 99, 183, 231, 427, 549, 671, 693, 1281, 2013, 3843, 4697]) (by decide +kernel)⟩
theorem seed61 : Seeded case61 := seed61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot61_1_pl : PLift (scanBoot1 case61 = true) := ⟨by decide +kernel⟩
theorem boot61_1 : scanBoot1 case61 = true := boot61_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot61_2_pl : PLift (scanBoot2 case61 = true) := ⟨by decide +kernel⟩
theorem boot61_2 : scanBoot2 case61 = true := boot61_2_pl.down

theorem boot61 : scanBoot case61 = true := powers_split boot61_1 boot61_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_2_1_pl : PLift (scanGap1 case61 2 = true) := ⟨by decide +kernel⟩
theorem gap61_2_1 : scanGap1 case61 2 = true := gap61_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_2_2_pl : PLift (scanGap2 case61 2 = true) := ⟨by decide +kernel⟩
theorem gap61_2_2 : scanGap2 case61 2 = true := gap61_2_2_pl.down

theorem gap61_2 : scanGap case61 2 = true := powers_split gap61_2_1 gap61_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_5_1_pl : PLift (scanGap1 case61 5 = true) := ⟨by decide +kernel⟩
theorem gap61_5_1 : scanGap1 case61 5 = true := gap61_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_5_2_pl : PLift (scanGap2 case61 5 = true) := ⟨by decide +kernel⟩
theorem gap61_5_2 : scanGap2 case61 5 = true := gap61_5_2_pl.down

theorem gap61_5 : scanGap case61 5 = true := powers_split gap61_5_1 gap61_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_6_1_pl : PLift (scanGap1 case61 6 = true) := ⟨by decide +kernel⟩
theorem gap61_6_1 : scanGap1 case61 6 = true := gap61_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_6_2_pl : PLift (scanGap2 case61 6 = true) := ⟨by decide +kernel⟩
theorem gap61_6_2 : scanGap2 case61 6 = true := gap61_6_2_pl.down

theorem gap61_6 : scanGap case61 6 = true := powers_split gap61_6_1 gap61_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_26_1_pl : PLift (scanGap1 case61 26 = true) := ⟨by decide +kernel⟩
theorem gap61_26_1 : scanGap1 case61 26 = true := gap61_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_26_2_pl : PLift (scanGap2 case61 26 = true) := ⟨by decide +kernel⟩
theorem gap61_26_2 : scanGap2 case61 26 = true := gap61_26_2_pl.down

theorem gap61_26 : scanGap case61 26 = true := powers_split gap61_26_1 gap61_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_59_1_pl : PLift (scanGap1 case61 59 = true) := ⟨by decide +kernel⟩
theorem gap61_59_1 : scanGap1 case61 59 = true := gap61_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap61_59_2_pl : PLift (scanGap2 case61 59 = true) := ⟨by decide +kernel⟩
theorem gap61_59_2 : scanGap2 case61 59 = true := gap61_59_2_pl.down

theorem gap61_59 : scanGap case61 59 = true := powers_split gap61_59_1 gap61_59_2

theorem scan61 : ScanOK case61 := ⟨boot61, fun z hz => by
  simp only [case61, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap61_2
  · exact gap61_5
  · exact gap61_6
  · exact gap61_26
  · exact gap61_59
⟩

set_option maxHeartbeats 40000000 in
private def seed67_pl : PLift (Seeded case67) := ⟨
  start (g:=59) (k:=155) (n:=16263) (last:=67)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 67]) (D:=[77, 99, 201, 231, 469, 603, 693, 737, 1407, 2211, 4221, 5159]) (by decide +kernel)⟩
theorem seed67 : Seeded case67 := seed67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot67_1_pl : PLift (scanBoot1 case67 = true) := ⟨by decide +kernel⟩
theorem boot67_1 : scanBoot1 case67 = true := boot67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot67_2_pl : PLift (scanBoot2 case67 = true) := ⟨by decide +kernel⟩
theorem boot67_2 : scanBoot2 case67 = true := boot67_2_pl.down

theorem boot67 : scanBoot case67 = true := powers_split boot67_1 boot67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_2_1_pl : PLift (scanGap1 case67 2 = true) := ⟨by decide +kernel⟩
theorem gap67_2_1 : scanGap1 case67 2 = true := gap67_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_2_2_pl : PLift (scanGap2 case67 2 = true) := ⟨by decide +kernel⟩
theorem gap67_2_2 : scanGap2 case67 2 = true := gap67_2_2_pl.down

theorem gap67_2 : scanGap case67 2 = true := powers_split gap67_2_1 gap67_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_5_1_pl : PLift (scanGap1 case67 5 = true) := ⟨by decide +kernel⟩
theorem gap67_5_1 : scanGap1 case67 5 = true := gap67_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_5_2_pl : PLift (scanGap2 case67 5 = true) := ⟨by decide +kernel⟩
theorem gap67_5_2 : scanGap2 case67 5 = true := gap67_5_2_pl.down

theorem gap67_5 : scanGap case67 5 = true := powers_split gap67_5_1 gap67_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_6_1_pl : PLift (scanGap1 case67 6 = true) := ⟨by decide +kernel⟩
theorem gap67_6_1 : scanGap1 case67 6 = true := gap67_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_6_2_pl : PLift (scanGap2 case67 6 = true) := ⟨by decide +kernel⟩
theorem gap67_6_2 : scanGap2 case67 6 = true := gap67_6_2_pl.down

theorem gap67_6 : scanGap case67 6 = true := powers_split gap67_6_1 gap67_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_26_1_pl : PLift (scanGap1 case67 26 = true) := ⟨by decide +kernel⟩
theorem gap67_26_1 : scanGap1 case67 26 = true := gap67_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_26_2_pl : PLift (scanGap2 case67 26 = true) := ⟨by decide +kernel⟩
theorem gap67_26_2 : scanGap2 case67 26 = true := gap67_26_2_pl.down

theorem gap67_26 : scanGap case67 26 = true := powers_split gap67_26_1 gap67_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_59_1_pl : PLift (scanGap1 case67 59 = true) := ⟨by decide +kernel⟩
theorem gap67_59_1 : scanGap1 case67 59 = true := gap67_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap67_59_2_pl : PLift (scanGap2 case67 59 = true) := ⟨by decide +kernel⟩
theorem gap67_59_2 : scanGap2 case67 59 = true := gap67_59_2_pl.down

theorem gap67_59 : scanGap case67 59 = true := powers_split gap67_59_1 gap67_59_2

theorem scan67 : ScanOK case67 := ⟨boot67, fun z hz => by
  simp only [case67, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap67_2
  · exact gap67_5
  · exact gap67_6
  · exact gap67_26
  · exact gap67_59
⟩

set_option maxHeartbeats 40000000 in
private def seed71_pl : PLift (Seeded case71) := ⟨
  start (g:=59) (k:=159) (n:=17163) (last:=71)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 71]) (D:=[77, 99, 213, 231, 497, 639, 693, 781, 1491, 2343, 4473, 5467]) (by decide +kernel)⟩
theorem seed71 : Seeded case71 := seed71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot71_1_pl : PLift (scanBoot1 case71 = true) := ⟨by decide +kernel⟩
theorem boot71_1 : scanBoot1 case71 = true := boot71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot71_2_pl : PLift (scanBoot2 case71 = true) := ⟨by decide +kernel⟩
theorem boot71_2 : scanBoot2 case71 = true := boot71_2_pl.down

theorem boot71 : scanBoot case71 = true := powers_split boot71_1 boot71_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_2_1_pl : PLift (scanGap1 case71 2 = true) := ⟨by decide +kernel⟩
theorem gap71_2_1 : scanGap1 case71 2 = true := gap71_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_2_2_pl : PLift (scanGap2 case71 2 = true) := ⟨by decide +kernel⟩
theorem gap71_2_2 : scanGap2 case71 2 = true := gap71_2_2_pl.down

theorem gap71_2 : scanGap case71 2 = true := powers_split gap71_2_1 gap71_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_5_1_pl : PLift (scanGap1 case71 5 = true) := ⟨by decide +kernel⟩
theorem gap71_5_1 : scanGap1 case71 5 = true := gap71_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_5_2_pl : PLift (scanGap2 case71 5 = true) := ⟨by decide +kernel⟩
theorem gap71_5_2 : scanGap2 case71 5 = true := gap71_5_2_pl.down

theorem gap71_5 : scanGap case71 5 = true := powers_split gap71_5_1 gap71_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_6_1_pl : PLift (scanGap1 case71 6 = true) := ⟨by decide +kernel⟩
theorem gap71_6_1 : scanGap1 case71 6 = true := gap71_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_6_2_pl : PLift (scanGap2 case71 6 = true) := ⟨by decide +kernel⟩
theorem gap71_6_2 : scanGap2 case71 6 = true := gap71_6_2_pl.down

theorem gap71_6 : scanGap case71 6 = true := powers_split gap71_6_1 gap71_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_26_1_pl : PLift (scanGap1 case71 26 = true) := ⟨by decide +kernel⟩
theorem gap71_26_1 : scanGap1 case71 26 = true := gap71_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_26_2_pl : PLift (scanGap2 case71 26 = true) := ⟨by decide +kernel⟩
theorem gap71_26_2 : scanGap2 case71 26 = true := gap71_26_2_pl.down

theorem gap71_26 : scanGap case71 26 = true := powers_split gap71_26_1 gap71_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_59_1_pl : PLift (scanGap1 case71 59 = true) := ⟨by decide +kernel⟩
theorem gap71_59_1 : scanGap1 case71 59 = true := gap71_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap71_59_2_pl : PLift (scanGap2 case71 59 = true) := ⟨by decide +kernel⟩
theorem gap71_59_2 : scanGap2 case71 59 = true := gap71_59_2_pl.down

theorem gap71_59 : scanGap case71 59 = true := powers_split gap71_59_1 gap71_59_2

theorem scan71 : ScanOK case71 := ⟨boot71, fun z hz => by
  simp only [case71, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap71_2
  · exact gap71_5
  · exact gap71_6
  · exact gap71_26
  · exact gap71_59
⟩

set_option maxHeartbeats 40000000 in
private def seed73_pl : PLift (Seeded case73) := ⟨
  start (g:=59) (k:=161) (n:=17613) (last:=73)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 73]) (D:=[77, 99, 219, 231, 511, 657, 693, 803, 1533, 2409, 4599, 5621]) (by decide +kernel)⟩
theorem seed73 : Seeded case73 := seed73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot73_1_pl : PLift (scanBoot1 case73 = true) := ⟨by decide +kernel⟩
theorem boot73_1 : scanBoot1 case73 = true := boot73_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot73_2_pl : PLift (scanBoot2 case73 = true) := ⟨by decide +kernel⟩
theorem boot73_2 : scanBoot2 case73 = true := boot73_2_pl.down

theorem boot73 : scanBoot case73 = true := powers_split boot73_1 boot73_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_2_1_pl : PLift (scanGap1 case73 2 = true) := ⟨by decide +kernel⟩
theorem gap73_2_1 : scanGap1 case73 2 = true := gap73_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_2_2_pl : PLift (scanGap2 case73 2 = true) := ⟨by decide +kernel⟩
theorem gap73_2_2 : scanGap2 case73 2 = true := gap73_2_2_pl.down

theorem gap73_2 : scanGap case73 2 = true := powers_split gap73_2_1 gap73_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_5_1_pl : PLift (scanGap1 case73 5 = true) := ⟨by decide +kernel⟩
theorem gap73_5_1 : scanGap1 case73 5 = true := gap73_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_5_2_pl : PLift (scanGap2 case73 5 = true) := ⟨by decide +kernel⟩
theorem gap73_5_2 : scanGap2 case73 5 = true := gap73_5_2_pl.down

theorem gap73_5 : scanGap case73 5 = true := powers_split gap73_5_1 gap73_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_6_1_pl : PLift (scanGap1 case73 6 = true) := ⟨by decide +kernel⟩
theorem gap73_6_1 : scanGap1 case73 6 = true := gap73_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_6_2_pl : PLift (scanGap2 case73 6 = true) := ⟨by decide +kernel⟩
theorem gap73_6_2 : scanGap2 case73 6 = true := gap73_6_2_pl.down

theorem gap73_6 : scanGap case73 6 = true := powers_split gap73_6_1 gap73_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_26_1_pl : PLift (scanGap1 case73 26 = true) := ⟨by decide +kernel⟩
theorem gap73_26_1 : scanGap1 case73 26 = true := gap73_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_26_2_pl : PLift (scanGap2 case73 26 = true) := ⟨by decide +kernel⟩
theorem gap73_26_2 : scanGap2 case73 26 = true := gap73_26_2_pl.down

theorem gap73_26 : scanGap case73 26 = true := powers_split gap73_26_1 gap73_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_59_1_pl : PLift (scanGap1 case73 59 = true) := ⟨by decide +kernel⟩
theorem gap73_59_1 : scanGap1 case73 59 = true := gap73_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap73_59_2_pl : PLift (scanGap2 case73 59 = true) := ⟨by decide +kernel⟩
theorem gap73_59_2 : scanGap2 case73 59 = true := gap73_59_2_pl.down

theorem gap73_59 : scanGap case73 59 = true := powers_split gap73_59_1 gap73_59_2

theorem scan73 : ScanOK case73 := ⟨boot73, fun z hz => by
  simp only [case73, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap73_2
  · exact gap73_5
  · exact gap73_6
  · exact gap73_26
  · exact gap73_59
⟩

set_option maxHeartbeats 40000000 in
private def seed79_pl : PLift (Seeded case79) := ⟨
  start (g:=59) (k:=165) (n:=18963) (last:=77)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 77]) (D:=[79, 99, 231, 237, 553, 693, 711, 869, 1659, 2607, 4977, 6083]) (by decide +kernel)⟩
theorem seed79 : Seeded case79 := seed79_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot79_1_pl : PLift (scanBoot1 case79 = true) := ⟨by decide +kernel⟩
theorem boot79_1 : scanBoot1 case79 = true := boot79_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot79_2_pl : PLift (scanBoot2 case79 = true) := ⟨by decide +kernel⟩
theorem boot79_2 : scanBoot2 case79 = true := boot79_2_pl.down

theorem boot79 : scanBoot case79 = true := powers_split boot79_1 boot79_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_2_1_pl : PLift (scanGap1 case79 2 = true) := ⟨by decide +kernel⟩
theorem gap79_2_1 : scanGap1 case79 2 = true := gap79_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_2_2_pl : PLift (scanGap2 case79 2 = true) := ⟨by decide +kernel⟩
theorem gap79_2_2 : scanGap2 case79 2 = true := gap79_2_2_pl.down

theorem gap79_2 : scanGap case79 2 = true := powers_split gap79_2_1 gap79_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_5_1_pl : PLift (scanGap1 case79 5 = true) := ⟨by decide +kernel⟩
theorem gap79_5_1 : scanGap1 case79 5 = true := gap79_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_5_2_pl : PLift (scanGap2 case79 5 = true) := ⟨by decide +kernel⟩
theorem gap79_5_2 : scanGap2 case79 5 = true := gap79_5_2_pl.down

theorem gap79_5 : scanGap case79 5 = true := powers_split gap79_5_1 gap79_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_6_1_pl : PLift (scanGap1 case79 6 = true) := ⟨by decide +kernel⟩
theorem gap79_6_1 : scanGap1 case79 6 = true := gap79_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_6_2_pl : PLift (scanGap2 case79 6 = true) := ⟨by decide +kernel⟩
theorem gap79_6_2 : scanGap2 case79 6 = true := gap79_6_2_pl.down

theorem gap79_6 : scanGap case79 6 = true := powers_split gap79_6_1 gap79_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_26_1_pl : PLift (scanGap1 case79 26 = true) := ⟨by decide +kernel⟩
theorem gap79_26_1 : scanGap1 case79 26 = true := gap79_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_26_2_pl : PLift (scanGap2 case79 26 = true) := ⟨by decide +kernel⟩
theorem gap79_26_2 : scanGap2 case79 26 = true := gap79_26_2_pl.down

theorem gap79_26 : scanGap case79 26 = true := powers_split gap79_26_1 gap79_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_59_1_pl : PLift (scanGap1 case79 59 = true) := ⟨by decide +kernel⟩
theorem gap79_59_1 : scanGap1 case79 59 = true := gap79_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap79_59_2_pl : PLift (scanGap2 case79 59 = true) := ⟨by decide +kernel⟩
theorem gap79_59_2 : scanGap2 case79 59 = true := gap79_59_2_pl.down

theorem gap79_59 : scanGap case79 59 = true := powers_split gap79_59_1 gap79_59_2

theorem scan79 : ScanOK case79 := ⟨boot79, fun z hz => by
  simp only [case79, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap79_2
  · exact gap79_5
  · exact gap79_6
  · exact gap79_26
  · exact gap79_59
⟩

set_option maxHeartbeats 40000000 in
private def seed83_pl : PLift (Seeded case83) := ⟨
  start (g:=59) (k:=165) (n:=19863) (last:=77)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 77]) (D:=[83, 99, 231, 249, 581, 693, 747, 913, 1743, 2739, 5229, 6391]) (by decide +kernel)⟩
theorem seed83 : Seeded case83 := seed83_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot83_1_pl : PLift (scanBoot1 case83 = true) := ⟨by decide +kernel⟩
theorem boot83_1 : scanBoot1 case83 = true := boot83_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot83_2_pl : PLift (scanBoot2 case83 = true) := ⟨by decide +kernel⟩
theorem boot83_2 : scanBoot2 case83 = true := boot83_2_pl.down

theorem boot83 : scanBoot case83 = true := powers_split boot83_1 boot83_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_2_1_pl : PLift (scanGap1 case83 2 = true) := ⟨by decide +kernel⟩
theorem gap83_2_1 : scanGap1 case83 2 = true := gap83_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_2_2_pl : PLift (scanGap2 case83 2 = true) := ⟨by decide +kernel⟩
theorem gap83_2_2 : scanGap2 case83 2 = true := gap83_2_2_pl.down

theorem gap83_2 : scanGap case83 2 = true := powers_split gap83_2_1 gap83_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_5_1_pl : PLift (scanGap1 case83 5 = true) := ⟨by decide +kernel⟩
theorem gap83_5_1 : scanGap1 case83 5 = true := gap83_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_5_2_pl : PLift (scanGap2 case83 5 = true) := ⟨by decide +kernel⟩
theorem gap83_5_2 : scanGap2 case83 5 = true := gap83_5_2_pl.down

theorem gap83_5 : scanGap case83 5 = true := powers_split gap83_5_1 gap83_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_6_1_pl : PLift (scanGap1 case83 6 = true) := ⟨by decide +kernel⟩
theorem gap83_6_1 : scanGap1 case83 6 = true := gap83_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_6_2_pl : PLift (scanGap2 case83 6 = true) := ⟨by decide +kernel⟩
theorem gap83_6_2 : scanGap2 case83 6 = true := gap83_6_2_pl.down

theorem gap83_6 : scanGap case83 6 = true := powers_split gap83_6_1 gap83_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_26_1_pl : PLift (scanGap1 case83 26 = true) := ⟨by decide +kernel⟩
theorem gap83_26_1 : scanGap1 case83 26 = true := gap83_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_26_2_pl : PLift (scanGap2 case83 26 = true) := ⟨by decide +kernel⟩
theorem gap83_26_2 : scanGap2 case83 26 = true := gap83_26_2_pl.down

theorem gap83_26 : scanGap case83 26 = true := powers_split gap83_26_1 gap83_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_59_1_pl : PLift (scanGap1 case83 59 = true) := ⟨by decide +kernel⟩
theorem gap83_59_1 : scanGap1 case83 59 = true := gap83_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap83_59_2_pl : PLift (scanGap2 case83 59 = true) := ⟨by decide +kernel⟩
theorem gap83_59_2 : scanGap2 case83 59 = true := gap83_59_2_pl.down

theorem gap83_59 : scanGap case83 59 = true := powers_split gap83_59_1 gap83_59_2

theorem scan83 : ScanOK case83 := ⟨boot83, fun z hz => by
  simp only [case83, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap83_2
  · exact gap83_5
  · exact gap83_6
  · exact gap83_26
  · exact gap83_59
⟩

set_option maxHeartbeats 40000000 in
private def seed89_pl : PLift (Seeded case89) := ⟨
  start (g:=59) (k:=165) (n:=21213) (last:=77)
    (L:=[1, 3, 7, 9, 11, 21, 33, 63, 77]) (D:=[89, 99, 231, 267, 623, 693, 801, 979, 1869, 2937, 5607, 6853]) (by decide +kernel)⟩
theorem seed89 : Seeded case89 := seed89_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot89_1_pl : PLift (scanBoot1 case89 = true) := ⟨by decide +kernel⟩
theorem boot89_1 : scanBoot1 case89 = true := boot89_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot89_2_pl : PLift (scanBoot2 case89 = true) := ⟨by decide +kernel⟩
theorem boot89_2 : scanBoot2 case89 = true := boot89_2_pl.down

theorem boot89 : scanBoot case89 = true := powers_split boot89_1 boot89_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_2_1_pl : PLift (scanGap1 case89 2 = true) := ⟨by decide +kernel⟩
theorem gap89_2_1 : scanGap1 case89 2 = true := gap89_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_2_2_pl : PLift (scanGap2 case89 2 = true) := ⟨by decide +kernel⟩
theorem gap89_2_2 : scanGap2 case89 2 = true := gap89_2_2_pl.down

theorem gap89_2 : scanGap case89 2 = true := powers_split gap89_2_1 gap89_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_5_1_pl : PLift (scanGap1 case89 5 = true) := ⟨by decide +kernel⟩
theorem gap89_5_1 : scanGap1 case89 5 = true := gap89_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_5_2_pl : PLift (scanGap2 case89 5 = true) := ⟨by decide +kernel⟩
theorem gap89_5_2 : scanGap2 case89 5 = true := gap89_5_2_pl.down

theorem gap89_5 : scanGap case89 5 = true := powers_split gap89_5_1 gap89_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_6_1_pl : PLift (scanGap1 case89 6 = true) := ⟨by decide +kernel⟩
theorem gap89_6_1 : scanGap1 case89 6 = true := gap89_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_6_2_pl : PLift (scanGap2 case89 6 = true) := ⟨by decide +kernel⟩
theorem gap89_6_2 : scanGap2 case89 6 = true := gap89_6_2_pl.down

theorem gap89_6 : scanGap case89 6 = true := powers_split gap89_6_1 gap89_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_26_1_pl : PLift (scanGap1 case89 26 = true) := ⟨by decide +kernel⟩
theorem gap89_26_1 : scanGap1 case89 26 = true := gap89_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_26_2_pl : PLift (scanGap2 case89 26 = true) := ⟨by decide +kernel⟩
theorem gap89_26_2 : scanGap2 case89 26 = true := gap89_26_2_pl.down

theorem gap89_26 : scanGap case89 26 = true := powers_split gap89_26_1 gap89_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_59_1_pl : PLift (scanGap1 case89 59 = true) := ⟨by decide +kernel⟩
theorem gap89_59_1 : scanGap1 case89 59 = true := gap89_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap89_59_2_pl : PLift (scanGap2 case89 59 = true) := ⟨by decide +kernel⟩
theorem gap89_59_2 : scanGap2 case89 59 = true := gap89_59_2_pl.down

theorem gap89_59 : scanGap case89 59 = true := powers_split gap89_59_1 gap89_59_2

theorem scan89 : ScanOK case89 := ⟨boot89, fun z hz => by
  simp only [case89, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap89_2
  · exact gap89_5
  · exact gap89_6
  · exact gap89_26
  · exact gap89_59
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed37, scan37⟩, ⟨⟨seed41, scan41⟩, ⟨⟨seed43, scan43⟩, ⟨⟨seed47, scan47⟩, ⟨⟨seed53, scan53⟩, ⟨⟨seed59, scan59⟩, ⟨⟨seed61, scan61⟩, ⟨⟨seed67, scan67⟩, ⟨⟨seed71, scan71⟩, ⟨⟨seed73, scan73⟩, ⟨⟨seed79, scan79⟩, ⟨⟨seed83, scan83⟩, ⟨⟨seed89, scan89⟩, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T, sub, s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.cast_sum, s, Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T, ?_, val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd, ?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.NineSevenElevenSieveChild3

theorem omaChildProof3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro b q h3eq h5b hcard h7b h11b hnd13 hnd17 hnd19 hnd23 hnd29 hnd31 hb hq _hq3 hcop largest _n bound odd abundant primitive _three _many _E _P _R _G _gap _dvd _pos _cover
  exact OMA.NineSevenElevenSieveChild3.filtered abundant (OMA.NineSevenElevenSieveChild3.represent OMA.NineSevenElevenSieveChild3.verified
    b q hb hq hcop largest h3eq h5b h7b h11b hnd13 hnd17 hnd19 hnd23 hnd29 hnd31 bound odd abundant primitive hcard)

end

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
