import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Split G3.H1.R1.H4 (17|b, 19..29 nmid b) by 31, 37, 41.

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

open Finset ArithmeticFunction

-- 31 | b.
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → ¬ 5 ∣ b → 7 ∣ b → 11 ∣ b → ¬ 13 ∣ b →
    17 ∣ b →
    ¬ 19 ∣ b → ¬ 23 ∣ b → ¬ 29 ∣ b →
    31 ∣ b →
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

-- 31 nmid b and 37 | b.
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → ¬ 5 ∣ b → 7 ∣ b → 11 ∣ b → ¬ 13 ∣ b →
    17 ∣ b →
    ¬ 19 ∣ b → ¬ 23 ∣ b → ¬ 29 ∣ b →
    ¬ 31 ∣ b → 37 ∣ b →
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

-- 31 nmid b, 37 nmid b, and 41 | b.
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → ¬ 5 ∣ b → 7 ∣ b → 11 ∣ b → ¬ 13 ∣ b →
    17 ∣ b →
    ¬ 19 ∣ b → ¬ 23 ∣ b → ¬ 29 ∣ b →
    ¬ 31 ∣ b → ¬ 37 ∣ b → 41 ∣ b →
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

-- 31 nmid b, 37 nmid b, and 41 nmid b.
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → ¬ 5 ∣ b → 7 ∣ b → 11 ∣ b → ¬ 13 ∣ b →
    17 ∣ b →
    ¬ 19 ∣ b → ¬ 23 ∣ b → ¬ 29 ∣ b →
    ¬ 31 ∣ b → ¬ 37 ∣ b → ¬ 41 ∣ b →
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
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro f1 f2 f3 f4 b q h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases d1 : 31 ∣ b
  · exact f1 b q h1 h2 h3 h4 h5 h6 h7 h8 h9 d1
  · by_cases d2 : 37 ∣ b
    · exact f2 b q h1 h2 h3 h4 h5 h6 h7 h8 h9 d1 d2
    · by_cases d3 : 41 ∣ b
      · exact f3 b q h1 h2 h3 h4 h5 h6 h7 h8 h9 d1 d2 d3
      · exact f4 b q h1 h2 h3 h4 h5 h6 h7 h8 h9 d1 d2 d3

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3: v_3<=1, 5∤, 7∣, 11∣, 13∤, 17∤, 19∤, 23∣
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3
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
namespace OMA.ThreeSevenElevenNoThirteen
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

theorem primeCoordinates_231 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h13 : ¬ 13 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: xs ∧
      ∀ x ∈ xs, 17 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have ht3 (p : ℕ) (hp' : p ∈ t3) : 17 ≤ p := by
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne13 : p ≠ 13 := fun h => h13 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hne15 : p ≠ 15 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := fun p hp' => (by decide : 11 ≤ 17).trans (ht3 p hp')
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

def step (z : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (!(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, q, m, s => step z (walk z k) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 13365 m && (Nat.ble (s+1152) (2*m) || Nat.ble (48 * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/C.q+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap 8 (C.q+2) m s) 29 (3*7) (4*7 + 4) 4

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s) 29 (3*7) (4*7 + 4) 4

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

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def gapQ (C : Case) (z m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.q+1) m s (gapBody C z)

def gapP (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/C.q+1) m s (gapQ C z)

def gap11 (C : Case) (z m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/C.q+1) m s (gapP C z)

def walkStepPred (z k m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (t+2))

theorem walk_from_testOdd {z k q m s count start : ℕ}
    (hhead : (!(Nat.beq ((s - z) % (2*m - s)) 0) || Nat.blt ((s - z) / (2*m - s)) q || Nat.ble (10^21) (m * ((s - z) / (2*m - s)))) = true)
    (hst : (if Nat.beq ((max q (s / (2*m - s) + 1)) % 2) 1 then max q (s / (2*m - s) + 1) else max q (s / (2*m - s) + 1) + 1) = start)
    (hcnt : ((ceiling m (s / (2*m - s) + 1 + 1) 12 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z k m s) count start = true) :
    walk z (k + 1) q m s = true := by
  have hr : testRange (max q (s / (2*m - s) + 1)) (ceiling m (s / (2*m - s) + 1 + 1) 12)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk step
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

theorem walk_sound {z k b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k b m s = true) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    simp only [walk,step,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.blt_eq,beq_false_iff] at ok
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
      rw [div] at ok
      omega
    | cons x xs =>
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
      exact ih child (by omega) (Nat.mul_pos mp (pow_pos tp _))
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
    (h : m<220000000000) : 13365 ≤ m ∧ (s+1152≤2*m ∨ 48 * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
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
def Case.base (C : Case) := 231*C.p*C.q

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
  lower : 17 ≤ C.p ∧ 19 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (17 ≤ C.p ∧ 19 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,C.p,C.q], bankOK ((L++D).take 12) C.base p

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
    (mem : p ∈ [7,11,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> nlinarith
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
    (hp : p.Prime) (size : 4*((a+10)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+10 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 10, z/p-(a+9)+i ∉ C.gaps := by
    by_cases h : z/p-(a+9) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+9-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+9-i≤a+9 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+10*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+9-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+9-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+9-i)=z/p-(a+9)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases h : 155 < p
  · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
  · exact reserve_at (a:=11) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz;omega)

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

def case17_31 : Case := ⟨17,31,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def casesList := [case17_31]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 13365 ≤ m ∧ 48*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 13365 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 48 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    nlinarith only [slope',bad,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 48 * t ≤ 48 * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left 48 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2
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
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 11, 1 ≤ r ∧
    231*a*b*pMin c r < 10^21 ∧
    90*((a-1)*(b-1)*pDen c r) < 77*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 1 ≤ xs.length) (lu : xs.length < 11)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : 231*number ((p,i)::(q,j)::xs) < 10^21)
    (hi : 90*number ((p,i)::(q,j)::xs) < 77*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 231*(p^i*(q^j*number xs)) < 10^21 at cap
    have h1 : a*b*pMin c xs.length ≤ p^i*(q^j*number xs) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
        (Nat.mul_le_mul (ql.trans (Nat.le_self_pow jp.ne' q)) (pMin_le fit))
    have h2 : 231*a*b*pMin c xs.length = 231*(a*b*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 231 h1).trans_lt cap
  let ys := (p,i)::(q,j)::xs
  have low : (90:ℚ)/77 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 77]; exact hi : 90*number ys < divisorSum ys*77)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans
    (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (pDen_pos ac xs.length)
  have ub : (90:ℚ)/77 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (77:ℚ)] at ub
  exact_mod_cast ub

theorem chooseCase {p' q' : ℕ} (hcond : p' = 17) (hv_eq : q' = 31) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q :=
  ⟨case17_31, List.mem_cons_self, hcond, hv_eq⟩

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
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    n = 3 * 7^a7 * 11^a11 * number xs ∧
    0 < number xs ∧ 231 * number xs < 10^21 ∧ 90 * number xs < 77 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 3 * 7^a7 * 11^a11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons] at h
    change 3^1 * (7^a7 * (11^a11 * number xs)) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 1 * (powerSum 7 a7 * (powerSum 11 a11 * divisorSum xs)) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 1 = 4 by decide] at h
    linarith
  have abundant : 2 * (3 * 7^a7 * 11^a11 * number xs) <
      4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have cap : 231 * number xs < 10^21 := by
    have hle : 231 ≤ 3 * 7^a7 * 11^a11 := by nlinarith
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 90 * number xs < 77 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) ≤ (7 * 7^a7) * (11 * 11^a11) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 60)
    have h1 : 60 * (4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs) =
        4 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11)) * divisorSum xs := by ring
    have h2 : 4 * ((7 * 7^a7) * (11 * 11^a11)) * divisorSum xs =
        (4 * 7^a7 * 11^a11) * (77 * divisorSum xs) := by ring
    have h3' : 60 * (2 * (3 * 7^a7 * 11^a11 * number xs)) =
        (4 * 7^a7 * 11^a11) * (90 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 4 gprod)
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

theorem first_lift {C : Case} {a7 a11 i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j) :
    Scaled C (3*7^a7*11^a11*C.p^i*C.q^j) := by
  have bp : 0 < C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    pp (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _) _)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) (pow_pos pp.pos _)) sp
    qp (small_reserve hm qp (by simp)) (j-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  have eq : C.q^j = C.q*C.q^(j-1) := by rw [← pow_succ', show j-1+1=j by omega]
  rw [e7, e11, ep, eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {a7 a11 i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j)
    (lt : 3*7^a7*11^a11*C.p^i*C.q^j*C.q < 10^21) :
    let m := 3*7^a7*11^a11*C.p^i*C.q^j
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i*powerSum C.q j
    bootstrap 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 (C.q+2) m s = true := by
  obtain ⟨pl, ql⟩ := hm.lower
  have cap : (10^21-1)/C.q+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) C.q; omega
  have small : 3*7^a7*11^a11*C.p^i*C.q^j < (10^21-1)/C.q+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < C.q)).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have pp : 0 < C.p^i := by positivity
  have pq : 0 < C.q^j := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 pp) pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) b₀
  have b₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq).trans_lt small) b₁
  have b₃ := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small b₂
  refine ⟨b₃, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 pp) pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) g₀
  have g₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq).trans_lt small) g₁
  have x := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small g₂
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (3*7^a7*11^a11*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3*7^a7*11^a11*C.p^i*C.q^j
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl, ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h₃ := h.extend (j:=1) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have hp := h₁₁.extend (j:=i) (by omega : 11+2 ≤ C.p) pp
    have hq := hp.extend (j:=j) pq qp
    simpa only [one_mul, pow_one, show powerSum 3 1 = 4 by decide] using hq
  have cap : m*C.q < 10^21 := by
    have lb := fit.1
    have pc : C.q ≤ number ((t,e)::xs) :=
      (by omega : C.q ≤ t).trans ((Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 ip jp cap
  have init := first_lift hm pp qp h7 h11 ip jp
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have vp : 17 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have vq : 19 ≤ C.q^j := ql.trans (Nat.le_self_pow jp.ne' _)
    have h : 74613 ≤ m := by
      dsimp only [m]
      calc 74613 = 3 * 7 * 11 * 17 * 19 := by decide
        _ ≤ 3 * 7^a7 * 11^a11 * C.p^i * C.q^j := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit (by simp only [List.length_cons]; omega) enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 4*7 ≤ 4*powerSum 7 a7 := Nat.mul_le_mul_left 4 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 4*7*11 ≤ 4*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 : 4*7*11*17 ≤ 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i :=
      Nat.mul_le_mul p2 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p4 := Nat.le_mul_of_pos_right (4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i) (sPos qp.pos j)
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
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep (by omega) lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p v t i j e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(p,i)::(v,j)::(t,e)::xs)
    (fit : TailFits 17 ((p,i)::(v,j)::(t,e)::xs)) (hcond : p = 17) (hv_eq : v = 31) (rep : LastSingle ((t,e)::xs)) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 coords
  have lu : xs.length+1 < 11 := by
    by_contra! bad
    have ub := pMin_le fit
    have ld : 13 ≤ ((p,i)::(v,j)::(t,e)::xs).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 17) ld).trans ub
    have h231 := Nat.mul_le_mul_left 231 h
    have hbig : 10^21 ≤ 231 * pMin 17 13 := by decide +kernel
    omega
  obtain ⟨pl, _, pp, _, ip, pq, _, vp, _, jp, tl⟩ := fit
  have poss : ∀ a' b' c' : ℕ, 1 < a' → 1 < b' → 1 < c' → a' ≤ p → b' ≤ v → c' ≤ v+2 → possiblePair a' b' c' := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp vp ip jp (by simp) lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1, tl.2⟩
  have _ := poss
  obtain ⟨C, mem, rfl, rfl⟩ := chooseCase hcond hv_eq
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 3*7^(n.factorization 7)*11^(n.factorization 11)*C.p^i*C.q^j*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp vp pq h7 h11 ip jp tl rep (by omega) zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3le : b.factorization 3 ≤ 1) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (h13b : ¬ 13 ∣ b) (h17b : 17 ∣ b) (hn19b : ¬ 19 ∣ b) (hn23b : ¬ 23 ∣ b) (hn29b : ¬ 29 ∣ b) (h31b : 31 ∣ b) 
    (h3n : 3 ∣ b*q)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (many : 4 < (b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  revert h31b
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩
  have hq11 : 11 < q := largest 11 h11mem
  have h3b : 3 ∣ b := by
    rcases Nat.prime_three.dvd_mul.mp h3n with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have h3eq_b : b.factorization 3 = 1 := by
    have := (Nat.prime_three.dvd_iff_one_le_factorization bp).mp h3b; omega
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; linarith
  have hq_ne13 : q ≠ 13 := by
    intro h; subst h
    have hsub : n.primeFactors ⊆ {3, 7, 11, 13} := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with hpb | hpq
      · have hlt := largest p (Nat.mem_primeFactors.mpr ⟨hpr, hpb, bp⟩)
        obtain ⟨k, hk⟩ := odd.of_dvd_nat hdvd
        have hne5 : p ≠ 5 := fun h => h5b (h ▸ hpb)
        have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
        have := hpr.one_lt
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp hpq
        simp [this]
    have hle := Finset.card_le_card hsub
    dsimp only [n] at hle
    have h4c : ({3, 7, 11, 13} : Finset ℕ).card ≤ 4 := by decide
    omega
  have h13n : ¬ 13 ∣ n := by
    intro h
    rcases (show Nat.Prime 13 by decide).dvd_mul.mp h with h13 | h13q
    · exact h13b h13
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h13q; exact hq_ne13 this.symm
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  obtain ⟨xs, coords, h17⟩ := primeCoordinates_231 odd h3n h5n h7n h11n h13n
  have h3eq' : n.factorization 3 = 1 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq_b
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
        (hq.dvd_iff_one_le_factorization np.ne').mpr factorQ.ge, np.ne'⟩, rfl⟩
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
  have tail : TailFits 17 xs := tailFits_of_sorted (by decide) h17 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  obtain ⟨_, _, _, high, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos coords
  have len : 2 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons, List.length_cons, List.length_cons] at h
    dsimp only [n] at h
    omega
  cases xs with
  | nil => simp at len
  | cons x1 xs1 =>
    obtain ⟨p, i⟩ := x1
    cases xs1 with
    | nil => simp at len
    | cons x2 xs2 =>
      obtain ⟨v, j⟩ := x2
      cases xs2 with
      | nil =>
        exfalso
        obtain ⟨hp17, _, ppr, _, _, hvp, _, vpr, _, _, _⟩ := tail
        have hlim1 := powerSum_lt_lim p i ppr.one_lt
        have hlim2 := powerSum_lt_lim v j vpr.one_lt
        have h1 : 16 * powerSum p i < 17 * p^i := Nat.lt_of_mul_lt_mul_left (a := p - 1) (by
          have hp1 : 16 * p ≤ 17 * (p - 1) := by omega
          calc (p - 1) * (16 * powerSum p i) = 16 * ((p - 1) * powerSum p i) := by ring
            _ < 16 * (p * p^i) := Nat.mul_lt_mul_of_pos_left hlim1 (by decide)
            _ = (16 * p) * p^i := by ring
            _ ≤ (17 * (p - 1)) * p^i := Nat.mul_le_mul_right _ hp1
            _ = (p - 1) * (17 * p^i) := by ring)
        have h2 : 18 * powerSum v j < 19 * v^j := Nat.lt_of_mul_lt_mul_left (a := v - 1) (by
          have hv1 : 18 * v ≤ 19 * (v - 1) := by omega
          calc (v - 1) * (18 * powerSum v j) = 18 * ((v - 1) * powerSum v j) := by ring
            _ < 18 * (v * v^j) := Nat.mul_lt_mul_of_pos_left hlim2 (by decide)
            _ = (18 * v) * v^j := by ring
            _ ≤ (19 * (v - 1)) * v^j := Nat.mul_le_mul_right _ hv1
            _ = (v - 1) * (19 * v^j) := by ring)
        change 90 * (p^i * (v^j * 1)) < 77 * (powerSum p i * (powerSum v j * 1)) at high
        simp only [mul_one] at high
        have h12 : (16 * powerSum p i) * (18 * powerSum v j) < (17 * p^i) * (19 * v^j) :=
          Nat.mul_lt_mul'' h1 h2
        have h12' : 288 * (powerSum p i * powerSum v j) < 323 * (p^i * v^j) := by
          convert h12 using 1 <;> ring
        omega
      | cons x3 xs3 =>
        obtain ⟨t, e⟩ := x3
        have hp_eq : p = 17 := by
          have h17n : 17 ∣ n := dvd_mul_of_dvd_left h17b _
          have h17mem : (17, n.factorization 17) ∈ (p, i) :: (v, j) :: (t, e) :: xs3 := by
            have h : (17, n.factorization 17) ∈ primeCoordinates n :=
              mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h17n, np.ne'⟩, rfl⟩
            rw [coords] at h
            rcases List.mem_cons.mp h with h | h
            · exact absurd (congrArg Prod.fst h) (by simp)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd (congrArg Prod.fst h) (by simp)
              · rcases List.mem_cons.mp h with h | h
                · exact absurd (congrArg Prod.fst h) (by simp)
                · exact h
          rcases List.mem_cons.mp h17mem with h | h
          · exact (congrArg Prod.fst h).symm
          · have hp17 : 17 ≤ p := tail.1
            have hlt : p < 17 := (List.pairwise_cons.mp sorted).1 _ h
            clear h7b h11b h17b h3n; omega
        have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
        have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; linarith
        have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) List.mem_cons_self
        have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hvb : v ∣ b := by
          have hvmem : (v, j) ∈ primeCoordinates n := by
            rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hvn : v ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hvmem).1
          rcases hvpr.dvd_mul.mp hvn with h | h
          · exact h
          · have := (Nat.prime_dvd_prime_iff_eq hvpr hq).mp h; linarith
        have hv_ne19 : v ≠ 19 := fun h => hn19b (h ▸ hvb)
        have hv_ne23 : v ≠ 23 := fun h => hn23b (h ▸ hvb)
        have hv_ne29 : v ≠ 29 := fun h => hn29b (h ▸ hvb)
        intro h31b
        have hv_eq : v = 31 := by
          have hvn : 31 ∣ n := dvd_mul_of_dvd_left h31b _
          have hvmem : (31, n.factorization 31) ∈ (v, j) :: (t, e) :: xs3 := by
            have h : (31, n.factorization 31) ∈ primeCoordinates n :=
              mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hvn, np.ne'⟩, rfl⟩
            rw [coords] at h
            rcases List.mem_cons.mp h with h | h
            · exact absurd (congrArg Prod.fst h) (by simp)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd (congrArg Prod.fst h) (by simp)
              · rcases List.mem_cons.mp h with h | h
                · exact absurd (congrArg Prod.fst h) (by simp)
                · rcases List.mem_cons.mp h with h | h
                  · have := congrArg Prod.fst h; change 31 = p at this; linarith
                  · exact h
          rcases List.mem_cons.mp hvmem with h | h
          · exact (congrArg Prod.fst h).symm
          · have hlt : v < 31 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
            have : v ≠ 18 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 20 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 21 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 22 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 24 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 25 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 26 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 27 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 28 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 30 := fun h => by subst h; exact absurd hvpr (by decide)
            clear h7b h11b h17b h31b h3n; omega
        exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos bound odd abundant primitive coords tail hp_eq hv_eq single

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_31_pl : PLift (Seeded case17_31) := ⟨
  start (g:=30) (k:=93) (n:=41446) (last:=33)
    (L:=[1, 3, 7, 11, 17, 21, 31, 33]) (D:=[51, 77, 93, 119, 187, 217, 231, 341, 357, 527, 561, 651, 1023, 1309, 1581, 2387, 3689, 3927, 5797, 7161, 11067]) (by decide +kernel)⟩
theorem seed17_31 : Seeded case17_31 := seed17_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_31_1_pl : PLift (scanBoot1 case17_31 = true) := ⟨by decide +kernel⟩
theorem boot17_31_1 : scanBoot1 case17_31 = true := boot17_31_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_31_2_pl : PLift (scanBoot2 case17_31 = true) := ⟨by decide +kernel⟩
theorem boot17_31_2 : scanBoot2 case17_31 = true := boot17_31_2_pl.down

theorem boot17_31 : scanBoot case17_31 = true := powers_split boot17_31_1 boot17_31_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_2_1_pl : PLift (scanGap1 case17_31 2 = true) := ⟨by decide +kernel⟩
theorem gap17_31_2_1 : scanGap1 case17_31 2 = true := gap17_31_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_2_2_pl : PLift (scanGap2 case17_31 2 = true) := ⟨by decide +kernel⟩
theorem gap17_31_2_2 : scanGap2 case17_31 2 = true := gap17_31_2_2_pl.down

theorem gap17_31_2 : scanGap case17_31 2 = true := powers_split gap17_31_2_1 gap17_31_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_5_1_pl : PLift (scanGap1 case17_31 5 = true) := ⟨by decide +kernel⟩
theorem gap17_31_5_1 : scanGap1 case17_31 5 = true := gap17_31_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_5_2_pl : PLift (scanGap2 case17_31 5 = true) := ⟨by decide +kernel⟩
theorem gap17_31_5_2 : scanGap2 case17_31 5 = true := gap17_31_5_2_pl.down

theorem gap17_31_5 : scanGap case17_31 5 = true := powers_split gap17_31_5_1 gap17_31_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_odd_10_pl : PLift (testOdd (walkStepPred 6 10 121737 221184) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_odd_10 : testOdd (walkStepPred 6 10 121737 221184) 7 33 = true := gap17_31_6_odd_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_odd_11_pl : PLift (testOdd (walkStepPred 6 10 121737 221184) 21 47 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_odd_11 : testOdd (walkStepPred 6 10 121737 221184) 21 47 = true := gap17_31_6_odd_11_pl.down

theorem gap17_31_6_comb_12 : testOdd (walkStepPred 6 10 121737 221184) 28 33 = true :=
  testOdd_split_eq (by decide) (by decide) gap17_31_6_odd_10 gap17_31_6_odd_11

theorem gap17_31_6_w11_9 : walk 6 11 (case17_31.q+2) 121737 221184 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap17_31_6_comb_12

theorem gap17_31_6_L3h1_8 : (Nat.ble ((10^21-1)/case17_31.q+1) 121737 || (gapBody case17_31 6) 121737 221184) = true :=
  or_right_true (or_right_true gap17_31_6_w11_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L3h2_13_pl : PLift (powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 6) 29 121737 221184 6912 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L3h2_13 : powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 6) 29 121737 221184 6912 = true := gap17_31_6_L3h2_13_pl.down

theorem gap17_31_6_L3_7 : powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 6) 30 3927 6912 6912 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L3h1_8 gap17_31_6_L3h2_13

theorem gap17_31_6_L2h1_6 : (Nat.ble ((10^21-1)/case17_31.q+1) 3927 || (gapQ case17_31 6) 3927 6912) = true :=
  or_right_true gap17_31_6_L3_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L2h2_14_pl : PLift (powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 6) 29 3927 6912 384 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L2h2_14 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 6) 29 3927 6912 384 = true := gap17_31_6_L2h2_14_pl.down

theorem gap17_31_6_L2_5 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 6) 30 231 384 384 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L2h1_6 gap17_31_6_L2h2_14

theorem gap17_31_6_L1h1_4 : (Nat.ble ((10^21-1)/case17_31.q+1) 231 || (gapP case17_31 6) 231 384) = true :=
  or_right_true gap17_31_6_L2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L1h2_15_pl : PLift (powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 6) 29 231 384 32 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L1h2_15 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 6) 29 231 384 32 = true := gap17_31_6_L1h2_15_pl.down

theorem gap17_31_6_L1_3 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 6) 30 21 32 32 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L1h1_4 gap17_31_6_L1h2_15

theorem gap17_31_6_L0h1_2 : (Nat.ble ((10^21-1)/case17_31.q+1) 21 || (gap11 case17_31 6) 21 32) = true :=
  or_right_true gap17_31_6_L1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_odd_25_pl : PLift (testOdd (walkStepPred 6 10 852159 1575936) 20 33 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_odd_25 : testOdd (walkStepPred 6 10 852159 1575936) 20 33 = true := gap17_31_6_odd_25_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_odd_26_pl : PLift (testOdd (walkStepPred 6 10 852159 1575936) 13 73 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_odd_26 : testOdd (walkStepPred 6 10 852159 1575936) 13 73 = true := gap17_31_6_odd_26_pl.down

theorem gap17_31_6_comb_27 : testOdd (walkStepPred 6 10 852159 1575936) 33 33 = true :=
  testOdd_split_eq (by decide) (by decide) gap17_31_6_odd_25 gap17_31_6_odd_26

theorem gap17_31_6_w11_24 : walk 6 11 (case17_31.q+2) 852159 1575936 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap17_31_6_comb_27

theorem gap17_31_6_L3h1_23 : (Nat.ble ((10^21-1)/case17_31.q+1) 852159 || (gapBody case17_31 6) 852159 1575936) = true :=
  or_right_true (or_right_true gap17_31_6_w11_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L3h2_28_pl : PLift (powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 6) 29 852159 1575936 49248 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L3h2_28 : powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 6) 29 852159 1575936 49248 = true := gap17_31_6_L3h2_28_pl.down

theorem gap17_31_6_L3_22 : powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 6) 30 27489 49248 49248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L3h1_23 gap17_31_6_L3h2_28

theorem gap17_31_6_L2h1_21 : (Nat.ble ((10^21-1)/case17_31.q+1) 27489 || (gapQ case17_31 6) 27489 49248) = true :=
  or_right_true gap17_31_6_L3_22

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L2h2_29_pl : PLift (powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 6) 29 27489 49248 2736 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L2h2_29 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 6) 29 27489 49248 2736 = true := gap17_31_6_L2h2_29_pl.down

theorem gap17_31_6_L2_20 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 6) 30 1617 2736 2736 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L2h1_21 gap17_31_6_L2h2_29

theorem gap17_31_6_L1h1_19 : (Nat.ble ((10^21-1)/case17_31.q+1) 1617 || (gapP case17_31 6) 1617 2736) = true :=
  or_right_true gap17_31_6_L2_20

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L1h2_30_pl : PLift (powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 6) 29 1617 2736 228 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L1h2_30 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 6) 29 1617 2736 228 = true := gap17_31_6_L1h2_30_pl.down

theorem gap17_31_6_L1_18 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 6) 30 147 228 228 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L1h1_19 gap17_31_6_L1h2_30

theorem gap17_31_6_L0h1_17 : (Nat.ble ((10^21-1)/case17_31.q+1) 147 || (gap11 case17_31 6) 147 228) = true :=
  or_right_true gap17_31_6_L1_18

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L2h1_36_pl : PLift ((Nat.ble ((10^21-1)/case17_31.q+1) 192423 || (gapQ case17_31 6) 192423 345600) = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L2h1_36 : (Nat.ble ((10^21-1)/case17_31.q+1) 192423 || (gapQ case17_31 6) 192423 345600) = true := gap17_31_6_L2h1_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L2h2_37_pl : PLift (powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 6) 29 192423 345600 19200 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L2h2_37 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 6) 29 192423 345600 19200 = true := gap17_31_6_L2h2_37_pl.down

theorem gap17_31_6_L2_35 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 6) 30 11319 19200 19200 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L2h1_36 gap17_31_6_L2h2_37

theorem gap17_31_6_L1h1_34 : (Nat.ble ((10^21-1)/case17_31.q+1) 11319 || (gapP case17_31 6) 11319 19200) = true :=
  or_right_true gap17_31_6_L2_35

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L1h2_38_pl : PLift (powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 6) 29 11319 19200 1600 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L1h2_38 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 6) 29 11319 19200 1600 = true := gap17_31_6_L1h2_38_pl.down

theorem gap17_31_6_L1_33 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 6) 30 1029 1600 1600 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L1h1_34 gap17_31_6_L1h2_38

theorem gap17_31_6_L0h1_32 : (Nat.ble ((10^21-1)/case17_31.q+1) 1029 || (gap11 case17_31 6) 1029 1600) = true :=
  or_right_true gap17_31_6_L1_33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L0h1_40_pl : PLift ((Nat.ble ((10^21-1)/case17_31.q+1) 7203 || (gap11 case17_31 6) 7203 11204) = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L0h1_40 : (Nat.ble ((10^21-1)/case17_31.q+1) 7203 || (gap11 case17_31 6) 7203 11204) = true := gap17_31_6_L0h1_40_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_6_L0h2_41_pl : PLift (powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 6) 26 7203 11204 4 = true) := ⟨by decide +kernel⟩
theorem gap17_31_6_L0h2_41 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 6) 26 7203 11204 4 = true := gap17_31_6_L0h2_41_pl.down

theorem gap17_31_6_L0h2_39 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 6) 27 1029 1600 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L0h1_40 gap17_31_6_L0h2_41

theorem gap17_31_6_L0h2_31 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 6) 28 147 228 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L0h1_32 gap17_31_6_L0h2_39

theorem gap17_31_6_L0h2_16 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 6) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L0h1_17 gap17_31_6_L0h2_31

theorem gap17_31_6_top_1 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 6) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_6_L0h1_2 gap17_31_6_L0h2_16

theorem gap17_31_6 : scanGap case17_31 6 = true := gap17_31_6_top_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_9_1_pl : PLift (scanGap1 case17_31 9 = true) := ⟨by decide +kernel⟩
theorem gap17_31_9_1 : scanGap1 case17_31 9 = true := gap17_31_9_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_9_2_pl : PLift (scanGap2 case17_31 9 = true) := ⟨by decide +kernel⟩
theorem gap17_31_9_2 : scanGap2 case17_31 9 = true := gap17_31_9_2_pl.down

theorem gap17_31_9 : scanGap case17_31 9 = true := powers_split gap17_31_9_1 gap17_31_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_13_1_pl : PLift (scanGap1 case17_31 13 = true) := ⟨by decide +kernel⟩
theorem gap17_31_13_1 : scanGap1 case17_31 13 = true := gap17_31_13_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_13_2_pl : PLift (scanGap2 case17_31 13 = true) := ⟨by decide +kernel⟩
theorem gap17_31_13_2 : scanGap2 case17_31 13 = true := gap17_31_13_2_pl.down

theorem gap17_31_13 : scanGap case17_31 13 = true := powers_split gap17_31_13_1 gap17_31_13_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_16_1_pl : PLift (scanGap1 case17_31 16 = true) := ⟨by decide +kernel⟩
theorem gap17_31_16_1 : scanGap1 case17_31 16 = true := gap17_31_16_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_16_2_pl : PLift (scanGap2 case17_31 16 = true) := ⟨by decide +kernel⟩
theorem gap17_31_16_2 : scanGap2 case17_31 16 = true := gap17_31_16_2_pl.down

theorem gap17_31_16 : scanGap case17_31 16 = true := powers_split gap17_31_16_1 gap17_31_16_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_23_1_pl : PLift (scanGap1 case17_31 23 = true) := ⟨by decide +kernel⟩
theorem gap17_31_23_1 : scanGap1 case17_31 23 = true := gap17_31_23_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_23_2_pl : PLift (scanGap2 case17_31 23 = true) := ⟨by decide +kernel⟩
theorem gap17_31_23_2 : scanGap2 case17_31 23 = true := gap17_31_23_2_pl.down

theorem gap17_31_23 : scanGap case17_31 23 = true := powers_split gap17_31_23_1 gap17_31_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_26_1_pl : PLift (scanGap1 case17_31 26 = true) := ⟨by decide +kernel⟩
theorem gap17_31_26_1 : scanGap1 case17_31 26 = true := gap17_31_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_26_2_pl : PLift (scanGap2 case17_31 26 = true) := ⟨by decide +kernel⟩
theorem gap17_31_26_2 : scanGap2 case17_31 26 = true := gap17_31_26_2_pl.down

theorem gap17_31_26 : scanGap case17_31 26 = true := powers_split gap17_31_26_1 gap17_31_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_odd_10_pl : PLift (testOdd (walkStepPred 30 10 121737 221184) 7 33 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_odd_10 : testOdd (walkStepPred 30 10 121737 221184) 7 33 = true := gap17_31_30_odd_10_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_odd_11_pl : PLift (testOdd (walkStepPred 30 10 121737 221184) 21 47 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_odd_11 : testOdd (walkStepPred 30 10 121737 221184) 21 47 = true := gap17_31_30_odd_11_pl.down

theorem gap17_31_30_comb_12 : testOdd (walkStepPred 30 10 121737 221184) 28 33 = true :=
  testOdd_split_eq (by decide) (by decide) gap17_31_30_odd_10 gap17_31_30_odd_11

theorem gap17_31_30_w11_9 : walk 30 11 (case17_31.q+2) 121737 221184 = true :=
  walk_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) gap17_31_30_comb_12

theorem gap17_31_30_L3h1_8 : (Nat.ble ((10^21-1)/case17_31.q+1) 121737 || (gapBody case17_31 30) 121737 221184) = true :=
  or_right_true (or_right_true gap17_31_30_w11_9)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L3h2_13_pl : PLift (powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 30) 29 121737 221184 6912 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L3h2_13 : powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 30) 29 121737 221184 6912 = true := gap17_31_30_L3h2_13_pl.down

theorem gap17_31_30_L3_7 : powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 30) 30 3927 6912 6912 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L3h1_8 gap17_31_30_L3h2_13

theorem gap17_31_30_L2h1_6 : (Nat.ble ((10^21-1)/case17_31.q+1) 3927 || (gapQ case17_31 30) 3927 6912) = true :=
  or_right_true gap17_31_30_L3_7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L2h2_14_pl : PLift (powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 30) 29 3927 6912 384 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L2h2_14 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 30) 29 3927 6912 384 = true := gap17_31_30_L2h2_14_pl.down

theorem gap17_31_30_L2_5 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 30) 30 231 384 384 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L2h1_6 gap17_31_30_L2h2_14

theorem gap17_31_30_L1h1_4 : (Nat.ble ((10^21-1)/case17_31.q+1) 231 || (gapP case17_31 30) 231 384) = true :=
  or_right_true gap17_31_30_L2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L1h2_15_pl : PLift (powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 30) 29 231 384 32 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L1h2_15 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 30) 29 231 384 32 = true := gap17_31_30_L1h2_15_pl.down

theorem gap17_31_30_L1_3 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 30) 30 21 32 32 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L1h1_4 gap17_31_30_L1h2_15

theorem gap17_31_30_L0h1_2 : (Nat.ble ((10^21-1)/case17_31.q+1) 21 || (gap11 case17_31 30) 21 32) = true :=
  or_right_true gap17_31_30_L1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L3h1_23_pl : PLift ((Nat.ble ((10^21-1)/case17_31.q+1) 852159 || (gapBody case17_31 30) 852159 1575936) = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L3h1_23 : (Nat.ble ((10^21-1)/case17_31.q+1) 852159 || (gapBody case17_31 30) 852159 1575936) = true := gap17_31_30_L3h1_23_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L3h2_24_pl : PLift (powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 30) 29 852159 1575936 49248 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L3h2_24 : powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 30) 29 852159 1575936 49248 = true := gap17_31_30_L3h2_24_pl.down

theorem gap17_31_30_L3_22 : powLoop case17_31.q ((10^21-1)/case17_31.q+1) (gapBody case17_31 30) 30 27489 49248 49248 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L3h1_23 gap17_31_30_L3h2_24

theorem gap17_31_30_L2h1_21 : (Nat.ble ((10^21-1)/case17_31.q+1) 27489 || (gapQ case17_31 30) 27489 49248) = true :=
  or_right_true gap17_31_30_L3_22

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L2h2_25_pl : PLift (powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 30) 29 27489 49248 2736 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L2h2_25 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 30) 29 27489 49248 2736 = true := gap17_31_30_L2h2_25_pl.down

theorem gap17_31_30_L2_20 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 30) 30 1617 2736 2736 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L2h1_21 gap17_31_30_L2h2_25

theorem gap17_31_30_L1h1_19 : (Nat.ble ((10^21-1)/case17_31.q+1) 1617 || (gapP case17_31 30) 1617 2736) = true :=
  or_right_true gap17_31_30_L2_20

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L1h2_26_pl : PLift (powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 30) 29 1617 2736 228 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L1h2_26 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 30) 29 1617 2736 228 = true := gap17_31_30_L1h2_26_pl.down

theorem gap17_31_30_L1_18 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 30) 30 147 228 228 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L1h1_19 gap17_31_30_L1h2_26

theorem gap17_31_30_L0h1_17 : (Nat.ble ((10^21-1)/case17_31.q+1) 147 || (gap11 case17_31 30) 147 228) = true :=
  or_right_true gap17_31_30_L1_18

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L2h1_32_pl : PLift ((Nat.ble ((10^21-1)/case17_31.q+1) 192423 || (gapQ case17_31 30) 192423 345600) = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L2h1_32 : (Nat.ble ((10^21-1)/case17_31.q+1) 192423 || (gapQ case17_31 30) 192423 345600) = true := gap17_31_30_L2h1_32_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L2h2_33_pl : PLift (powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 30) 29 192423 345600 19200 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L2h2_33 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 30) 29 192423 345600 19200 = true := gap17_31_30_L2h2_33_pl.down

theorem gap17_31_30_L2_31 : powLoop case17_31.p ((10^21-1)/case17_31.q+1) (gapQ case17_31 30) 30 11319 19200 19200 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L2h1_32 gap17_31_30_L2h2_33

theorem gap17_31_30_L1h1_30 : (Nat.ble ((10^21-1)/case17_31.q+1) 11319 || (gapP case17_31 30) 11319 19200) = true :=
  or_right_true gap17_31_30_L2_31

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L1h2_34_pl : PLift (powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 30) 29 11319 19200 1600 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L1h2_34 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 30) 29 11319 19200 1600 = true := gap17_31_30_L1h2_34_pl.down

theorem gap17_31_30_L1_29 : powLoop 11 ((10^21-1)/case17_31.q+1) (gapP case17_31 30) 30 1029 1600 1600 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L1h1_30 gap17_31_30_L1h2_34

theorem gap17_31_30_L0h1_28 : (Nat.ble ((10^21-1)/case17_31.q+1) 1029 || (gap11 case17_31 30) 1029 1600) = true :=
  or_right_true gap17_31_30_L1_29

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L0h1_36_pl : PLift ((Nat.ble ((10^21-1)/case17_31.q+1) 7203 || (gap11 case17_31 30) 7203 11204) = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L0h1_36 : (Nat.ble ((10^21-1)/case17_31.q+1) 7203 || (gap11 case17_31 30) 7203 11204) = true := gap17_31_30_L0h1_36_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_31_30_L0h2_37_pl : PLift (powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 30) 26 7203 11204 4 = true) := ⟨by decide +kernel⟩
theorem gap17_31_30_L0h2_37 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 30) 26 7203 11204 4 = true := gap17_31_30_L0h2_37_pl.down

theorem gap17_31_30_L0h2_35 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 30) 27 1029 1600 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L0h1_36 gap17_31_30_L0h2_37

theorem gap17_31_30_L0h2_27 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 30) 28 147 228 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L0h1_28 gap17_31_30_L0h2_35

theorem gap17_31_30_L0h2_16 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 30) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L0h1_17 gap17_31_30_L0h2_27

theorem gap17_31_30_top_1 : powLoop 7 ((10^21-1)/case17_31.q+1) (gap11 case17_31 30) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_31_30_L0h1_2 gap17_31_30_L0h2_16

theorem gap17_31_30 : scanGap case17_31 30 = true := gap17_31_30_top_1

theorem scan17_31 : ScanOK case17_31 := ⟨boot17_31, fun z hz => by
  simp only [case17_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_31_2
  · exact gap17_31_5
  · exact gap17_31_6
  · exact gap17_31_9
  · exact gap17_31_13
  · exact gap17_31_16
  · exact gap17_31_23
  · exact gap17_31_26
  · exact gap17_31_30
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed17_31, scan17_31⟩, by simp⟩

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

end OMA.ThreeSevenElevenNoThirteen

theorem omaChildProof0 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro b q h3le h5b h7b h11b h13b h17b hn19b hn23b hn29b h31b hb hq _hq3 hcop largest _n bound odd abundant primitive h3n many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeSevenElevenNoThirteen.filtered abundant (OMA.ThreeSevenElevenNoThirteen.represent OMA.ThreeSevenElevenNoThirteen.verified
    b q hb hq hcop largest h3le h5b h7b h11b h13b h17b hn19b hn23b hn29b h31b h3n bound odd abundant primitive card)

end

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3: v_3<=1, 5∤, 7∣, 11∣, 13∤, 17∤, 19∤, 23∣
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3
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
namespace OMA.ThreeSevenElevenNoThirteenChild1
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

theorem primeCoordinates_231 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h13 : ¬ 13 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: xs ∧
      ∀ x ∈ xs, 17 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have ht3 (p : ℕ) (hp' : p ∈ t3) : 17 ≤ p := by
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne13 : p ≠ 13 := fun h => h13 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hne15 : p ≠ 15 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := fun p hp' => (by decide : 11 ≤ 17).trans (ht3 p hp')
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

def step (z : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (!(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, q, m, s => step z (walk z k) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 13365 m && (Nat.ble (s+1152) (2*m) || Nat.ble (48 * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/C.q+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap 8 (C.q+2) m s) 29 (3*7) (4*7 + 4) 4

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s) 29 (3*7) (4*7 + 4) 4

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

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def gapQ (C : Case) (z m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.q+1) m s (gapBody C z)

def gapP (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/C.q+1) m s (gapQ C z)

def gap11 (C : Case) (z m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/C.q+1) m s (gapP C z)

def walkStepPred (z k m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (t+2))

theorem walk_from_testOdd {z k q m s count start : ℕ}
    (hhead : (!(Nat.beq ((s - z) % (2*m - s)) 0) || Nat.blt ((s - z) / (2*m - s)) q || Nat.ble (10^21) (m * ((s - z) / (2*m - s)))) = true)
    (hst : (if Nat.beq ((max q (s / (2*m - s) + 1)) % 2) 1 then max q (s / (2*m - s) + 1) else max q (s / (2*m - s) + 1) + 1) = start)
    (hcnt : ((ceiling m (s / (2*m - s) + 1 + 1) 12 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z k m s) count start = true) :
    walk z (k + 1) q m s = true := by
  have hr : testRange (max q (s / (2*m - s) + 1)) (ceiling m (s / (2*m - s) + 1 + 1) 12)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk step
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

theorem walk_sound {z k b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k b m s = true) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    simp only [walk,step,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.blt_eq,beq_false_iff] at ok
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
      rw [div] at ok
      omega
    | cons x xs =>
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
      exact ih child (by omega) (Nat.mul_pos mp (pow_pos tp _))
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
    (h : m<220000000000) : 13365 ≤ m ∧ (s+1152≤2*m ∨ 48 * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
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
def Case.base (C : Case) := 231*C.p*C.q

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
  lower : 17 ≤ C.p ∧ 19 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (17 ≤ C.p ∧ 19 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,C.p,C.q], bankOK ((L++D).take 12) C.base p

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
    (mem : p ∈ [7,11,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> nlinarith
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
    (hp : p.Prime) (size : 4*((a+10)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+10 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 10, z/p-(a+9)+i ∉ C.gaps := by
    by_cases h : z/p-(a+9) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+9-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+9-i≤a+9 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+10*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+9-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+9-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+9-i)=z/p-(a+9)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases h : 155 < p
  · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
  · exact reserve_at (a:=11) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz;omega)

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

def case17_37 : Case := ⟨17,37,[2, 5, 6, 9, 13, 16, 23, 26, 30, 67]⟩
def casesList := [case17_37]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 13365 ≤ m ∧ 48*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 13365 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 48 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    nlinarith only [slope',bad,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 48 * t ≤ 48 * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left 48 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2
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
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 11, 1 ≤ r ∧
    231*a*b*pMin c r < 10^21 ∧
    90*((a-1)*(b-1)*pDen c r) < 77*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 1 ≤ xs.length) (lu : xs.length < 11)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : 231*number ((p,i)::(q,j)::xs) < 10^21)
    (hi : 90*number ((p,i)::(q,j)::xs) < 77*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 231*(p^i*(q^j*number xs)) < 10^21 at cap
    have h1 : a*b*pMin c xs.length ≤ p^i*(q^j*number xs) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
        (Nat.mul_le_mul (ql.trans (Nat.le_self_pow jp.ne' q)) (pMin_le fit))
    have h2 : 231*a*b*pMin c xs.length = 231*(a*b*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 231 h1).trans_lt cap
  let ys := (p,i)::(q,j)::xs
  have low : (90:ℚ)/77 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 77]; exact hi : 90*number ys < divisorSum ys*77)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans
    (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (pDen_pos ac xs.length)
  have ub : (90:ℚ)/77 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (77:ℚ)] at ub
  exact_mod_cast ub

theorem chooseCase {p' q' : ℕ} (hcond : p' = 17) (hv_eq : q' = 37) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q :=
  ⟨case17_37, List.mem_cons_self, hcond, hv_eq⟩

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
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    n = 3 * 7^a7 * 11^a11 * number xs ∧
    0 < number xs ∧ 231 * number xs < 10^21 ∧ 90 * number xs < 77 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 3 * 7^a7 * 11^a11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons] at h
    change 3^1 * (7^a7 * (11^a11 * number xs)) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 1 * (powerSum 7 a7 * (powerSum 11 a11 * divisorSum xs)) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 1 = 4 by decide] at h
    linarith
  have abundant : 2 * (3 * 7^a7 * 11^a11 * number xs) <
      4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have cap : 231 * number xs < 10^21 := by
    have hle : 231 ≤ 3 * 7^a7 * 11^a11 := by nlinarith
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 90 * number xs < 77 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) ≤ (7 * 7^a7) * (11 * 11^a11) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 60)
    have h1 : 60 * (4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs) =
        4 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11)) * divisorSum xs := by ring
    have h2 : 4 * ((7 * 7^a7) * (11 * 11^a11)) * divisorSum xs =
        (4 * 7^a7 * 11^a11) * (77 * divisorSum xs) := by ring
    have h3' : 60 * (2 * (3 * 7^a7 * 11^a11 * number xs)) =
        (4 * 7^a7 * 11^a11) * (90 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 4 gprod)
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

theorem first_lift {C : Case} {a7 a11 i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j) :
    Scaled C (3*7^a7*11^a11*C.p^i*C.q^j) := by
  have bp : 0 < C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    pp (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _) _)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) (pow_pos pp.pos _)) sp
    qp (small_reserve hm qp (by simp)) (j-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  have eq : C.q^j = C.q*C.q^(j-1) := by rw [← pow_succ', show j-1+1=j by omega]
  rw [e7, e11, ep, eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {a7 a11 i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j)
    (lt : 3*7^a7*11^a11*C.p^i*C.q^j*C.q < 10^21) :
    let m := 3*7^a7*11^a11*C.p^i*C.q^j
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i*powerSum C.q j
    bootstrap 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 (C.q+2) m s = true := by
  obtain ⟨pl, ql⟩ := hm.lower
  have cap : (10^21-1)/C.q+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) C.q; omega
  have small : 3*7^a7*11^a11*C.p^i*C.q^j < (10^21-1)/C.q+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < C.q)).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have pp : 0 < C.p^i := by positivity
  have pq : 0 < C.q^j := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 pp) pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) b₀
  have b₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq).trans_lt small) b₁
  have b₃ := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small b₂
  refine ⟨b₃, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 pp) pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) g₀
  have g₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq).trans_lt small) g₁
  have x := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small g₂
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (3*7^a7*11^a11*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3*7^a7*11^a11*C.p^i*C.q^j
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl, ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h₃ := h.extend (j:=1) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have hp := h₁₁.extend (j:=i) (by omega : 11+2 ≤ C.p) pp
    have hq := hp.extend (j:=j) pq qp
    simpa only [one_mul, pow_one, show powerSum 3 1 = 4 by decide] using hq
  have cap : m*C.q < 10^21 := by
    have lb := fit.1
    have pc : C.q ≤ number ((t,e)::xs) :=
      (by omega : C.q ≤ t).trans ((Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 ip jp cap
  have init := first_lift hm pp qp h7 h11 ip jp
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have vp : 17 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have vq : 19 ≤ C.q^j := ql.trans (Nat.le_self_pow jp.ne' _)
    have h : 74613 ≤ m := by
      dsimp only [m]
      calc 74613 = 3 * 7 * 11 * 17 * 19 := by decide
        _ ≤ 3 * 7^a7 * 11^a11 * C.p^i * C.q^j := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit (by simp only [List.length_cons]; omega) enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 4*7 ≤ 4*powerSum 7 a7 := Nat.mul_le_mul_left 4 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 4*7*11 ≤ 4*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 : 4*7*11*17 ≤ 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i :=
      Nat.mul_le_mul p2 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p4 := Nat.le_mul_of_pos_right (4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i) (sPos qp.pos j)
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
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep (by omega) lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p v t i j e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(p,i)::(v,j)::(t,e)::xs)
    (fit : TailFits 17 ((p,i)::(v,j)::(t,e)::xs)) (hcond : p = 17) (hv_eq : v = 37) (rep : LastSingle ((t,e)::xs)) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 coords
  have lu : xs.length+1 < 11 := by
    by_contra! bad
    have ub := pMin_le fit
    have ld : 13 ≤ ((p,i)::(v,j)::(t,e)::xs).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 17) ld).trans ub
    have h231 := Nat.mul_le_mul_left 231 h
    have hbig : 10^21 ≤ 231 * pMin 17 13 := by decide +kernel
    omega
  obtain ⟨pl, _, pp, _, ip, pq, _, vp, _, jp, tl⟩ := fit
  have poss : ∀ a' b' c' : ℕ, 1 < a' → 1 < b' → 1 < c' → a' ≤ p → b' ≤ v → c' ≤ v+2 → possiblePair a' b' c' := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp vp ip jp (by simp) lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1, tl.2⟩
  have _ := poss
  obtain ⟨C, mem, rfl, rfl⟩ := chooseCase hcond hv_eq
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 3*7^(n.factorization 7)*11^(n.factorization 11)*C.p^i*C.q^j*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp vp pq h7 h11 ip jp tl rep (by omega) zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3le : b.factorization 3 ≤ 1) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (h13b : ¬ 13 ∣ b) (h17b : 17 ∣ b) (hn19b : ¬ 19 ∣ b) (hn23b : ¬ 23 ∣ b) (hn29b : ¬ 29 ∣ b) (hn31b : ¬ 31 ∣ b) (h37b : 37 ∣ b) 
    (h3n : 3 ∣ b*q)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (many : 4 < (b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  revert h37b
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩
  have hq11 : 11 < q := largest 11 h11mem
  have h3b : 3 ∣ b := by
    rcases Nat.prime_three.dvd_mul.mp h3n with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have h3eq_b : b.factorization 3 = 1 := by
    have := (Nat.prime_three.dvd_iff_one_le_factorization bp).mp h3b; omega
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; linarith
  have hq_ne13 : q ≠ 13 := by
    intro h; subst h
    have hsub : n.primeFactors ⊆ {3, 7, 11, 13} := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with hpb | hpq
      · have hlt := largest p (Nat.mem_primeFactors.mpr ⟨hpr, hpb, bp⟩)
        obtain ⟨k, hk⟩ := odd.of_dvd_nat hdvd
        have hne5 : p ≠ 5 := fun h => h5b (h ▸ hpb)
        have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
        have := hpr.one_lt
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp hpq
        simp [this]
    have hle := Finset.card_le_card hsub
    dsimp only [n] at hle
    have h4c : ({3, 7, 11, 13} : Finset ℕ).card ≤ 4 := by decide
    omega
  have h13n : ¬ 13 ∣ n := by
    intro h
    rcases (show Nat.Prime 13 by decide).dvd_mul.mp h with h13 | h13q
    · exact h13b h13
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h13q; exact hq_ne13 this.symm
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  obtain ⟨xs, coords, h17⟩ := primeCoordinates_231 odd h3n h5n h7n h11n h13n
  have h3eq' : n.factorization 3 = 1 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq_b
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
        (hq.dvd_iff_one_le_factorization np.ne').mpr factorQ.ge, np.ne'⟩, rfl⟩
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
  have tail : TailFits 17 xs := tailFits_of_sorted (by decide) h17 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  obtain ⟨_, _, _, high, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos coords
  have len : 2 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons, List.length_cons, List.length_cons] at h
    dsimp only [n] at h
    omega
  cases xs with
  | nil => simp at len
  | cons x1 xs1 =>
    obtain ⟨p, i⟩ := x1
    cases xs1 with
    | nil => simp at len
    | cons x2 xs2 =>
      obtain ⟨v, j⟩ := x2
      cases xs2 with
      | nil =>
        exfalso
        obtain ⟨hp17, _, ppr, _, _, hvp, _, vpr, _, _, _⟩ := tail
        have hlim1 := powerSum_lt_lim p i ppr.one_lt
        have hlim2 := powerSum_lt_lim v j vpr.one_lt
        have h1 : 16 * powerSum p i < 17 * p^i := Nat.lt_of_mul_lt_mul_left (a := p - 1) (by
          have hp1 : 16 * p ≤ 17 * (p - 1) := by omega
          calc (p - 1) * (16 * powerSum p i) = 16 * ((p - 1) * powerSum p i) := by ring
            _ < 16 * (p * p^i) := Nat.mul_lt_mul_of_pos_left hlim1 (by decide)
            _ = (16 * p) * p^i := by ring
            _ ≤ (17 * (p - 1)) * p^i := Nat.mul_le_mul_right _ hp1
            _ = (p - 1) * (17 * p^i) := by ring)
        have h2 : 18 * powerSum v j < 19 * v^j := Nat.lt_of_mul_lt_mul_left (a := v - 1) (by
          have hv1 : 18 * v ≤ 19 * (v - 1) := by omega
          calc (v - 1) * (18 * powerSum v j) = 18 * ((v - 1) * powerSum v j) := by ring
            _ < 18 * (v * v^j) := Nat.mul_lt_mul_of_pos_left hlim2 (by decide)
            _ = (18 * v) * v^j := by ring
            _ ≤ (19 * (v - 1)) * v^j := Nat.mul_le_mul_right _ hv1
            _ = (v - 1) * (19 * v^j) := by ring)
        change 90 * (p^i * (v^j * 1)) < 77 * (powerSum p i * (powerSum v j * 1)) at high
        simp only [mul_one] at high
        have h12 : (16 * powerSum p i) * (18 * powerSum v j) < (17 * p^i) * (19 * v^j) :=
          Nat.mul_lt_mul'' h1 h2
        have h12' : 288 * (powerSum p i * powerSum v j) < 323 * (p^i * v^j) := by
          convert h12 using 1 <;> ring
        omega
      | cons x3 xs3 =>
        obtain ⟨t, e⟩ := x3
        have hp_eq : p = 17 := by
          have h17n : 17 ∣ n := dvd_mul_of_dvd_left h17b _
          have h17mem : (17, n.factorization 17) ∈ (p, i) :: (v, j) :: (t, e) :: xs3 := by
            have h : (17, n.factorization 17) ∈ primeCoordinates n :=
              mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h17n, np.ne'⟩, rfl⟩
            rw [coords] at h
            rcases List.mem_cons.mp h with h | h
            · exact absurd (congrArg Prod.fst h) (by simp)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd (congrArg Prod.fst h) (by simp)
              · rcases List.mem_cons.mp h with h | h
                · exact absurd (congrArg Prod.fst h) (by simp)
                · exact h
          rcases List.mem_cons.mp h17mem with h | h
          · exact (congrArg Prod.fst h).symm
          · have hp17 : 17 ≤ p := tail.1
            have hlt : p < 17 := (List.pairwise_cons.mp sorted).1 _ h
            clear h7b h11b h17b h3n; omega
        have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
        have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; linarith
        have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) List.mem_cons_self
        have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hvb : v ∣ b := by
          have hvmem : (v, j) ∈ primeCoordinates n := by
            rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hvn : v ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hvmem).1
          rcases hvpr.dvd_mul.mp hvn with h | h
          · exact h
          · have := (Nat.prime_dvd_prime_iff_eq hvpr hq).mp h; linarith
        have hv_ne19 : v ≠ 19 := fun h => hn19b (h ▸ hvb)
        have hv_ne23 : v ≠ 23 := fun h => hn23b (h ▸ hvb)
        have hv_ne29 : v ≠ 29 := fun h => hn29b (h ▸ hvb)
        have hv_ne31 : v ≠ 31 := fun h => hn31b (h ▸ hvb)
        intro h37b
        have hv_eq : v = 37 := by
          have hvn : 37 ∣ n := dvd_mul_of_dvd_left h37b _
          have hvmem : (37, n.factorization 37) ∈ (v, j) :: (t, e) :: xs3 := by
            have h : (37, n.factorization 37) ∈ primeCoordinates n :=
              mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hvn, np.ne'⟩, rfl⟩
            rw [coords] at h
            rcases List.mem_cons.mp h with h | h
            · exact absurd (congrArg Prod.fst h) (by simp)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd (congrArg Prod.fst h) (by simp)
              · rcases List.mem_cons.mp h with h | h
                · exact absurd (congrArg Prod.fst h) (by simp)
                · rcases List.mem_cons.mp h with h | h
                  · have := congrArg Prod.fst h; change 37 = p at this; linarith
                  · exact h
          rcases List.mem_cons.mp hvmem with h | h
          · exact (congrArg Prod.fst h).symm
          · have hlt : v < 37 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
            have : v ≠ 18 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 20 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 21 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 22 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 24 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 25 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 26 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 27 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 28 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 30 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 32 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 33 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 34 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 35 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 36 := fun h => by subst h; exact absurd hvpr (by decide)
            clear h7b h11b h17b h37b h3n; omega
        exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos bound odd abundant primitive coords tail hp_eq hv_eq single

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_37_pl : PLift (Seeded case17_37) := ⟨
  start (g:=67) (k:=190) (n:=48099) (last:=77)
    (L:=[1, 3, 7, 11, 17, 21, 33, 37, 51, 77]) (D:=[111, 119, 187, 231, 259, 357, 407, 561, 629, 777, 1221, 1309, 1887, 2849, 3927, 4403, 6919, 8547, 13209]) (by decide +kernel)⟩
theorem seed17_37 : Seeded case17_37 := seed17_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_37_1_pl : PLift (scanBoot1 case17_37 = true) := ⟨by decide +kernel⟩
theorem boot17_37_1 : scanBoot1 case17_37 = true := boot17_37_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_37_2_pl : PLift (scanBoot2 case17_37 = true) := ⟨by decide +kernel⟩
theorem boot17_37_2 : scanBoot2 case17_37 = true := boot17_37_2_pl.down

theorem boot17_37 : scanBoot case17_37 = true := powers_split boot17_37_1 boot17_37_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_2_1_pl : PLift (scanGap1 case17_37 2 = true) := ⟨by decide +kernel⟩
theorem gap17_37_2_1 : scanGap1 case17_37 2 = true := gap17_37_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_2_2_pl : PLift (scanGap2 case17_37 2 = true) := ⟨by decide +kernel⟩
theorem gap17_37_2_2 : scanGap2 case17_37 2 = true := gap17_37_2_2_pl.down

theorem gap17_37_2 : scanGap case17_37 2 = true := powers_split gap17_37_2_1 gap17_37_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_5_1_pl : PLift (scanGap1 case17_37 5 = true) := ⟨by decide +kernel⟩
theorem gap17_37_5_1 : scanGap1 case17_37 5 = true := gap17_37_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_5_2_pl : PLift (scanGap2 case17_37 5 = true) := ⟨by decide +kernel⟩
theorem gap17_37_5_2 : scanGap2 case17_37 5 = true := gap17_37_5_2_pl.down

theorem gap17_37_5 : scanGap case17_37 5 = true := powers_split gap17_37_5_1 gap17_37_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_6_L2h1_6_pl : PLift ((Nat.ble ((10^21-1)/case17_37.q+1) 3927 || (gapQ case17_37 6) 3927 6912) = true) := ⟨by decide +kernel⟩
theorem gap17_37_6_L2h1_6 : (Nat.ble ((10^21-1)/case17_37.q+1) 3927 || (gapQ case17_37 6) 3927 6912) = true := gap17_37_6_L2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_6_L2h2_7_pl : PLift (powLoop case17_37.p ((10^21-1)/case17_37.q+1) (gapQ case17_37 6) 29 3927 6912 384 = true) := ⟨by decide +kernel⟩
theorem gap17_37_6_L2h2_7 : powLoop case17_37.p ((10^21-1)/case17_37.q+1) (gapQ case17_37 6) 29 3927 6912 384 = true := gap17_37_6_L2h2_7_pl.down

theorem gap17_37_6_L2_5 : powLoop case17_37.p ((10^21-1)/case17_37.q+1) (gapQ case17_37 6) 30 231 384 384 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_6_L2h1_6 gap17_37_6_L2h2_7

theorem gap17_37_6_L1h1_4 : (Nat.ble ((10^21-1)/case17_37.q+1) 231 || (gapP case17_37 6) 231 384) = true :=
  or_right_true gap17_37_6_L2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_6_L1h2_8_pl : PLift (powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 6) 29 231 384 32 = true) := ⟨by decide +kernel⟩
theorem gap17_37_6_L1h2_8 : powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 6) 29 231 384 32 = true := gap17_37_6_L1h2_8_pl.down

theorem gap17_37_6_L1_3 : powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 6) 30 21 32 32 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_6_L1h1_4 gap17_37_6_L1h2_8

theorem gap17_37_6_L0h1_2 : (Nat.ble ((10^21-1)/case17_37.q+1) 21 || (gap11 case17_37 6) 21 32) = true :=
  or_right_true gap17_37_6_L1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_6_L1h1_12_pl : PLift ((Nat.ble ((10^21-1)/case17_37.q+1) 1617 || (gapP case17_37 6) 1617 2736) = true) := ⟨by decide +kernel⟩
theorem gap17_37_6_L1h1_12 : (Nat.ble ((10^21-1)/case17_37.q+1) 1617 || (gapP case17_37 6) 1617 2736) = true := gap17_37_6_L1h1_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_6_L1h2_13_pl : PLift (powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 6) 29 1617 2736 228 = true) := ⟨by decide +kernel⟩
theorem gap17_37_6_L1h2_13 : powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 6) 29 1617 2736 228 = true := gap17_37_6_L1h2_13_pl.down

theorem gap17_37_6_L1_11 : powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 6) 30 147 228 228 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_6_L1h1_12 gap17_37_6_L1h2_13

theorem gap17_37_6_L0h1_10 : (Nat.ble ((10^21-1)/case17_37.q+1) 147 || (gap11 case17_37 6) 147 228) = true :=
  or_right_true gap17_37_6_L1_11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_6_L0h1_15_pl : PLift ((Nat.ble ((10^21-1)/case17_37.q+1) 1029 || (gap11 case17_37 6) 1029 1600) = true) := ⟨by decide +kernel⟩
theorem gap17_37_6_L0h1_15 : (Nat.ble ((10^21-1)/case17_37.q+1) 1029 || (gap11 case17_37 6) 1029 1600) = true := gap17_37_6_L0h1_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_6_L0h2_16_pl : PLift (powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 6) 27 1029 1600 4 = true) := ⟨by decide +kernel⟩
theorem gap17_37_6_L0h2_16 : powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 6) 27 1029 1600 4 = true := gap17_37_6_L0h2_16_pl.down

theorem gap17_37_6_L0h2_14 : powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 6) 28 147 228 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_6_L0h1_15 gap17_37_6_L0h2_16

theorem gap17_37_6_L0h2_9 : powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 6) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_6_L0h1_10 gap17_37_6_L0h2_14

theorem gap17_37_6_top_1 : powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 6) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_6_L0h1_2 gap17_37_6_L0h2_9

theorem gap17_37_6 : scanGap case17_37 6 = true := gap17_37_6_top_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_9_1_pl : PLift (scanGap1 case17_37 9 = true) := ⟨by decide +kernel⟩
theorem gap17_37_9_1 : scanGap1 case17_37 9 = true := gap17_37_9_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_9_2_pl : PLift (scanGap2 case17_37 9 = true) := ⟨by decide +kernel⟩
theorem gap17_37_9_2 : scanGap2 case17_37 9 = true := gap17_37_9_2_pl.down

theorem gap17_37_9 : scanGap case17_37 9 = true := powers_split gap17_37_9_1 gap17_37_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_13_1_pl : PLift (scanGap1 case17_37 13 = true) := ⟨by decide +kernel⟩
theorem gap17_37_13_1 : scanGap1 case17_37 13 = true := gap17_37_13_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_13_2_pl : PLift (scanGap2 case17_37 13 = true) := ⟨by decide +kernel⟩
theorem gap17_37_13_2 : scanGap2 case17_37 13 = true := gap17_37_13_2_pl.down

theorem gap17_37_13 : scanGap case17_37 13 = true := powers_split gap17_37_13_1 gap17_37_13_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_16_1_pl : PLift (scanGap1 case17_37 16 = true) := ⟨by decide +kernel⟩
theorem gap17_37_16_1 : scanGap1 case17_37 16 = true := gap17_37_16_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_16_2_pl : PLift (scanGap2 case17_37 16 = true) := ⟨by decide +kernel⟩
theorem gap17_37_16_2 : scanGap2 case17_37 16 = true := gap17_37_16_2_pl.down

theorem gap17_37_16 : scanGap case17_37 16 = true := powers_split gap17_37_16_1 gap17_37_16_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_23_1_pl : PLift (scanGap1 case17_37 23 = true) := ⟨by decide +kernel⟩
theorem gap17_37_23_1 : scanGap1 case17_37 23 = true := gap17_37_23_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_23_2_pl : PLift (scanGap2 case17_37 23 = true) := ⟨by decide +kernel⟩
theorem gap17_37_23_2 : scanGap2 case17_37 23 = true := gap17_37_23_2_pl.down

theorem gap17_37_23 : scanGap case17_37 23 = true := powers_split gap17_37_23_1 gap17_37_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_26_1_pl : PLift (scanGap1 case17_37 26 = true) := ⟨by decide +kernel⟩
theorem gap17_37_26_1 : scanGap1 case17_37 26 = true := gap17_37_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_26_2_pl : PLift (scanGap2 case17_37 26 = true) := ⟨by decide +kernel⟩
theorem gap17_37_26_2 : scanGap2 case17_37 26 = true := gap17_37_26_2_pl.down

theorem gap17_37_26 : scanGap case17_37 26 = true := powers_split gap17_37_26_1 gap17_37_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_30_L2h1_6_pl : PLift ((Nat.ble ((10^21-1)/case17_37.q+1) 3927 || (gapQ case17_37 30) 3927 6912) = true) := ⟨by decide +kernel⟩
theorem gap17_37_30_L2h1_6 : (Nat.ble ((10^21-1)/case17_37.q+1) 3927 || (gapQ case17_37 30) 3927 6912) = true := gap17_37_30_L2h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_30_L2h2_7_pl : PLift (powLoop case17_37.p ((10^21-1)/case17_37.q+1) (gapQ case17_37 30) 29 3927 6912 384 = true) := ⟨by decide +kernel⟩
theorem gap17_37_30_L2h2_7 : powLoop case17_37.p ((10^21-1)/case17_37.q+1) (gapQ case17_37 30) 29 3927 6912 384 = true := gap17_37_30_L2h2_7_pl.down

theorem gap17_37_30_L2_5 : powLoop case17_37.p ((10^21-1)/case17_37.q+1) (gapQ case17_37 30) 30 231 384 384 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_30_L2h1_6 gap17_37_30_L2h2_7

theorem gap17_37_30_L1h1_4 : (Nat.ble ((10^21-1)/case17_37.q+1) 231 || (gapP case17_37 30) 231 384) = true :=
  or_right_true gap17_37_30_L2_5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_30_L1h2_8_pl : PLift (powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 30) 29 231 384 32 = true) := ⟨by decide +kernel⟩
theorem gap17_37_30_L1h2_8 : powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 30) 29 231 384 32 = true := gap17_37_30_L1h2_8_pl.down

theorem gap17_37_30_L1_3 : powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 30) 30 21 32 32 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_30_L1h1_4 gap17_37_30_L1h2_8

theorem gap17_37_30_L0h1_2 : (Nat.ble ((10^21-1)/case17_37.q+1) 21 || (gap11 case17_37 30) 21 32) = true :=
  or_right_true gap17_37_30_L1_3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_30_L1h1_12_pl : PLift ((Nat.ble ((10^21-1)/case17_37.q+1) 1617 || (gapP case17_37 30) 1617 2736) = true) := ⟨by decide +kernel⟩
theorem gap17_37_30_L1h1_12 : (Nat.ble ((10^21-1)/case17_37.q+1) 1617 || (gapP case17_37 30) 1617 2736) = true := gap17_37_30_L1h1_12_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_30_L1h2_13_pl : PLift (powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 30) 29 1617 2736 228 = true) := ⟨by decide +kernel⟩
theorem gap17_37_30_L1h2_13 : powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 30) 29 1617 2736 228 = true := gap17_37_30_L1h2_13_pl.down

theorem gap17_37_30_L1_11 : powLoop 11 ((10^21-1)/case17_37.q+1) (gapP case17_37 30) 30 147 228 228 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_30_L1h1_12 gap17_37_30_L1h2_13

theorem gap17_37_30_L0h1_10 : (Nat.ble ((10^21-1)/case17_37.q+1) 147 || (gap11 case17_37 30) 147 228) = true :=
  or_right_true gap17_37_30_L1_11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_30_L0h1_15_pl : PLift ((Nat.ble ((10^21-1)/case17_37.q+1) 1029 || (gap11 case17_37 30) 1029 1600) = true) := ⟨by decide +kernel⟩
theorem gap17_37_30_L0h1_15 : (Nat.ble ((10^21-1)/case17_37.q+1) 1029 || (gap11 case17_37 30) 1029 1600) = true := gap17_37_30_L0h1_15_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_30_L0h2_16_pl : PLift (powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 30) 27 1029 1600 4 = true) := ⟨by decide +kernel⟩
theorem gap17_37_30_L0h2_16 : powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 30) 27 1029 1600 4 = true := gap17_37_30_L0h2_16_pl.down

theorem gap17_37_30_L0h2_14 : powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 30) 28 147 228 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_30_L0h1_15 gap17_37_30_L0h2_16

theorem gap17_37_30_L0h2_9 : powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 30) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_30_L0h1_10 gap17_37_30_L0h2_14

theorem gap17_37_30_top_1 : powLoop 7 ((10^21-1)/case17_37.q+1) (gap11 case17_37 30) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_37_30_L0h1_2 gap17_37_30_L0h2_9

theorem gap17_37_30 : scanGap case17_37 30 = true := gap17_37_30_top_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_67_1_pl : PLift (scanGap1 case17_37 67 = true) := ⟨by decide +kernel⟩
theorem gap17_37_67_1 : scanGap1 case17_37 67 = true := gap17_37_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_37_67_2_pl : PLift (scanGap2 case17_37 67 = true) := ⟨by decide +kernel⟩
theorem gap17_37_67_2 : scanGap2 case17_37 67 = true := gap17_37_67_2_pl.down

theorem gap17_37_67 : scanGap case17_37 67 = true := powers_split gap17_37_67_1 gap17_37_67_2

theorem scan17_37 : ScanOK case17_37 := ⟨boot17_37, fun z hz => by
  simp only [case17_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_37_2
  · exact gap17_37_5
  · exact gap17_37_6
  · exact gap17_37_9
  · exact gap17_37_13
  · exact gap17_37_16
  · exact gap17_37_23
  · exact gap17_37_26
  · exact gap17_37_30
  · exact gap17_37_67
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed17_37, scan17_37⟩, by simp⟩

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

end OMA.ThreeSevenElevenNoThirteenChild1

theorem omaChildProof1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro b q h3le h5b h7b h11b h13b h17b hn19b hn23b hn29b hn31b h37b hb hq _hq3 hcop largest _n bound odd abundant primitive h3n many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeSevenElevenNoThirteenChild1.filtered abundant (OMA.ThreeSevenElevenNoThirteenChild1.represent OMA.ThreeSevenElevenNoThirteenChild1.verified
    b q hb hq hcop largest h3le h5b h7b h11b h13b h17b hn19b hn23b hn29b hn31b h37b h3n bound odd abundant primitive card)

end

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3: v_3<=1, 5∤, 7∣, 11∣, 13∤, 17∤, 19∤, 23∣
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3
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
namespace OMA.ThreeSevenElevenNoThirteenChild2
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

theorem primeCoordinates_231 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h13 : ¬ 13 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: xs ∧
      ∀ x ∈ xs, 17 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have ht3 (p : ℕ) (hp' : p ∈ t3) : 17 ≤ p := by
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne13 : p ≠ 13 := fun h => h13 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hne15 : p ≠ 15 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := fun p hp' => (by decide : 11 ≤ 17).trans (ht3 p hp')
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

def step (z : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (!(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, q, m, s => step z (walk z k) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 13365 m && (Nat.ble (s+1152) (2*m) || Nat.ble (48 * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/C.q+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap 8 (C.q+2) m s) 29 (3*7) (4*7 + 4) 4

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s) 29 (3*7) (4*7 + 4) 4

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

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def gapQ (C : Case) (z m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.q+1) m s (gapBody C z)

def gapP (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/C.q+1) m s (gapQ C z)

def gap11 (C : Case) (z m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/C.q+1) m s (gapP C z)

def walkStepPred (z k m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (t+2))

theorem walk_from_testOdd {z k q m s count start : ℕ}
    (hhead : (!(Nat.beq ((s - z) % (2*m - s)) 0) || Nat.blt ((s - z) / (2*m - s)) q || Nat.ble (10^21) (m * ((s - z) / (2*m - s)))) = true)
    (hst : (if Nat.beq ((max q (s / (2*m - s) + 1)) % 2) 1 then max q (s / (2*m - s) + 1) else max q (s / (2*m - s) + 1) + 1) = start)
    (hcnt : ((ceiling m (s / (2*m - s) + 1 + 1) 12 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z k m s) count start = true) :
    walk z (k + 1) q m s = true := by
  have hr : testRange (max q (s / (2*m - s) + 1)) (ceiling m (s / (2*m - s) + 1 + 1) 12)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk step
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

theorem walk_sound {z k b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k b m s = true) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    simp only [walk,step,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.blt_eq,beq_false_iff] at ok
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
      rw [div] at ok
      omega
    | cons x xs =>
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
      exact ih child (by omega) (Nat.mul_pos mp (pow_pos tp _))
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
    (h : m<220000000000) : 13365 ≤ m ∧ (s+1152≤2*m ∨ 48 * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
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
def Case.base (C : Case) := 231*C.p*C.q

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
  lower : 17 ≤ C.p ∧ 19 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (17 ≤ C.p ∧ 19 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,C.p,C.q], bankOK ((L++D).take 12) C.base p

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
    (mem : p ∈ [7,11,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> nlinarith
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
    (hp : p.Prime) (size : 4*((a+10)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+10 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 10, z/p-(a+9)+i ∉ C.gaps := by
    by_cases h : z/p-(a+9) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+9-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+9-i≤a+9 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+10*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+9-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+9-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+9-i)=z/p-(a+9)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases h : 155 < p
  · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
  · exact reserve_at (a:=11) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz;omega)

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

def case17_41 : Case := ⟨17,41,[2, 5, 6, 9, 13, 16, 23, 26, 30, 67]⟩
def casesList := [case17_41]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 13365 ≤ m ∧ 48*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 13365 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 48 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    nlinarith only [slope',bad,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 48 * t ≤ 48 * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left 48 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2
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
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 11, 1 ≤ r ∧
    231*a*b*pMin c r < 10^21 ∧
    90*((a-1)*(b-1)*pDen c r) < 77*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 1 ≤ xs.length) (lu : xs.length < 11)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : 231*number ((p,i)::(q,j)::xs) < 10^21)
    (hi : 90*number ((p,i)::(q,j)::xs) < 77*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 231*(p^i*(q^j*number xs)) < 10^21 at cap
    have h1 : a*b*pMin c xs.length ≤ p^i*(q^j*number xs) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
        (Nat.mul_le_mul (ql.trans (Nat.le_self_pow jp.ne' q)) (pMin_le fit))
    have h2 : 231*a*b*pMin c xs.length = 231*(a*b*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 231 h1).trans_lt cap
  let ys := (p,i)::(q,j)::xs
  have low : (90:ℚ)/77 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 77]; exact hi : 90*number ys < divisorSum ys*77)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans
    (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (pDen_pos ac xs.length)
  have ub : (90:ℚ)/77 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (77:ℚ)] at ub
  exact_mod_cast ub

theorem chooseCase {p' q' : ℕ} (hcond : p' = 17) (hv_eq : q' = 41) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q :=
  ⟨case17_41, List.mem_cons_self, hcond, hv_eq⟩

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
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    n = 3 * 7^a7 * 11^a11 * number xs ∧
    0 < number xs ∧ 231 * number xs < 10^21 ∧ 90 * number xs < 77 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 3 * 7^a7 * 11^a11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons] at h
    change 3^1 * (7^a7 * (11^a11 * number xs)) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 1 * (powerSum 7 a7 * (powerSum 11 a11 * divisorSum xs)) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 1 = 4 by decide] at h
    linarith
  have abundant : 2 * (3 * 7^a7 * 11^a11 * number xs) <
      4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have cap : 231 * number xs < 10^21 := by
    have hle : 231 ≤ 3 * 7^a7 * 11^a11 := by nlinarith
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 90 * number xs < 77 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) ≤ (7 * 7^a7) * (11 * 11^a11) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 60)
    have h1 : 60 * (4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs) =
        4 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11)) * divisorSum xs := by ring
    have h2 : 4 * ((7 * 7^a7) * (11 * 11^a11)) * divisorSum xs =
        (4 * 7^a7 * 11^a11) * (77 * divisorSum xs) := by ring
    have h3' : 60 * (2 * (3 * 7^a7 * 11^a11 * number xs)) =
        (4 * 7^a7 * 11^a11) * (90 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 4 gprod)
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

theorem first_lift {C : Case} {a7 a11 i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j) :
    Scaled C (3*7^a7*11^a11*C.p^i*C.q^j) := by
  have bp : 0 < C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    pp (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _) _)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) (pow_pos pp.pos _)) sp
    qp (small_reserve hm qp (by simp)) (j-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  have eq : C.q^j = C.q*C.q^(j-1) := by rw [← pow_succ', show j-1+1=j by omega]
  rw [e7, e11, ep, eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {a7 a11 i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j)
    (lt : 3*7^a7*11^a11*C.p^i*C.q^j*C.q < 10^21) :
    let m := 3*7^a7*11^a11*C.p^i*C.q^j
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i*powerSum C.q j
    bootstrap 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 (C.q+2) m s = true := by
  obtain ⟨pl, ql⟩ := hm.lower
  have cap : (10^21-1)/C.q+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) C.q; omega
  have small : 3*7^a7*11^a11*C.p^i*C.q^j < (10^21-1)/C.q+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < C.q)).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have pp : 0 < C.p^i := by positivity
  have pq : 0 < C.q^j := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 pp) pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) b₀
  have b₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq).trans_lt small) b₁
  have b₃ := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small b₂
  refine ⟨b₃, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 pp) pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) g₀
  have g₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq).trans_lt small) g₁
  have x := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small g₂
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (3*7^a7*11^a11*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3*7^a7*11^a11*C.p^i*C.q^j
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl, ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h₃ := h.extend (j:=1) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have hp := h₁₁.extend (j:=i) (by omega : 11+2 ≤ C.p) pp
    have hq := hp.extend (j:=j) pq qp
    simpa only [one_mul, pow_one, show powerSum 3 1 = 4 by decide] using hq
  have cap : m*C.q < 10^21 := by
    have lb := fit.1
    have pc : C.q ≤ number ((t,e)::xs) :=
      (by omega : C.q ≤ t).trans ((Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 ip jp cap
  have init := first_lift hm pp qp h7 h11 ip jp
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have vp : 17 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have vq : 19 ≤ C.q^j := ql.trans (Nat.le_self_pow jp.ne' _)
    have h : 74613 ≤ m := by
      dsimp only [m]
      calc 74613 = 3 * 7 * 11 * 17 * 19 := by decide
        _ ≤ 3 * 7^a7 * 11^a11 * C.p^i * C.q^j := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit (by simp only [List.length_cons]; omega) enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 4*7 ≤ 4*powerSum 7 a7 := Nat.mul_le_mul_left 4 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 4*7*11 ≤ 4*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 : 4*7*11*17 ≤ 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i :=
      Nat.mul_le_mul p2 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p4 := Nat.le_mul_of_pos_right (4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i) (sPos qp.pos j)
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
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep (by omega) lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p v t i j e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(p,i)::(v,j)::(t,e)::xs)
    (fit : TailFits 17 ((p,i)::(v,j)::(t,e)::xs)) (hcond : p = 17) (hv_eq : v = 41) (rep : LastSingle ((t,e)::xs)) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 coords
  have lu : xs.length+1 < 11 := by
    by_contra! bad
    have ub := pMin_le fit
    have ld : 13 ≤ ((p,i)::(v,j)::(t,e)::xs).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 17) ld).trans ub
    have h231 := Nat.mul_le_mul_left 231 h
    have hbig : 10^21 ≤ 231 * pMin 17 13 := by decide +kernel
    omega
  obtain ⟨pl, _, pp, _, ip, pq, _, vp, _, jp, tl⟩ := fit
  have poss : ∀ a' b' c' : ℕ, 1 < a' → 1 < b' → 1 < c' → a' ≤ p → b' ≤ v → c' ≤ v+2 → possiblePair a' b' c' := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp vp ip jp (by simp) lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1, tl.2⟩
  have _ := poss
  obtain ⟨C, mem, rfl, rfl⟩ := chooseCase hcond hv_eq
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 3*7^(n.factorization 7)*11^(n.factorization 11)*C.p^i*C.q^j*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp vp pq h7 h11 ip jp tl rep (by omega) zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3le : b.factorization 3 ≤ 1) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (h13b : ¬ 13 ∣ b) (h17b : 17 ∣ b) (hn19b : ¬ 19 ∣ b) (hn23b : ¬ 23 ∣ b) (hn29b : ¬ 29 ∣ b) (hn31b : ¬ 31 ∣ b) (hn37b : ¬ 37 ∣ b) (h41b : 41 ∣ b) 
    (h3n : 3 ∣ b*q)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (many : 4 < (b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  revert h41b
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩
  have hq11 : 11 < q := largest 11 h11mem
  have h3b : 3 ∣ b := by
    rcases Nat.prime_three.dvd_mul.mp h3n with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have h3eq_b : b.factorization 3 = 1 := by
    have := (Nat.prime_three.dvd_iff_one_le_factorization bp).mp h3b; omega
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; linarith
  have hq_ne13 : q ≠ 13 := by
    intro h; subst h
    have hsub : n.primeFactors ⊆ {3, 7, 11, 13} := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with hpb | hpq
      · have hlt := largest p (Nat.mem_primeFactors.mpr ⟨hpr, hpb, bp⟩)
        obtain ⟨k, hk⟩ := odd.of_dvd_nat hdvd
        have hne5 : p ≠ 5 := fun h => h5b (h ▸ hpb)
        have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
        have := hpr.one_lt
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp hpq
        simp [this]
    have hle := Finset.card_le_card hsub
    dsimp only [n] at hle
    have h4c : ({3, 7, 11, 13} : Finset ℕ).card ≤ 4 := by decide
    omega
  have h13n : ¬ 13 ∣ n := by
    intro h
    rcases (show Nat.Prime 13 by decide).dvd_mul.mp h with h13 | h13q
    · exact h13b h13
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h13q; exact hq_ne13 this.symm
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  obtain ⟨xs, coords, h17⟩ := primeCoordinates_231 odd h3n h5n h7n h11n h13n
  have h3eq' : n.factorization 3 = 1 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq_b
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
        (hq.dvd_iff_one_le_factorization np.ne').mpr factorQ.ge, np.ne'⟩, rfl⟩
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
  have tail : TailFits 17 xs := tailFits_of_sorted (by decide) h17 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  obtain ⟨_, _, _, high, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos coords
  have len : 2 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons, List.length_cons, List.length_cons] at h
    dsimp only [n] at h
    omega
  cases xs with
  | nil => simp at len
  | cons x1 xs1 =>
    obtain ⟨p, i⟩ := x1
    cases xs1 with
    | nil => simp at len
    | cons x2 xs2 =>
      obtain ⟨v, j⟩ := x2
      cases xs2 with
      | nil =>
        exfalso
        obtain ⟨hp17, _, ppr, _, _, hvp, _, vpr, _, _, _⟩ := tail
        have hlim1 := powerSum_lt_lim p i ppr.one_lt
        have hlim2 := powerSum_lt_lim v j vpr.one_lt
        have h1 : 16 * powerSum p i < 17 * p^i := Nat.lt_of_mul_lt_mul_left (a := p - 1) (by
          have hp1 : 16 * p ≤ 17 * (p - 1) := by omega
          calc (p - 1) * (16 * powerSum p i) = 16 * ((p - 1) * powerSum p i) := by ring
            _ < 16 * (p * p^i) := Nat.mul_lt_mul_of_pos_left hlim1 (by decide)
            _ = (16 * p) * p^i := by ring
            _ ≤ (17 * (p - 1)) * p^i := Nat.mul_le_mul_right _ hp1
            _ = (p - 1) * (17 * p^i) := by ring)
        have h2 : 18 * powerSum v j < 19 * v^j := Nat.lt_of_mul_lt_mul_left (a := v - 1) (by
          have hv1 : 18 * v ≤ 19 * (v - 1) := by omega
          calc (v - 1) * (18 * powerSum v j) = 18 * ((v - 1) * powerSum v j) := by ring
            _ < 18 * (v * v^j) := Nat.mul_lt_mul_of_pos_left hlim2 (by decide)
            _ = (18 * v) * v^j := by ring
            _ ≤ (19 * (v - 1)) * v^j := Nat.mul_le_mul_right _ hv1
            _ = (v - 1) * (19 * v^j) := by ring)
        change 90 * (p^i * (v^j * 1)) < 77 * (powerSum p i * (powerSum v j * 1)) at high
        simp only [mul_one] at high
        have h12 : (16 * powerSum p i) * (18 * powerSum v j) < (17 * p^i) * (19 * v^j) :=
          Nat.mul_lt_mul'' h1 h2
        have h12' : 288 * (powerSum p i * powerSum v j) < 323 * (p^i * v^j) := by
          convert h12 using 1 <;> ring
        omega
      | cons x3 xs3 =>
        obtain ⟨t, e⟩ := x3
        have hp_eq : p = 17 := by
          have h17n : 17 ∣ n := dvd_mul_of_dvd_left h17b _
          have h17mem : (17, n.factorization 17) ∈ (p, i) :: (v, j) :: (t, e) :: xs3 := by
            have h : (17, n.factorization 17) ∈ primeCoordinates n :=
              mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h17n, np.ne'⟩, rfl⟩
            rw [coords] at h
            rcases List.mem_cons.mp h with h | h
            · exact absurd (congrArg Prod.fst h) (by simp)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd (congrArg Prod.fst h) (by simp)
              · rcases List.mem_cons.mp h with h | h
                · exact absurd (congrArg Prod.fst h) (by simp)
                · exact h
          rcases List.mem_cons.mp h17mem with h | h
          · exact (congrArg Prod.fst h).symm
          · have hp17 : 17 ≤ p := tail.1
            have hlt : p < 17 := (List.pairwise_cons.mp sorted).1 _ h
            clear h7b h11b h17b h3n; omega
        have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
        have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; linarith
        have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) List.mem_cons_self
        have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hvb : v ∣ b := by
          have hvmem : (v, j) ∈ primeCoordinates n := by
            rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hvn : v ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hvmem).1
          rcases hvpr.dvd_mul.mp hvn with h | h
          · exact h
          · have := (Nat.prime_dvd_prime_iff_eq hvpr hq).mp h; linarith
        have hv_ne19 : v ≠ 19 := fun h => hn19b (h ▸ hvb)
        have hv_ne23 : v ≠ 23 := fun h => hn23b (h ▸ hvb)
        have hv_ne29 : v ≠ 29 := fun h => hn29b (h ▸ hvb)
        have hv_ne31 : v ≠ 31 := fun h => hn31b (h ▸ hvb)
        have hv_ne37 : v ≠ 37 := fun h => hn37b (h ▸ hvb)
        intro h41b
        have hv_eq : v = 41 := by
          have hvn : 41 ∣ n := dvd_mul_of_dvd_left h41b _
          have hvmem : (41, n.factorization 41) ∈ (v, j) :: (t, e) :: xs3 := by
            have h : (41, n.factorization 41) ∈ primeCoordinates n :=
              mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hvn, np.ne'⟩, rfl⟩
            rw [coords] at h
            rcases List.mem_cons.mp h with h | h
            · exact absurd (congrArg Prod.fst h) (by simp)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd (congrArg Prod.fst h) (by simp)
              · rcases List.mem_cons.mp h with h | h
                · exact absurd (congrArg Prod.fst h) (by simp)
                · rcases List.mem_cons.mp h with h | h
                  · have := congrArg Prod.fst h; change 41 = p at this; linarith
                  · exact h
          rcases List.mem_cons.mp hvmem with h | h
          · exact (congrArg Prod.fst h).symm
          · have hlt : v < 41 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
            have : v ≠ 18 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 20 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 21 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 22 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 24 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 25 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 26 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 27 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 28 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 30 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 32 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 33 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 34 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 35 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 36 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 38 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 39 := fun h => by subst h; exact absurd hvpr (by decide)
            have : v ≠ 40 := fun h => by subst h; exact absurd hvpr (by decide)
            clear h7b h11b h17b h41b h3n; omega
        exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos bound odd abundant primitive coords tail hp_eq hv_eq single

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_41_pl : PLift (Seeded case17_41) := ⟨
  start (g:=67) (k:=194) (n:=52559) (last:=77)
    (L:=[1, 3, 7, 11, 17, 21, 33, 41, 51, 77]) (D:=[119, 123, 187, 231, 287, 357, 451, 561, 697, 861, 1309, 1353, 2091, 3157, 3927, 4879, 7667, 9471, 14637]) (by decide +kernel)⟩
theorem seed17_41 : Seeded case17_41 := seed17_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_41_1_pl : PLift (scanBoot1 case17_41 = true) := ⟨by decide +kernel⟩
theorem boot17_41_1 : scanBoot1 case17_41 = true := boot17_41_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_41_2_pl : PLift (scanBoot2 case17_41 = true) := ⟨by decide +kernel⟩
theorem boot17_41_2 : scanBoot2 case17_41 = true := boot17_41_2_pl.down

theorem boot17_41 : scanBoot case17_41 = true := powers_split boot17_41_1 boot17_41_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_2_1_pl : PLift (scanGap1 case17_41 2 = true) := ⟨by decide +kernel⟩
theorem gap17_41_2_1 : scanGap1 case17_41 2 = true := gap17_41_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_2_2_pl : PLift (scanGap2 case17_41 2 = true) := ⟨by decide +kernel⟩
theorem gap17_41_2_2 : scanGap2 case17_41 2 = true := gap17_41_2_2_pl.down

theorem gap17_41_2 : scanGap case17_41 2 = true := powers_split gap17_41_2_1 gap17_41_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_5_1_pl : PLift (scanGap1 case17_41 5 = true) := ⟨by decide +kernel⟩
theorem gap17_41_5_1 : scanGap1 case17_41 5 = true := gap17_41_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_5_2_pl : PLift (scanGap2 case17_41 5 = true) := ⟨by decide +kernel⟩
theorem gap17_41_5_2 : scanGap2 case17_41 5 = true := gap17_41_5_2_pl.down

theorem gap17_41_5 : scanGap case17_41 5 = true := powers_split gap17_41_5_1 gap17_41_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_6_L0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case17_41.q+1) 21 || (gap11 case17_41 6) 21 32) = true) := ⟨by decide +kernel⟩
theorem gap17_41_6_L0h1_2 : (Nat.ble ((10^21-1)/case17_41.q+1) 21 || (gap11 case17_41 6) 21 32) = true := gap17_41_6_L0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_6_L0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case17_41.q+1) 147 || (gap11 case17_41 6) 147 228) = true) := ⟨by decide +kernel⟩
theorem gap17_41_6_L0h1_4 : (Nat.ble ((10^21-1)/case17_41.q+1) 147 || (gap11 case17_41 6) 147 228) = true := gap17_41_6_L0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_6_L0h2_5_pl : PLift (powLoop 7 ((10^21-1)/case17_41.q+1) (gap11 case17_41 6) 28 147 228 4 = true) := ⟨by decide +kernel⟩
theorem gap17_41_6_L0h2_5 : powLoop 7 ((10^21-1)/case17_41.q+1) (gap11 case17_41 6) 28 147 228 4 = true := gap17_41_6_L0h2_5_pl.down

theorem gap17_41_6_L0h2_3 : powLoop 7 ((10^21-1)/case17_41.q+1) (gap11 case17_41 6) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_41_6_L0h1_4 gap17_41_6_L0h2_5

theorem gap17_41_6_top_1 : powLoop 7 ((10^21-1)/case17_41.q+1) (gap11 case17_41 6) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_41_6_L0h1_2 gap17_41_6_L0h2_3

theorem gap17_41_6 : scanGap case17_41 6 = true := gap17_41_6_top_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_9_1_pl : PLift (scanGap1 case17_41 9 = true) := ⟨by decide +kernel⟩
theorem gap17_41_9_1 : scanGap1 case17_41 9 = true := gap17_41_9_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_9_2_pl : PLift (scanGap2 case17_41 9 = true) := ⟨by decide +kernel⟩
theorem gap17_41_9_2 : scanGap2 case17_41 9 = true := gap17_41_9_2_pl.down

theorem gap17_41_9 : scanGap case17_41 9 = true := powers_split gap17_41_9_1 gap17_41_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_13_1_pl : PLift (scanGap1 case17_41 13 = true) := ⟨by decide +kernel⟩
theorem gap17_41_13_1 : scanGap1 case17_41 13 = true := gap17_41_13_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_13_2_pl : PLift (scanGap2 case17_41 13 = true) := ⟨by decide +kernel⟩
theorem gap17_41_13_2 : scanGap2 case17_41 13 = true := gap17_41_13_2_pl.down

theorem gap17_41_13 : scanGap case17_41 13 = true := powers_split gap17_41_13_1 gap17_41_13_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_16_1_pl : PLift (scanGap1 case17_41 16 = true) := ⟨by decide +kernel⟩
theorem gap17_41_16_1 : scanGap1 case17_41 16 = true := gap17_41_16_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_16_2_pl : PLift (scanGap2 case17_41 16 = true) := ⟨by decide +kernel⟩
theorem gap17_41_16_2 : scanGap2 case17_41 16 = true := gap17_41_16_2_pl.down

theorem gap17_41_16 : scanGap case17_41 16 = true := powers_split gap17_41_16_1 gap17_41_16_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_23_1_pl : PLift (scanGap1 case17_41 23 = true) := ⟨by decide +kernel⟩
theorem gap17_41_23_1 : scanGap1 case17_41 23 = true := gap17_41_23_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_23_2_pl : PLift (scanGap2 case17_41 23 = true) := ⟨by decide +kernel⟩
theorem gap17_41_23_2 : scanGap2 case17_41 23 = true := gap17_41_23_2_pl.down

theorem gap17_41_23 : scanGap case17_41 23 = true := powers_split gap17_41_23_1 gap17_41_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_26_1_pl : PLift (scanGap1 case17_41 26 = true) := ⟨by decide +kernel⟩
theorem gap17_41_26_1 : scanGap1 case17_41 26 = true := gap17_41_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_26_2_pl : PLift (scanGap2 case17_41 26 = true) := ⟨by decide +kernel⟩
theorem gap17_41_26_2 : scanGap2 case17_41 26 = true := gap17_41_26_2_pl.down

theorem gap17_41_26 : scanGap case17_41 26 = true := powers_split gap17_41_26_1 gap17_41_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_30_L0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case17_41.q+1) 21 || (gap11 case17_41 30) 21 32) = true) := ⟨by decide +kernel⟩
theorem gap17_41_30_L0h1_2 : (Nat.ble ((10^21-1)/case17_41.q+1) 21 || (gap11 case17_41 30) 21 32) = true := gap17_41_30_L0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_30_L0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case17_41.q+1) 147 || (gap11 case17_41 30) 147 228) = true) := ⟨by decide +kernel⟩
theorem gap17_41_30_L0h1_4 : (Nat.ble ((10^21-1)/case17_41.q+1) 147 || (gap11 case17_41 30) 147 228) = true := gap17_41_30_L0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_30_L0h2_5_pl : PLift (powLoop 7 ((10^21-1)/case17_41.q+1) (gap11 case17_41 30) 28 147 228 4 = true) := ⟨by decide +kernel⟩
theorem gap17_41_30_L0h2_5 : powLoop 7 ((10^21-1)/case17_41.q+1) (gap11 case17_41 30) 28 147 228 4 = true := gap17_41_30_L0h2_5_pl.down

theorem gap17_41_30_L0h2_3 : powLoop 7 ((10^21-1)/case17_41.q+1) (gap11 case17_41 30) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_41_30_L0h1_4 gap17_41_30_L0h2_5

theorem gap17_41_30_top_1 : powLoop 7 ((10^21-1)/case17_41.q+1) (gap11 case17_41 30) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_41_30_L0h1_2 gap17_41_30_L0h2_3

theorem gap17_41_30 : scanGap case17_41 30 = true := gap17_41_30_top_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_67_1_pl : PLift (scanGap1 case17_41 67 = true) := ⟨by decide +kernel⟩
theorem gap17_41_67_1 : scanGap1 case17_41 67 = true := gap17_41_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_41_67_2_pl : PLift (scanGap2 case17_41 67 = true) := ⟨by decide +kernel⟩
theorem gap17_41_67_2 : scanGap2 case17_41 67 = true := gap17_41_67_2_pl.down

theorem gap17_41_67 : scanGap case17_41 67 = true := powers_split gap17_41_67_1 gap17_41_67_2

theorem scan17_41 : ScanOK case17_41 := ⟨boot17_41, fun z hz => by
  simp only [case17_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_41_2
  · exact gap17_41_5
  · exact gap17_41_6
  · exact gap17_41_9
  · exact gap17_41_13
  · exact gap17_41_16
  · exact gap17_41_23
  · exact gap17_41_26
  · exact gap17_41_30
  · exact gap17_41_67
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed17_41, scan17_41⟩, by simp⟩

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

end OMA.ThreeSevenElevenNoThirteenChild2

theorem omaChildProof2 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro b q h3le h5b h7b h11b h13b h17b hn19b hn23b hn29b hn31b hn37b h41b hb hq _hq3 hcop largest _n bound odd abundant primitive h3n many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeSevenElevenNoThirteenChild2.filtered abundant (OMA.ThreeSevenElevenNoThirteenChild2.represent OMA.ThreeSevenElevenNoThirteenChild2.verified
    b q hb hq hcop largest h3le h5b h7b h11b h13b h17b hn19b hn23b hn29b hn31b hn37b h41b h3n bound odd abundant primitive card)

end

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3: v_3<=1, 5∤, 7∣, 11∣, 13∤, 17∤, 19∤, 23∣
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3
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
namespace OMA.ThreeSevenElevenNoThirteenChild3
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

theorem primeCoordinates_231 {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h13 : ¬ 13 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n =
      (3, n.factorization 3) :: (7, n.factorization 7) :: (11, n.factorization 11) :: xs ∧
      ∀ x ∈ xs, 17 ≤ x.1 := by
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hodd.pos.ne'⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hodd.pos.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hodd.pos.ne'⟩
  let t1 := n.primeFactors.erase 3
  let t2 := t1.erase 7
  let t3 := t2.erase 11
  have h7t1 : 7 ∈ t1 := Finset.mem_erase.mpr ⟨by decide, hp7⟩
  have h11t2 : 11 ∈ t2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hp11⟩⟩
  have ht3 (p : ℕ) (hp' : p ∈ t3) : 17 ≤ p := by
    obtain ⟨hne11, hm2⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hne7, hm1⟩ := Finset.mem_erase.mp hm2
    obtain ⟨hne3, hm⟩ := Finset.mem_erase.mp hm1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hdvd := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hne13 : p ≠ 13 := fun h => h13 (h ▸ hdvd)
    have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
    have hne15 : p ≠ 15 := fun h => by subst h; exact absurd hpr (by decide)
    have hgt1 := hpr.one_lt
    omega
  have hlo11 : ∀ p ∈ t3, 11 ≤ p := fun p hp' => (by decide : 11 ≤ 17).trans (ht3 p hp')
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

def step (z : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2*m) s ||
  (let d := 2*m-s
   let a := s/d+1
   let lo := max q a
   (!(Nat.beq ((s-z)%d) 0) || Nat.blt ((s-z)/d) q || Nat.ble (10^21) (m*((s-z)/d))) &&
   (Nat.ble (10^21) (m*(lo*lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, q, m, s => step z (walk z k) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def bootstrap : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble 13365 m && (Nat.ble (s+1152) (2*m) || Nat.ble (48 * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap i (t+2)))

def scanBoot (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let cap := (10^21-1)/C.q+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let cap := (10^21-1)/C.q+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap 8 (C.q+2) m s) 29 (3*7) (4*7 + 4) 4

def scanGap (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powers 7 cap 3 4 fun m s =>
  powers 11 cap m s fun m s =>
  powers C.p cap m s fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  Nat.ble cap (3*7) ||
    powers 11 cap (3*7) (4*7 + 4) fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let cap := (10^21-1)/C.q+1
  powLoop 7 cap (fun m s =>
    powers 11 cap m s fun m s =>
    powers C.p cap m s fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s) 29 (3*7) (4*7 + 4) 4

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

def gapBody (C : Case) (z m s : ℕ) : Bool :=
  ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 11 (C.q+2) m s

def gapQ (C : Case) (z m s : ℕ) : Bool :=
  powers C.q ((10^21-1)/C.q+1) m s (gapBody C z)

def gapP (C : Case) (z m s : ℕ) : Bool :=
  powers C.p ((10^21-1)/C.q+1) m s (gapQ C z)

def gap11 (C : Case) (z m s : ℕ) : Bool :=
  powers 11 ((10^21-1)/C.q+1) m s (gapP C z)

def walkStepPred (z k m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (t+2))

theorem walk_from_testOdd {z k q m s count start : ℕ}
    (hhead : (!(Nat.beq ((s - z) % (2*m - s)) 0) || Nat.blt ((s - z) / (2*m - s)) q || Nat.ble (10^21) (m * ((s - z) / (2*m - s)))) = true)
    (hst : (if Nat.beq ((max q (s / (2*m - s) + 1)) % 2) 1 then max q (s / (2*m - s) + 1) else max q (s / (2*m - s) + 1) + 1) = start)
    (hcnt : ((ceiling m (s / (2*m - s) + 1 + 1) 12 - start + 1) / 2) = count)
    (hodd : testOdd (walkStepPred z k m s) count start = true) :
    walk z (k + 1) q m s = true := by
  have hr : testRange (max q (s / (2*m - s) + 1)) (ceiling m (s / (2*m - s) + 1 + 1) 12)
      (fun t => !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (t+2))) = true := by
    unfold testRange
    dsimp only
    rw [hst, hcnt]
    exact hodd
  unfold walk step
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

theorem walk_sound {z k b m s t e : ℕ} {xs : Coordinates}
    (ok : walk z k b m s = true) (lb : 7<b) (mp : 0 < m) (sz : z<s) (zp : 0<z)
    (fit : TailFits b ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
    (lt : m*number ((t,e)::xs)<10^21)
    (eq : s*divisorSum ((t,e)::xs) = 2*(m*number ((t,e)::xs))+z) : False := by
  induction k generalizing b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs) := by omega
    simp only [walk,step,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.blt_eq,beq_false_iff] at ok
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
      rw [div] at ok
      omega
    | cons x xs =>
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
      exact ih child (by omega) (Nat.mul_pos mp (pow_pos tp _))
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
    (h : m<220000000000) : 13365 ≤ m ∧ (s+1152≤2*m ∨ 48 * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {b m s i t e : ℕ} (ok : bootstrap i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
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
def Case.base (C : Case) := 231*C.p*C.q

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
  lower : 17 ≤ C.p ∧ 19 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [7,11,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (17 ≤ C.p ∧ 19 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [7,11,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [7,11,C.p,C.q], bankOK ((L++D).take 12) C.base p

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
    (mem : p ∈ [7,11,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 36*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> nlinarith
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
    (hp : p.Prime) (size : 4*((a+10)*p) ≤ B) (nd : ¬p ∣ B)
    (tiny : ∀ z ∈ C.gaps, z < a*p) : Reserve C B p := by
  intro z le
  have ub : a+10 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i,ii,out⟩ : ∃ i ∈ List.range 10, z/p-(a+9)+i ∉ C.gaps := by
    by_cases h : z/p-(a+9) ∈ C.gaps
    · exact hm.sparse _ h
    · exact ⟨0,by decide,h⟩
  have := List.mem_range.mp ii
  have vmin := Nat.mul_le_mul_right p (show a≤a+9-i by omega)
  have vmax := Nat.mul_le_mul_right p (show a+9-i≤a+9 by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n,hi,cov⟩ := sc
  have sz : a*p+10*p ≤ n := by rw [add_mul] at size;omega
  rw [add_mul] at vmax
  obtain ⟨T,sub,eq⟩ := cov (z%p+(a+9-i)*p) (by omega) (fun h => by have := tiny _ h;omega)
  refine ⟨a+9-i,by omega,?_,T,sub,?_,eq⟩
  · rwa [show z/p-(a+9-i)=z/p-(a+9)+i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : 13365 ≤ B ∧ 48*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases h : 155 < p
  · exact reserve_at (a:=2) hm sc hp (by omega) nd (fun z hz => by have := hm.small z hz;omega)
  · exact reserve_at (a:=11) hm sc hp (by omega) nd (fun z hz => by have := hm.tiny z hz;omega)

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

def case17_43 : Case := ⟨17,43,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case17_47 : Case := ⟨17,47,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case17_53 : Case := ⟨17,53,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case17_59 : Case := ⟨17,59,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def case17_61 : Case := ⟨17,61,[2, 5, 6, 9, 13, 16, 23, 26, 30, 67]⟩
def case17_67 : Case := ⟨17,67,[2, 5, 6, 9, 13, 16, 23, 26, 30]⟩
def casesList := [case17_43, case17_47, case17_53, case17_59, case17_61, case17_67]

theorem width {m s t e b i : ℕ} {xs : Coordinates}
    (ok : m<220000000000 → bootstrap i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : 13365 ≤ m ∧ 48*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : 13365 ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans (Nat.mul_le_mul_left 48 t1))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    nlinarith only [slope',bad,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : 48 * t ≤ 48 * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left 48 cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap i b m s = true)
    (nlt : m*number xs<10^21) (ab : 2*(m*number xs) < s*divisorSum xs)
    (prim : ∀ d∈(m*number xs).properDivisors,d.Deficient) : Scaled C (m*number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t,e⟩ := x
    have ⟨bt,_,tp,_odd,ep,tl⟩ := fit
    have lb := hm.lower.2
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
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 11, 1 ≤ r ∧
    231*a*b*pMin c r < 10^21 ∧
    90*((a-1)*(b-1)*pDen c r) < 77*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 1 ≤ xs.length) (lu : xs.length < 11)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : 231*number ((p,i)::(q,j)::xs) < 10^21)
    (hi : 90*number ((p,i)::(q,j)::xs) < 77*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change 231*(p^i*(q^j*number xs)) < 10^21 at cap
    have h1 : a*b*pMin c xs.length ≤ p^i*(q^j*number xs) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
        (Nat.mul_le_mul (ql.trans (Nat.le_self_pow jp.ne' q)) (pMin_le fit))
    have h2 : 231*a*b*pMin c xs.length = 231*(a*b*pMin c xs.length) := by ring
    rw [h2]
    exact (Nat.mul_le_mul_left 231 h1).trans_lt cap
  let ys := (p,i)::(q,j)::xs
  have low : (90:ℚ)/77 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 77]; exact hi : 90*number ys < divisorSum ys*77)
  rw [← coordinate_index_eq] at low
  have lim := mul_le_mul ((index_le_limitingIndex (e:=i) pp.one_lt).trans
    (limitingIndex_antitone ap pl))
    (mul_le_mul ((index_le_limitingIndex (e:=j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
    (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
  have bound := lt_of_lt_of_le low lim
  rw [← mul_assoc, pCeil_eq ac] at bound
  have hp : 0 < (↑(a-1):ℚ)*↑(b-1)*↑(pDen c xs.length) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0<a-1) (by omega : 0<b-1)) (pDen_pos ac xs.length)
  have ub : (90:ℚ)/77 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (77:ℚ)] at ub
  exact_mod_cast ub

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def candidates_pl : PLift (∀ q ∈ List.range 70, 43 ≤ q → q.Prime →
    possiblePair 17 q (q+2) → ∃ C ∈ casesList, 17 = C.p ∧ q = C.q) := ⟨by decide +kernel⟩

theorem candidates : ∀ q ∈ List.range 70, 43 ≤ q → q.Prime →
    possiblePair 17 q (q+2) → ∃ C ∈ casesList, 17 = C.p ∧ q = C.q := candidates_pl.down

theorem chooseCase {p' q' : ℕ} (hcond : p' = 17) (ql : 43 ≤ q') (qp : q'.Prime)
    (poss : ∀ a b c : ℕ, 1 < a → 1 < b → 1 < c → a ≤ p' → b ≤ q' → c ≤ q'+2 → possiblePair a b c) :
    ∃ C ∈ casesList, p' = C.p ∧ q' = C.q := by
  subst hcond
  have qu : q' < 70 := by
    by_contra! bad
    exact (by decide +kernel : ¬ possiblePair 17 70 72)
      (poss 17 70 72 (by decide) (by decide) (by decide) le_rfl bad (by omega))
  exact candidates q' (List.mem_range.mpr qu) ql qp (poss 17 q' _ (by decide) (by omega) (by omega) le_rfl le_rfl le_rfl)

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
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11) {xs : Coordinates}
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3) :: (7, (b*q).factorization 7) :: (11, (b*q).factorization 11) :: xs) :
    let n := b*q
    let a7 := n.factorization 7
    let a11 := n.factorization 11
    n = 3 * 7^a7 * 11^a11 * number xs ∧
    0 < number xs ∧ 231 * number xs < 10^21 ∧ 90 * number xs < 77 * divisorSum xs ∧
    (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  intro n a7 a11
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs :=
    ⟨fun x hx => valid.1 x (by simp [hx]),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2⟩
  have mp : 0 < number xs := number_pos validTail.1
  have nEq : n = 3 * 7^a7 * 11^a11 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, h3, number_cons, number_cons, number_cons] at h
    change 3^1 * (7^a7 * (11^a11 * number xs)) = n at h
    linarith
  have sigmaEq : (∑ d ∈ n.divisors, d) = 4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := divisorSum_eq valid
    have hprod := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at hprod
    rw [coords] at hprod
    rw [hprod, h3] at h
    change powerSum 3 1 * (powerSum 7 a7 * (powerSum 11 a11 * divisorSum xs)) = ∑ d ∈ n.divisors, d at h
    rw [show powerSum 3 1 = 4 by decide] at h
    linarith
  have abundant : 2 * (3 * 7^a7 * 11^a11 * number xs) <
      4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    dsimp only [n] at sigmaEq nEq
    rwa [sigmaEq, nEq] at h
  have h7p : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
  have h11p : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
  have cap : 231 * number xs < 10^21 := by
    have hle : 231 ≤ 3 * 7^a7 * 11^a11 := by nlinarith
    have := Nat.mul_le_mul_right (number xs) hle
    omega
  have low : 90 * number xs < 77 * divisorSum xs := by
    have g7 : 6 * powerSum 7 a7 < 7 * 7^a7 := powerSum_lt_lim 7 a7 (by decide)
    have g11 : 10 * powerSum 11 a11 < 11 * 11^a11 := powerSum_lt_lim 11 a11 (by decide)
    have gprod : (6 * powerSum 7 a7) * (10 * powerSum 11 a11) ≤ (7 * 7^a7) * (11 * 11^a11) := by gcongr
    have hmul := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 60)
    have h1 : 60 * (4 * powerSum 7 a7 * powerSum 11 a11 * divisorSum xs) =
        4 * ((6 * powerSum 7 a7) * (10 * powerSum 11 a11)) * divisorSum xs := by ring
    have h2 : 4 * ((7 * 7^a7) * (11 * 11^a11)) * divisorSum xs =
        (4 * 7^a7 * 11^a11) * (77 * divisorSum xs) := by ring
    have h3' : 60 * (2 * (3 * 7^a7 * 11^a11 * number xs)) =
        (4 * 7^a7 * 11^a11) * (90 * number xs) := by ring
    have hle := Nat.mul_le_mul_right (divisorSum xs) (Nat.mul_le_mul_left 4 gprod)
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

theorem first_lift {C : Case} {a7 a11 i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j) :
    Scaled C (3*7^a7*11^a11*C.p^i*C.q^j) := by
  have bp : 0 < C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have s7 := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 7)
    (small_reserve hm (by decide) (by simp)) (a7-1)
  have s11 := lift_powers (dvd_mul_right C.base (7^(a7-1))) (Nat.mul_pos bp (by positivity)) s7
    (by decide : Nat.Prime 11) (small_reserve hm (by decide) (by simp)) (a11-1)
  have sp := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) s11
    pp (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right C.base (7^(a7-1))) _) _)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (by positivity)) (pow_pos pp.pos _)) sp
    qp (small_reserve hm qp (by simp)) (j-1)
  have e7 : 7^a7 = 7*7^(a7-1) := by rw [← pow_succ', show a7-1+1=a7 by omega]
  have e11 : 11^a11 = 11*11^(a11-1) := by rw [← pow_succ', show a11-1+1=a11 by omega]
  have ep : C.p^i = C.p*C.p^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  have eq : C.q^j = C.q*C.q^(j-1) := by rw [← pow_succ', show j-1+1=j by omega]
  rw [e7, e11, ep, eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {a7 a11 i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j)
    (lt : 3*7^a7*11^a11*C.p^i*C.q^j*C.q < 10^21) :
    let m := 3*7^a7*11^a11*C.p^i*C.q^j
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i*powerSum C.q j
    bootstrap 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 11 (C.q+2) m s = true := by
  obtain ⟨pl, ql⟩ := hm.lower
  have cap : (10^21-1)/C.q+1 ≤ 10^21 := by have := Nat.div_le_self (10^21-1) C.q; omega
  have small : 3*7^a7*11^a11*C.p^i*C.q^j < (10^21-1)/C.q+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < C.q)).mpr (by omega))
  have p11 : 0 < 11^a11 := by positivity
  have pp : 0 < C.p^i := by positivity
  have pq : 0 < C.q^j := by positivity
  have b₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 pp) pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) ok.1
  have b₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) b₀
  have b₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq).trans_lt small) b₁
  have b₃ := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small b₂
  refine ⟨b₃, ?_⟩
  intro z hz mod4 dvd
  have g₀ := powers_sound (by decide : 5 ≤ 7) h7 (by decide : 0 < 3) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos p11 pp) pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) (ok.2 z hz)
  have g₁ := powers_sound (by decide : 5 ≤ 11) h11 (by positivity) cap
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pp pq)).trans_lt (by simpa [Nat.mul_assoc] using small)) g₀
  have g₂ := powers_sound (by omega : 5 ≤ C.p) ip (by positivity) cap
    ((Nat.le_mul_of_pos_right _ pq).trans_lt small) g₁
  have x := powers_sound (by omega : 5 ≤ C.q) jp (by positivity) cap small g₂
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {a7 a11 i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (h7 : 0 < a7) (h11 : 0 < a11) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (lu : xs.length+1 ≤ 11) (zp : 0 < z)
    (odd : Odd (3*7^a7*11^a11*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3*7^a7*11^a11*C.p^i*C.q^j
    let s := 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n < 10^21 → (∀ d ∈ n.properDivisors, d.Deficient) → s*divisorSum ((t,e)::xs) = 2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl, ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m]; positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td; have := Nat.eq_one_of_dvd_one td; omega
    have h₃ := h.extend (j:=1) le_rfl Nat.prime_three
    have h₇ := h₃.extend (j:=a7) (by decide : 3+2 ≤ 7) (by decide : Nat.Prime 7)
    have h₁₁ := h₇.extend (j:=a11) (by decide : 7+2 ≤ 11) (by decide : Nat.Prime 11)
    have hp := h₁₁.extend (j:=i) (by omega : 11+2 ≤ C.p) pp
    have hq := hp.extend (j:=j) pq qp
    simpa only [one_mul, pow_one, show powerSum 3 1 = 4 by decide] using hq
  have cap : m*C.q < 10^21 := by
    have lb := fit.1
    have pc : C.q ≤ number ((t,e)::xs) :=
      (by omega : C.q ≤ t).trans ((Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot, checks⟩ := scan_extract hm scanOK h7 h11 ip jp cap
  have init := first_lift hm pp qp h7 h11 ip jp
  have enough : 220000000000 ≤ m*9^8 := by
    have v7 : 7 ≤ 7^a7 := Nat.le_self_pow h7.ne' 7
    have v11 : 11 ≤ 11^a11 := Nat.le_self_pow h11.ne' 11
    have vp : 17 ≤ C.p^i := pl.trans (Nat.le_self_pow ip.ne' _)
    have vq : 19 ≤ C.q^j := ql.trans (Nat.le_self_pow jp.ne' _)
    have h : 74613 ≤ m := by
      dsimp only [m]
      calc 74613 = 3 * 7 * 11 * 17 * 19 := by decide
        _ ≤ 3 * 7^a7 * 11^a11 * C.p^i * C.q^j := by gcongr
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u, uh, cov⟩ := scale_tail hm init mp inv le_rfl fit (by simp only [List.length_cons]; omega) enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh; omega)
  intro gap
  have sz : z < s := by
    have p1 : 4*7 ≤ 4*powerSum 7 a7 := Nat.mul_le_mul_left 4 ((Nat.le_self_pow h7.ne' 7).trans (pow_le_sum _ _))
    have p2 : 4*7*11 ≤ 4*powerSum 7 a7*powerSum 11 a11 :=
      Nat.mul_le_mul p1 ((Nat.le_self_pow h11.ne' 11).trans (pow_le_sum _ _))
    have p3 : 4*7*11*17 ≤ 4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i :=
      Nat.mul_le_mul p2 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p4 := Nat.le_mul_of_pos_right (4*powerSum 7 a7*powerSum 11 a11*powerSum C.p i) (sPos qp.pos j)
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
  exact walk_sound (checks z gap mod4 gd) (by omega) mp sz zp fit rep (by omega) lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {b q p v t i j e : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ r ∈ b.primeFactors, r < q) (h7b : 7 ∣ b)
    (h3 : (b*q).factorization 3 = 1) (h7 : 0 < (b*q).factorization 7)
    (h11 : 0 < (b*q).factorization 11)
    (hn : b*q < 10^21) (odd : Odd (b*q)) (ha : (b*q).Abundant) (prim : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (coords : primeCoordinates (b*q) =
      (3, (b*q).factorization 3)::(7, (b*q).factorization 7)::(11, (b*q).factorization 11)::(p,i)::(v,j)::(t,e)::xs)
    (fit : TailFits 17 ((p,i)::(v,j)::(t,e)::xs)) (hcond : p = 17) (hv_ge : 43 ≤ v) (rep : LastSingle ((t,e)::xs)) :
    ∃ T ⊆ (b*q).properDivisors, ∑ d ∈ T, d = (∑ d ∈ (b*q).divisors, d) - 2*(b*q) := by
  let n := b*q
  obtain ⟨ne, positive, cap, high, sv, half⟩ := cofactor_facts hb hq hcop largest h7b hn ha prim h3 h7 h11 coords
  have lu : xs.length+1 < 11 := by
    by_contra! bad
    have ub := pMin_le fit
    have ld : 13 ≤ ((p,i)::(v,j)::(t,e)::xs).length := by simp only [List.length_cons]; omega
    have h := (pMin_mono_length (by decide : 1 ≤ 17) ld).trans ub
    have h231 := Nat.mul_le_mul_left 231 h
    have hbig : 10^21 ≤ 231 * pMin 17 13 := by decide +kernel
    omega
  obtain ⟨pl, _, pp, _, ip, pq, _, vp, _, jp, tl⟩ := fit
  have poss : ∀ a' b' c' : ℕ, 1 < a' → 1 < b' → 1 < c' → a' ≤ p → b' ≤ v → c' ≤ v+2 → possiblePair a' b' c' := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp vp ip jp (by simp) lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1, tl.2⟩
  obtain ⟨C, mem, rfl, rfl⟩ := chooseCase hcond hv_ge vp poss
  obtain ⟨hm, hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors, d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0 < z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors, d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n = 3*7^(n.factorization 7)*11^(n.factorization 11)*C.p^i*C.q^j*number ((t,e)::xs) := by
    simpa only [number_cons, mul_assoc] using ne
  have r := apply_case hm hc pp vp pq h7 h11 ip jp tl rep (by omega) zp (by rwa [← nform])
  dsimp only at r
  rw [← nform] at r
  exact r hn prim (by rw [← eq, sv]; simp only [divisorSum, List.map_cons, List.prod_cons, mul_assoc]) half

set_option maxHeartbeats 4000000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (h3le : b.factorization 3 ≤ 1) (h5b : ¬ 5 ∣ b) (h7b : 7 ∣ b) (h11b : 11 ∣ b) (h13b : ¬ 13 ∣ b) (h17b : 17 ∣ b) (hn19b : ¬ 19 ∣ b) (hn23b : ¬ 23 ∣ b) (hn29b : ¬ 29 ∣ b) (hn31b : ¬ 31 ∣ b) (hn37b : ¬ 37 ∣ b) (hn41b : ¬ 41 ∣ b) 
    (h3n : 3 ∣ b*q)
    (bound : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient)
    (many : 4 < (b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2*n := by
  let n := b*q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h11mem : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11b, bp⟩
  have hq11 : 11 < q := largest 11 h11mem
  have h3b : 3 ∣ b := by
    rcases Nat.prime_three.dvd_mul.mp h3n with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have h3eq_b : b.factorization 3 = 1 := by
    have := (Nat.prime_three.dvd_iff_one_le_factorization bp).mp h3b; omega
  have h5n : ¬ 5 ∣ n := by
    intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h5 | h5q
    · exact h5b h5
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q; linarith
  have hq_ne13 : q ≠ 13 := by
    intro h; subst h
    have hsub : n.primeFactors ⊆ {3, 7, 11, 13} := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with hpb | hpq
      · have hlt := largest p (Nat.mem_primeFactors.mpr ⟨hpr, hpb, bp⟩)
        obtain ⟨k, hk⟩ := odd.of_dvd_nat hdvd
        have hne5 : p ≠ 5 := fun h => h5b (h ▸ hpb)
        have hne9 : p ≠ 9 := fun h => by subst h; exact absurd hpr (by decide)
        have := hpr.one_lt
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp hpq
        simp [this]
    have hle := Finset.card_le_card hsub
    dsimp only [n] at hle
    have h4c : ({3, 7, 11, 13} : Finset ℕ).card ≤ 4 := by decide
    omega
  have h13n : ¬ 13 ∣ n := by
    intro h
    rcases (show Nat.Prime 13 by decide).dvd_mul.mp h with h13 | h13q
    · exact h13b h13
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h13q; exact hq_ne13 this.symm
  have h7n : 7 ∣ n := dvd_mul_of_dvd_left h7b _
  have h11n : 11 ∣ n := dvd_mul_of_dvd_left h11b _
  obtain ⟨xs, coords, h17⟩ := primeCoordinates_231 odd h3n h5n h7n h11n h13n
  have h3eq' : n.factorization 3 = 1 := by
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have : 3 ≠ q := by omega
    simpa [this, this.symm] using h3eq_b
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
        (hq.dvd_iff_one_le_factorization np.ne').mpr factorQ.ge, np.ne'⟩, rfl⟩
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
  have tail : TailFits 17 xs := tailFits_of_sorted (by decide) h17 (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  obtain ⟨_, _, _, high, _, _⟩ := cofactor_facts hb hq hcop largest h7b bound abundant primitive h3eq' h7pos h11pos coords
  have len : 2 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons, List.length_cons, List.length_cons] at h
    dsimp only [n] at h
    omega
  cases xs with
  | nil => simp at len
  | cons x1 xs1 =>
    obtain ⟨p, i⟩ := x1
    cases xs1 with
    | nil => simp at len
    | cons x2 xs2 =>
      obtain ⟨v, j⟩ := x2
      cases xs2 with
      | nil =>
        exfalso
        obtain ⟨hp17, _, ppr, _, _, hvp, _, vpr, _, _, _⟩ := tail
        have hlim1 := powerSum_lt_lim p i ppr.one_lt
        have hlim2 := powerSum_lt_lim v j vpr.one_lt
        have h1 : 16 * powerSum p i < 17 * p^i := Nat.lt_of_mul_lt_mul_left (a := p - 1) (by
          have hp1 : 16 * p ≤ 17 * (p - 1) := by omega
          calc (p - 1) * (16 * powerSum p i) = 16 * ((p - 1) * powerSum p i) := by ring
            _ < 16 * (p * p^i) := Nat.mul_lt_mul_of_pos_left hlim1 (by decide)
            _ = (16 * p) * p^i := by ring
            _ ≤ (17 * (p - 1)) * p^i := Nat.mul_le_mul_right _ hp1
            _ = (p - 1) * (17 * p^i) := by ring)
        have h2 : 18 * powerSum v j < 19 * v^j := Nat.lt_of_mul_lt_mul_left (a := v - 1) (by
          have hv1 : 18 * v ≤ 19 * (v - 1) := by omega
          calc (v - 1) * (18 * powerSum v j) = 18 * ((v - 1) * powerSum v j) := by ring
            _ < 18 * (v * v^j) := Nat.mul_lt_mul_of_pos_left hlim2 (by decide)
            _ = (18 * v) * v^j := by ring
            _ ≤ (19 * (v - 1)) * v^j := Nat.mul_le_mul_right _ hv1
            _ = (v - 1) * (19 * v^j) := by ring)
        change 90 * (p^i * (v^j * 1)) < 77 * (powerSum p i * (powerSum v j * 1)) at high
        simp only [mul_one] at high
        have h12 : (16 * powerSum p i) * (18 * powerSum v j) < (17 * p^i) * (19 * v^j) :=
          Nat.mul_lt_mul'' h1 h2
        have h12' : 288 * (powerSum p i * powerSum v j) < 323 * (p^i * v^j) := by
          convert h12 using 1 <;> ring
        omega
      | cons x3 xs3 =>
        obtain ⟨t, e⟩ := x3
        have hp_eq : p = 17 := by
          have h17n : 17 ∣ n := dvd_mul_of_dvd_left h17b _
          have h17mem : (17, n.factorization 17) ∈ (p, i) :: (v, j) :: (t, e) :: xs3 := by
            have h : (17, n.factorization 17) ∈ primeCoordinates n :=
              mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h17n, np.ne'⟩, rfl⟩
            rw [coords] at h
            rcases List.mem_cons.mp h with h | h
            · exact absurd (congrArg Prod.fst h) (by simp)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd (congrArg Prod.fst h) (by simp)
              · rcases List.mem_cons.mp h with h | h
                · exact absurd (congrArg Prod.fst h) (by simp)
                · exact h
          rcases List.mem_cons.mp h17mem with h | h
          · exact (congrArg Prod.fst h).symm
          · have hp17 : 17 ≤ p := tail.1
            have hlt : p < 17 := (List.pairwise_cons.mp sorted).1 _ h
            clear h7b h11b h17b h3n; omega
        have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
        have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; linarith
        have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) List.mem_cons_self
        have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hvb : v ∣ b := by
          have hvmem : (v, j) ∈ primeCoordinates n := by
            rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hvn : v ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hvmem).1
          rcases hvpr.dvd_mul.mp hvn with h | h
          · exact h
          · have := (Nat.prime_dvd_prime_iff_eq hvpr hq).mp h; linarith
        have hv_ne19 : v ≠ 19 := fun h => hn19b (h ▸ hvb)
        have hv_ne23 : v ≠ 23 := fun h => hn23b (h ▸ hvb)
        have hv_ne29 : v ≠ 29 := fun h => hn29b (h ▸ hvb)
        have hv_ne31 : v ≠ 31 := fun h => hn31b (h ▸ hvb)
        have hv_ne37 : v ≠ 37 := fun h => hn37b (h ▸ hvb)
        have hv_ne41 : v ≠ 41 := fun h => hn41b (h ▸ hvb)
        have : v ≠ 18 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 20 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 21 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 22 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 24 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 25 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 26 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 27 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 28 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 30 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 32 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 33 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 34 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 35 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 36 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 38 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 39 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 40 := fun h => by subst h; exact absurd hvpr (by decide)
        have : v ≠ 42 := fun h => by subst h; exact absurd hvpr (by decide)
        have hv_ge : 43 ≤ v := by clear h7b h11b h17b h3n; omega
        exact select_case certificate hb hq hcop largest h7b h3eq' h7pos h11pos bound odd abundant primitive coords tail hp_eq hv_ge single

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_43_pl : PLift (Seeded case17_43) := ⟨
  start (g:=30) (k:=105) (n:=54826) (last:=43)
    (L:=[1, 3, 7, 11, 17, 21, 33, 43]) (D:=[51, 77, 119, 129, 187, 231, 301, 357, 473, 561, 731, 903, 1309, 1419, 2193, 3311, 3927, 5117, 8041, 9933, 15351]) (by decide +kernel)⟩
theorem seed17_43 : Seeded case17_43 := seed17_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_43_1_pl : PLift (scanBoot1 case17_43 = true) := ⟨by decide +kernel⟩
theorem boot17_43_1 : scanBoot1 case17_43 = true := boot17_43_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_43_2_pl : PLift (scanBoot2 case17_43 = true) := ⟨by decide +kernel⟩
theorem boot17_43_2 : scanBoot2 case17_43 = true := boot17_43_2_pl.down

theorem boot17_43 : scanBoot case17_43 = true := powers_split boot17_43_1 boot17_43_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_2_1_pl : PLift (scanGap1 case17_43 2 = true) := ⟨by decide +kernel⟩
theorem gap17_43_2_1 : scanGap1 case17_43 2 = true := gap17_43_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_2_2_pl : PLift (scanGap2 case17_43 2 = true) := ⟨by decide +kernel⟩
theorem gap17_43_2_2 : scanGap2 case17_43 2 = true := gap17_43_2_2_pl.down

theorem gap17_43_2 : scanGap case17_43 2 = true := powers_split gap17_43_2_1 gap17_43_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_5_1_pl : PLift (scanGap1 case17_43 5 = true) := ⟨by decide +kernel⟩
theorem gap17_43_5_1 : scanGap1 case17_43 5 = true := gap17_43_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_5_2_pl : PLift (scanGap2 case17_43 5 = true) := ⟨by decide +kernel⟩
theorem gap17_43_5_2 : scanGap2 case17_43 5 = true := gap17_43_5_2_pl.down

theorem gap17_43_5 : scanGap case17_43 5 = true := powers_split gap17_43_5_1 gap17_43_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_6_1_pl : PLift (scanGap1 case17_43 6 = true) := ⟨by decide +kernel⟩
theorem gap17_43_6_1 : scanGap1 case17_43 6 = true := gap17_43_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_6_2_pl : PLift (scanGap2 case17_43 6 = true) := ⟨by decide +kernel⟩
theorem gap17_43_6_2 : scanGap2 case17_43 6 = true := gap17_43_6_2_pl.down

theorem gap17_43_6 : scanGap case17_43 6 = true := powers_split gap17_43_6_1 gap17_43_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_9_1_pl : PLift (scanGap1 case17_43 9 = true) := ⟨by decide +kernel⟩
theorem gap17_43_9_1 : scanGap1 case17_43 9 = true := gap17_43_9_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_9_2_pl : PLift (scanGap2 case17_43 9 = true) := ⟨by decide +kernel⟩
theorem gap17_43_9_2 : scanGap2 case17_43 9 = true := gap17_43_9_2_pl.down

theorem gap17_43_9 : scanGap case17_43 9 = true := powers_split gap17_43_9_1 gap17_43_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_13_1_pl : PLift (scanGap1 case17_43 13 = true) := ⟨by decide +kernel⟩
theorem gap17_43_13_1 : scanGap1 case17_43 13 = true := gap17_43_13_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_13_2_pl : PLift (scanGap2 case17_43 13 = true) := ⟨by decide +kernel⟩
theorem gap17_43_13_2 : scanGap2 case17_43 13 = true := gap17_43_13_2_pl.down

theorem gap17_43_13 : scanGap case17_43 13 = true := powers_split gap17_43_13_1 gap17_43_13_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_16_1_pl : PLift (scanGap1 case17_43 16 = true) := ⟨by decide +kernel⟩
theorem gap17_43_16_1 : scanGap1 case17_43 16 = true := gap17_43_16_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_16_2_pl : PLift (scanGap2 case17_43 16 = true) := ⟨by decide +kernel⟩
theorem gap17_43_16_2 : scanGap2 case17_43 16 = true := gap17_43_16_2_pl.down

theorem gap17_43_16 : scanGap case17_43 16 = true := powers_split gap17_43_16_1 gap17_43_16_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_23_1_pl : PLift (scanGap1 case17_43 23 = true) := ⟨by decide +kernel⟩
theorem gap17_43_23_1 : scanGap1 case17_43 23 = true := gap17_43_23_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_23_2_pl : PLift (scanGap2 case17_43 23 = true) := ⟨by decide +kernel⟩
theorem gap17_43_23_2 : scanGap2 case17_43 23 = true := gap17_43_23_2_pl.down

theorem gap17_43_23 : scanGap case17_43 23 = true := powers_split gap17_43_23_1 gap17_43_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_26_1_pl : PLift (scanGap1 case17_43 26 = true) := ⟨by decide +kernel⟩
theorem gap17_43_26_1 : scanGap1 case17_43 26 = true := gap17_43_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_26_2_pl : PLift (scanGap2 case17_43 26 = true) := ⟨by decide +kernel⟩
theorem gap17_43_26_2 : scanGap2 case17_43 26 = true := gap17_43_26_2_pl.down

theorem gap17_43_26 : scanGap case17_43 26 = true := powers_split gap17_43_26_1 gap17_43_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_30_1_pl : PLift (scanGap1 case17_43 30 = true) := ⟨by decide +kernel⟩
theorem gap17_43_30_1 : scanGap1 case17_43 30 = true := gap17_43_30_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_43_30_2_pl : PLift (scanGap2 case17_43 30 = true) := ⟨by decide +kernel⟩
theorem gap17_43_30_2 : scanGap2 case17_43 30 = true := gap17_43_30_2_pl.down

theorem gap17_43_30 : scanGap case17_43 30 = true := powers_split gap17_43_30_1 gap17_43_30_2

theorem scan17_43 : ScanOK case17_43 := ⟨boot17_43, fun z hz => by
  simp only [case17_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_43_2
  · exact gap17_43_5
  · exact gap17_43_6
  · exact gap17_43_9
  · exact gap17_43_13
  · exact gap17_43_16
  · exact gap17_43_23
  · exact gap17_43_26
  · exact gap17_43_30
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_47_pl : PLift (Seeded case17_47) := ⟨
  start (g:=30) (k:=237) (n:=59286) (last:=77)
    (L:=[1, 3, 7, 11, 17, 21, 33, 47, 51, 77]) (D:=[119, 141, 187, 231, 329, 357, 517, 561, 799, 987, 1309, 1551, 2397, 3619, 3927, 5593, 8789, 10857, 16779]) (by decide +kernel)⟩
theorem seed17_47 : Seeded case17_47 := seed17_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_47_1_pl : PLift (scanBoot1 case17_47 = true) := ⟨by decide +kernel⟩
theorem boot17_47_1 : scanBoot1 case17_47 = true := boot17_47_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_47_2_pl : PLift (scanBoot2 case17_47 = true) := ⟨by decide +kernel⟩
theorem boot17_47_2 : scanBoot2 case17_47 = true := boot17_47_2_pl.down

theorem boot17_47 : scanBoot case17_47 = true := powers_split boot17_47_1 boot17_47_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_2_1_pl : PLift (scanGap1 case17_47 2 = true) := ⟨by decide +kernel⟩
theorem gap17_47_2_1 : scanGap1 case17_47 2 = true := gap17_47_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_2_2_pl : PLift (scanGap2 case17_47 2 = true) := ⟨by decide +kernel⟩
theorem gap17_47_2_2 : scanGap2 case17_47 2 = true := gap17_47_2_2_pl.down

theorem gap17_47_2 : scanGap case17_47 2 = true := powers_split gap17_47_2_1 gap17_47_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_5_1_pl : PLift (scanGap1 case17_47 5 = true) := ⟨by decide +kernel⟩
theorem gap17_47_5_1 : scanGap1 case17_47 5 = true := gap17_47_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_5_2_pl : PLift (scanGap2 case17_47 5 = true) := ⟨by decide +kernel⟩
theorem gap17_47_5_2 : scanGap2 case17_47 5 = true := gap17_47_5_2_pl.down

theorem gap17_47_5 : scanGap case17_47 5 = true := powers_split gap17_47_5_1 gap17_47_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_6_L0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case17_47.q+1) 21 || (gap11 case17_47 6) 21 32) = true) := ⟨by decide +kernel⟩
theorem gap17_47_6_L0h1_2 : (Nat.ble ((10^21-1)/case17_47.q+1) 21 || (gap11 case17_47 6) 21 32) = true := gap17_47_6_L0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_6_L0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case17_47.q+1) 147 || (gap11 case17_47 6) 147 228) = true) := ⟨by decide +kernel⟩
theorem gap17_47_6_L0h1_4 : (Nat.ble ((10^21-1)/case17_47.q+1) 147 || (gap11 case17_47 6) 147 228) = true := gap17_47_6_L0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_6_L0h1_6_pl : PLift ((Nat.ble ((10^21-1)/case17_47.q+1) 1029 || (gap11 case17_47 6) 1029 1600) = true) := ⟨by decide +kernel⟩
theorem gap17_47_6_L0h1_6 : (Nat.ble ((10^21-1)/case17_47.q+1) 1029 || (gap11 case17_47 6) 1029 1600) = true := gap17_47_6_L0h1_6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_6_L0h2_7_pl : PLift (powLoop 7 ((10^21-1)/case17_47.q+1) (gap11 case17_47 6) 27 1029 1600 4 = true) := ⟨by decide +kernel⟩
theorem gap17_47_6_L0h2_7 : powLoop 7 ((10^21-1)/case17_47.q+1) (gap11 case17_47 6) 27 1029 1600 4 = true := gap17_47_6_L0h2_7_pl.down

theorem gap17_47_6_L0h2_5 : powLoop 7 ((10^21-1)/case17_47.q+1) (gap11 case17_47 6) 28 147 228 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_47_6_L0h1_6 gap17_47_6_L0h2_7

theorem gap17_47_6_L0h2_3 : powLoop 7 ((10^21-1)/case17_47.q+1) (gap11 case17_47 6) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_47_6_L0h1_4 gap17_47_6_L0h2_5

theorem gap17_47_6_top_1 : powLoop 7 ((10^21-1)/case17_47.q+1) (gap11 case17_47 6) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_47_6_L0h1_2 gap17_47_6_L0h2_3

theorem gap17_47_6 : scanGap case17_47 6 = true := gap17_47_6_top_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_9_1_pl : PLift (scanGap1 case17_47 9 = true) := ⟨by decide +kernel⟩
theorem gap17_47_9_1 : scanGap1 case17_47 9 = true := gap17_47_9_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_9_2_pl : PLift (scanGap2 case17_47 9 = true) := ⟨by decide +kernel⟩
theorem gap17_47_9_2 : scanGap2 case17_47 9 = true := gap17_47_9_2_pl.down

theorem gap17_47_9 : scanGap case17_47 9 = true := powers_split gap17_47_9_1 gap17_47_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_13_1_pl : PLift (scanGap1 case17_47 13 = true) := ⟨by decide +kernel⟩
theorem gap17_47_13_1 : scanGap1 case17_47 13 = true := gap17_47_13_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_13_2_pl : PLift (scanGap2 case17_47 13 = true) := ⟨by decide +kernel⟩
theorem gap17_47_13_2 : scanGap2 case17_47 13 = true := gap17_47_13_2_pl.down

theorem gap17_47_13 : scanGap case17_47 13 = true := powers_split gap17_47_13_1 gap17_47_13_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_16_1_pl : PLift (scanGap1 case17_47 16 = true) := ⟨by decide +kernel⟩
theorem gap17_47_16_1 : scanGap1 case17_47 16 = true := gap17_47_16_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_16_2_pl : PLift (scanGap2 case17_47 16 = true) := ⟨by decide +kernel⟩
theorem gap17_47_16_2 : scanGap2 case17_47 16 = true := gap17_47_16_2_pl.down

theorem gap17_47_16 : scanGap case17_47 16 = true := powers_split gap17_47_16_1 gap17_47_16_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_23_1_pl : PLift (scanGap1 case17_47 23 = true) := ⟨by decide +kernel⟩
theorem gap17_47_23_1 : scanGap1 case17_47 23 = true := gap17_47_23_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_23_2_pl : PLift (scanGap2 case17_47 23 = true) := ⟨by decide +kernel⟩
theorem gap17_47_23_2 : scanGap2 case17_47 23 = true := gap17_47_23_2_pl.down

theorem gap17_47_23 : scanGap case17_47 23 = true := powers_split gap17_47_23_1 gap17_47_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_26_1_pl : PLift (scanGap1 case17_47 26 = true) := ⟨by decide +kernel⟩
theorem gap17_47_26_1 : scanGap1 case17_47 26 = true := gap17_47_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_26_2_pl : PLift (scanGap2 case17_47 26 = true) := ⟨by decide +kernel⟩
theorem gap17_47_26_2 : scanGap2 case17_47 26 = true := gap17_47_26_2_pl.down

theorem gap17_47_26 : scanGap case17_47 26 = true := powers_split gap17_47_26_1 gap17_47_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_30_L0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case17_47.q+1) 21 || (gap11 case17_47 30) 21 32) = true) := ⟨by decide +kernel⟩
theorem gap17_47_30_L0h1_2 : (Nat.ble ((10^21-1)/case17_47.q+1) 21 || (gap11 case17_47 30) 21 32) = true := gap17_47_30_L0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_30_L0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case17_47.q+1) 147 || (gap11 case17_47 30) 147 228) = true) := ⟨by decide +kernel⟩
theorem gap17_47_30_L0h1_4 : (Nat.ble ((10^21-1)/case17_47.q+1) 147 || (gap11 case17_47 30) 147 228) = true := gap17_47_30_L0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_47_30_L0h2_5_pl : PLift (powLoop 7 ((10^21-1)/case17_47.q+1) (gap11 case17_47 30) 28 147 228 4 = true) := ⟨by decide +kernel⟩
theorem gap17_47_30_L0h2_5 : powLoop 7 ((10^21-1)/case17_47.q+1) (gap11 case17_47 30) 28 147 228 4 = true := gap17_47_30_L0h2_5_pl.down

theorem gap17_47_30_L0h2_3 : powLoop 7 ((10^21-1)/case17_47.q+1) (gap11 case17_47 30) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_47_30_L0h1_4 gap17_47_30_L0h2_5

theorem gap17_47_30_top_1 : powLoop 7 ((10^21-1)/case17_47.q+1) (gap11 case17_47 30) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_47_30_L0h1_2 gap17_47_30_L0h2_3

theorem gap17_47_30 : scanGap case17_47 30 = true := gap17_47_30_top_1

theorem scan17_47 : ScanOK case17_47 := ⟨boot17_47, fun z hz => by
  simp only [case17_47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_47_2
  · exact gap17_47_5
  · exact gap17_47_6
  · exact gap17_47_9
  · exact gap17_47_13
  · exact gap17_47_16
  · exact gap17_47_23
  · exact gap17_47_26
  · exact gap17_47_30
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_53_pl : PLift (Seeded case17_53) := ⟨
  start (g:=30) (k:=166) (n:=65976) (last:=53)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 53]) (D:=[77, 119, 159, 187, 231, 357, 371, 561, 583, 901, 1113, 1309, 1749, 2703, 3927, 4081, 6307, 9911, 12243, 18921]) (by decide +kernel)⟩
theorem seed17_53 : Seeded case17_53 := seed17_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_53_1_pl : PLift (scanBoot1 case17_53 = true) := ⟨by decide +kernel⟩
theorem boot17_53_1 : scanBoot1 case17_53 = true := boot17_53_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_53_2_pl : PLift (scanBoot2 case17_53 = true) := ⟨by decide +kernel⟩
theorem boot17_53_2 : scanBoot2 case17_53 = true := boot17_53_2_pl.down

theorem boot17_53 : scanBoot case17_53 = true := powers_split boot17_53_1 boot17_53_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_2_1_pl : PLift (scanGap1 case17_53 2 = true) := ⟨by decide +kernel⟩
theorem gap17_53_2_1 : scanGap1 case17_53 2 = true := gap17_53_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_2_2_pl : PLift (scanGap2 case17_53 2 = true) := ⟨by decide +kernel⟩
theorem gap17_53_2_2 : scanGap2 case17_53 2 = true := gap17_53_2_2_pl.down

theorem gap17_53_2 : scanGap case17_53 2 = true := powers_split gap17_53_2_1 gap17_53_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_5_1_pl : PLift (scanGap1 case17_53 5 = true) := ⟨by decide +kernel⟩
theorem gap17_53_5_1 : scanGap1 case17_53 5 = true := gap17_53_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_5_2_pl : PLift (scanGap2 case17_53 5 = true) := ⟨by decide +kernel⟩
theorem gap17_53_5_2 : scanGap2 case17_53 5 = true := gap17_53_5_2_pl.down

theorem gap17_53_5 : scanGap case17_53 5 = true := powers_split gap17_53_5_1 gap17_53_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_6_L0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case17_53.q+1) 21 || (gap11 case17_53 6) 21 32) = true) := ⟨by decide +kernel⟩
theorem gap17_53_6_L0h1_2 : (Nat.ble ((10^21-1)/case17_53.q+1) 21 || (gap11 case17_53 6) 21 32) = true := gap17_53_6_L0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_6_L0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case17_53.q+1) 147 || (gap11 case17_53 6) 147 228) = true) := ⟨by decide +kernel⟩
theorem gap17_53_6_L0h1_4 : (Nat.ble ((10^21-1)/case17_53.q+1) 147 || (gap11 case17_53 6) 147 228) = true := gap17_53_6_L0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_6_L0h2_5_pl : PLift (powLoop 7 ((10^21-1)/case17_53.q+1) (gap11 case17_53 6) 28 147 228 4 = true) := ⟨by decide +kernel⟩
theorem gap17_53_6_L0h2_5 : powLoop 7 ((10^21-1)/case17_53.q+1) (gap11 case17_53 6) 28 147 228 4 = true := gap17_53_6_L0h2_5_pl.down

theorem gap17_53_6_L0h2_3 : powLoop 7 ((10^21-1)/case17_53.q+1) (gap11 case17_53 6) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_53_6_L0h1_4 gap17_53_6_L0h2_5

theorem gap17_53_6_top_1 : powLoop 7 ((10^21-1)/case17_53.q+1) (gap11 case17_53 6) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_53_6_L0h1_2 gap17_53_6_L0h2_3

theorem gap17_53_6 : scanGap case17_53 6 = true := gap17_53_6_top_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_9_1_pl : PLift (scanGap1 case17_53 9 = true) := ⟨by decide +kernel⟩
theorem gap17_53_9_1 : scanGap1 case17_53 9 = true := gap17_53_9_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_9_2_pl : PLift (scanGap2 case17_53 9 = true) := ⟨by decide +kernel⟩
theorem gap17_53_9_2 : scanGap2 case17_53 9 = true := gap17_53_9_2_pl.down

theorem gap17_53_9 : scanGap case17_53 9 = true := powers_split gap17_53_9_1 gap17_53_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_13_1_pl : PLift (scanGap1 case17_53 13 = true) := ⟨by decide +kernel⟩
theorem gap17_53_13_1 : scanGap1 case17_53 13 = true := gap17_53_13_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_13_2_pl : PLift (scanGap2 case17_53 13 = true) := ⟨by decide +kernel⟩
theorem gap17_53_13_2 : scanGap2 case17_53 13 = true := gap17_53_13_2_pl.down

theorem gap17_53_13 : scanGap case17_53 13 = true := powers_split gap17_53_13_1 gap17_53_13_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_16_1_pl : PLift (scanGap1 case17_53 16 = true) := ⟨by decide +kernel⟩
theorem gap17_53_16_1 : scanGap1 case17_53 16 = true := gap17_53_16_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_16_2_pl : PLift (scanGap2 case17_53 16 = true) := ⟨by decide +kernel⟩
theorem gap17_53_16_2 : scanGap2 case17_53 16 = true := gap17_53_16_2_pl.down

theorem gap17_53_16 : scanGap case17_53 16 = true := powers_split gap17_53_16_1 gap17_53_16_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_23_1_pl : PLift (scanGap1 case17_53 23 = true) := ⟨by decide +kernel⟩
theorem gap17_53_23_1 : scanGap1 case17_53 23 = true := gap17_53_23_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_23_2_pl : PLift (scanGap2 case17_53 23 = true) := ⟨by decide +kernel⟩
theorem gap17_53_23_2 : scanGap2 case17_53 23 = true := gap17_53_23_2_pl.down

theorem gap17_53_23 : scanGap case17_53 23 = true := powers_split gap17_53_23_1 gap17_53_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_26_1_pl : PLift (scanGap1 case17_53 26 = true) := ⟨by decide +kernel⟩
theorem gap17_53_26_1 : scanGap1 case17_53 26 = true := gap17_53_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_26_2_pl : PLift (scanGap2 case17_53 26 = true) := ⟨by decide +kernel⟩
theorem gap17_53_26_2 : scanGap2 case17_53 26 = true := gap17_53_26_2_pl.down

theorem gap17_53_26 : scanGap case17_53 26 = true := powers_split gap17_53_26_1 gap17_53_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_30_L0h1_2_pl : PLift ((Nat.ble ((10^21-1)/case17_53.q+1) 21 || (gap11 case17_53 30) 21 32) = true) := ⟨by decide +kernel⟩
theorem gap17_53_30_L0h1_2 : (Nat.ble ((10^21-1)/case17_53.q+1) 21 || (gap11 case17_53 30) 21 32) = true := gap17_53_30_L0h1_2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_30_L0h1_4_pl : PLift ((Nat.ble ((10^21-1)/case17_53.q+1) 147 || (gap11 case17_53 30) 147 228) = true) := ⟨by decide +kernel⟩
theorem gap17_53_30_L0h1_4 : (Nat.ble ((10^21-1)/case17_53.q+1) 147 || (gap11 case17_53 30) 147 228) = true := gap17_53_30_L0h1_4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_53_30_L0h2_5_pl : PLift (powLoop 7 ((10^21-1)/case17_53.q+1) (gap11 case17_53 30) 28 147 228 4 = true) := ⟨by decide +kernel⟩
theorem gap17_53_30_L0h2_5 : powLoop 7 ((10^21-1)/case17_53.q+1) (gap11 case17_53 30) 28 147 228 4 = true := gap17_53_30_L0h2_5_pl.down

theorem gap17_53_30_L0h2_3 : powLoop 7 ((10^21-1)/case17_53.q+1) (gap11 case17_53 30) 29 21 32 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_53_30_L0h1_4 gap17_53_30_L0h2_5

theorem gap17_53_30_top_1 : powLoop 7 ((10^21-1)/case17_53.q+1) (gap11 case17_53 30) 30 3 4 4 = true :=
  powLoop_split_eq (by decide) (by decide) (by decide) gap17_53_30_L0h1_2 gap17_53_30_L0h2_3

theorem gap17_53_30 : scanGap case17_53 30 = true := gap17_53_30_top_1

theorem scan17_53 : ScanOK case17_53 := ⟨boot17_53, fun z hz => by
  simp only [case17_53, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_53_2
  · exact gap17_53_5
  · exact gap17_53_6
  · exact gap17_53_9
  · exact gap17_53_13
  · exact gap17_53_16
  · exact gap17_53_23
  · exact gap17_53_26
  · exact gap17_53_30
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_59_pl : PLift (Seeded case17_59) := ⟨
  start (g:=30) (k:=172) (n:=72666) (last:=59)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 59]) (D:=[77, 119, 177, 187, 231, 357, 413, 561, 649, 1003, 1239, 1309, 1947, 3009, 3927, 4543, 7021, 11033, 13629, 21063]) (by decide +kernel)⟩
theorem seed17_59 : Seeded case17_59 := seed17_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_59_1_pl : PLift (scanBoot1 case17_59 = true) := ⟨by decide +kernel⟩
theorem boot17_59_1 : scanBoot1 case17_59 = true := boot17_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_59_2_pl : PLift (scanBoot2 case17_59 = true) := ⟨by decide +kernel⟩
theorem boot17_59_2 : scanBoot2 case17_59 = true := boot17_59_2_pl.down

theorem boot17_59 : scanBoot case17_59 = true := powers_split boot17_59_1 boot17_59_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_2_1_pl : PLift (scanGap1 case17_59 2 = true) := ⟨by decide +kernel⟩
theorem gap17_59_2_1 : scanGap1 case17_59 2 = true := gap17_59_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_2_2_pl : PLift (scanGap2 case17_59 2 = true) := ⟨by decide +kernel⟩
theorem gap17_59_2_2 : scanGap2 case17_59 2 = true := gap17_59_2_2_pl.down

theorem gap17_59_2 : scanGap case17_59 2 = true := powers_split gap17_59_2_1 gap17_59_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_5_1_pl : PLift (scanGap1 case17_59 5 = true) := ⟨by decide +kernel⟩
theorem gap17_59_5_1 : scanGap1 case17_59 5 = true := gap17_59_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_5_2_pl : PLift (scanGap2 case17_59 5 = true) := ⟨by decide +kernel⟩
theorem gap17_59_5_2 : scanGap2 case17_59 5 = true := gap17_59_5_2_pl.down

theorem gap17_59_5 : scanGap case17_59 5 = true := powers_split gap17_59_5_1 gap17_59_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_6_1_pl : PLift (scanGap1 case17_59 6 = true) := ⟨by decide +kernel⟩
theorem gap17_59_6_1 : scanGap1 case17_59 6 = true := gap17_59_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_6_2_pl : PLift (scanGap2 case17_59 6 = true) := ⟨by decide +kernel⟩
theorem gap17_59_6_2 : scanGap2 case17_59 6 = true := gap17_59_6_2_pl.down

theorem gap17_59_6 : scanGap case17_59 6 = true := powers_split gap17_59_6_1 gap17_59_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_9_1_pl : PLift (scanGap1 case17_59 9 = true) := ⟨by decide +kernel⟩
theorem gap17_59_9_1 : scanGap1 case17_59 9 = true := gap17_59_9_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_9_2_pl : PLift (scanGap2 case17_59 9 = true) := ⟨by decide +kernel⟩
theorem gap17_59_9_2 : scanGap2 case17_59 9 = true := gap17_59_9_2_pl.down

theorem gap17_59_9 : scanGap case17_59 9 = true := powers_split gap17_59_9_1 gap17_59_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_13_1_pl : PLift (scanGap1 case17_59 13 = true) := ⟨by decide +kernel⟩
theorem gap17_59_13_1 : scanGap1 case17_59 13 = true := gap17_59_13_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_13_2_pl : PLift (scanGap2 case17_59 13 = true) := ⟨by decide +kernel⟩
theorem gap17_59_13_2 : scanGap2 case17_59 13 = true := gap17_59_13_2_pl.down

theorem gap17_59_13 : scanGap case17_59 13 = true := powers_split gap17_59_13_1 gap17_59_13_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_16_1_pl : PLift (scanGap1 case17_59 16 = true) := ⟨by decide +kernel⟩
theorem gap17_59_16_1 : scanGap1 case17_59 16 = true := gap17_59_16_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_16_2_pl : PLift (scanGap2 case17_59 16 = true) := ⟨by decide +kernel⟩
theorem gap17_59_16_2 : scanGap2 case17_59 16 = true := gap17_59_16_2_pl.down

theorem gap17_59_16 : scanGap case17_59 16 = true := powers_split gap17_59_16_1 gap17_59_16_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_23_1_pl : PLift (scanGap1 case17_59 23 = true) := ⟨by decide +kernel⟩
theorem gap17_59_23_1 : scanGap1 case17_59 23 = true := gap17_59_23_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_23_2_pl : PLift (scanGap2 case17_59 23 = true) := ⟨by decide +kernel⟩
theorem gap17_59_23_2 : scanGap2 case17_59 23 = true := gap17_59_23_2_pl.down

theorem gap17_59_23 : scanGap case17_59 23 = true := powers_split gap17_59_23_1 gap17_59_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_26_1_pl : PLift (scanGap1 case17_59 26 = true) := ⟨by decide +kernel⟩
theorem gap17_59_26_1 : scanGap1 case17_59 26 = true := gap17_59_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_26_2_pl : PLift (scanGap2 case17_59 26 = true) := ⟨by decide +kernel⟩
theorem gap17_59_26_2 : scanGap2 case17_59 26 = true := gap17_59_26_2_pl.down

theorem gap17_59_26 : scanGap case17_59 26 = true := powers_split gap17_59_26_1 gap17_59_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_30_1_pl : PLift (scanGap1 case17_59 30 = true) := ⟨by decide +kernel⟩
theorem gap17_59_30_1 : scanGap1 case17_59 30 = true := gap17_59_30_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_59_30_2_pl : PLift (scanGap2 case17_59 30 = true) := ⟨by decide +kernel⟩
theorem gap17_59_30_2 : scanGap2 case17_59 30 = true := gap17_59_30_2_pl.down

theorem gap17_59_30 : scanGap case17_59 30 = true := powers_split gap17_59_30_1 gap17_59_30_2

theorem scan17_59 : ScanOK case17_59 := ⟨boot17_59, fun z hz => by
  simp only [case17_59, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_59_2
  · exact gap17_59_5
  · exact gap17_59_6
  · exact gap17_59_9
  · exact gap17_59_13
  · exact gap17_59_16
  · exact gap17_59_23
  · exact gap17_59_26
  · exact gap17_59_30
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_61_pl : PLift (Seeded case17_61) := ⟨
  start (g:=67) (k:=214) (n:=74859) (last:=77)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 61, 77]) (D:=[119, 183, 187, 231, 357, 427, 561, 671, 1037, 1281, 1309, 2013, 3111, 3927, 4697, 7259, 11407, 14091, 21777]) (by decide +kernel)⟩
theorem seed17_61 : Seeded case17_61 := seed17_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_61_1_pl : PLift (scanBoot1 case17_61 = true) := ⟨by decide +kernel⟩
theorem boot17_61_1 : scanBoot1 case17_61 = true := boot17_61_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_61_2_pl : PLift (scanBoot2 case17_61 = true) := ⟨by decide +kernel⟩
theorem boot17_61_2 : scanBoot2 case17_61 = true := boot17_61_2_pl.down

theorem boot17_61 : scanBoot case17_61 = true := powers_split boot17_61_1 boot17_61_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_2_1_pl : PLift (scanGap1 case17_61 2 = true) := ⟨by decide +kernel⟩
theorem gap17_61_2_1 : scanGap1 case17_61 2 = true := gap17_61_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_2_2_pl : PLift (scanGap2 case17_61 2 = true) := ⟨by decide +kernel⟩
theorem gap17_61_2_2 : scanGap2 case17_61 2 = true := gap17_61_2_2_pl.down

theorem gap17_61_2 : scanGap case17_61 2 = true := powers_split gap17_61_2_1 gap17_61_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_5_1_pl : PLift (scanGap1 case17_61 5 = true) := ⟨by decide +kernel⟩
theorem gap17_61_5_1 : scanGap1 case17_61 5 = true := gap17_61_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_5_2_pl : PLift (scanGap2 case17_61 5 = true) := ⟨by decide +kernel⟩
theorem gap17_61_5_2 : scanGap2 case17_61 5 = true := gap17_61_5_2_pl.down

theorem gap17_61_5 : scanGap case17_61 5 = true := powers_split gap17_61_5_1 gap17_61_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_6_1_pl : PLift (scanGap1 case17_61 6 = true) := ⟨by decide +kernel⟩
theorem gap17_61_6_1 : scanGap1 case17_61 6 = true := gap17_61_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_6_2_pl : PLift (scanGap2 case17_61 6 = true) := ⟨by decide +kernel⟩
theorem gap17_61_6_2 : scanGap2 case17_61 6 = true := gap17_61_6_2_pl.down

theorem gap17_61_6 : scanGap case17_61 6 = true := powers_split gap17_61_6_1 gap17_61_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_9_1_pl : PLift (scanGap1 case17_61 9 = true) := ⟨by decide +kernel⟩
theorem gap17_61_9_1 : scanGap1 case17_61 9 = true := gap17_61_9_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_9_2_pl : PLift (scanGap2 case17_61 9 = true) := ⟨by decide +kernel⟩
theorem gap17_61_9_2 : scanGap2 case17_61 9 = true := gap17_61_9_2_pl.down

theorem gap17_61_9 : scanGap case17_61 9 = true := powers_split gap17_61_9_1 gap17_61_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_13_1_pl : PLift (scanGap1 case17_61 13 = true) := ⟨by decide +kernel⟩
theorem gap17_61_13_1 : scanGap1 case17_61 13 = true := gap17_61_13_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_13_2_pl : PLift (scanGap2 case17_61 13 = true) := ⟨by decide +kernel⟩
theorem gap17_61_13_2 : scanGap2 case17_61 13 = true := gap17_61_13_2_pl.down

theorem gap17_61_13 : scanGap case17_61 13 = true := powers_split gap17_61_13_1 gap17_61_13_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_16_1_pl : PLift (scanGap1 case17_61 16 = true) := ⟨by decide +kernel⟩
theorem gap17_61_16_1 : scanGap1 case17_61 16 = true := gap17_61_16_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_16_2_pl : PLift (scanGap2 case17_61 16 = true) := ⟨by decide +kernel⟩
theorem gap17_61_16_2 : scanGap2 case17_61 16 = true := gap17_61_16_2_pl.down

theorem gap17_61_16 : scanGap case17_61 16 = true := powers_split gap17_61_16_1 gap17_61_16_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_23_1_pl : PLift (scanGap1 case17_61 23 = true) := ⟨by decide +kernel⟩
theorem gap17_61_23_1 : scanGap1 case17_61 23 = true := gap17_61_23_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_23_2_pl : PLift (scanGap2 case17_61 23 = true) := ⟨by decide +kernel⟩
theorem gap17_61_23_2 : scanGap2 case17_61 23 = true := gap17_61_23_2_pl.down

theorem gap17_61_23 : scanGap case17_61 23 = true := powers_split gap17_61_23_1 gap17_61_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_26_1_pl : PLift (scanGap1 case17_61 26 = true) := ⟨by decide +kernel⟩
theorem gap17_61_26_1 : scanGap1 case17_61 26 = true := gap17_61_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_26_2_pl : PLift (scanGap2 case17_61 26 = true) := ⟨by decide +kernel⟩
theorem gap17_61_26_2 : scanGap2 case17_61 26 = true := gap17_61_26_2_pl.down

theorem gap17_61_26 : scanGap case17_61 26 = true := powers_split gap17_61_26_1 gap17_61_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_30_1_pl : PLift (scanGap1 case17_61 30 = true) := ⟨by decide +kernel⟩
theorem gap17_61_30_1 : scanGap1 case17_61 30 = true := gap17_61_30_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_30_2_pl : PLift (scanGap2 case17_61 30 = true) := ⟨by decide +kernel⟩
theorem gap17_61_30_2 : scanGap2 case17_61 30 = true := gap17_61_30_2_pl.down

theorem gap17_61_30 : scanGap case17_61 30 = true := powers_split gap17_61_30_1 gap17_61_30_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_67_1_pl : PLift (scanGap1 case17_61 67 = true) := ⟨by decide +kernel⟩
theorem gap17_61_67_1 : scanGap1 case17_61 67 = true := gap17_61_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_61_67_2_pl : PLift (scanGap2 case17_61 67 = true) := ⟨by decide +kernel⟩
theorem gap17_61_67_2 : scanGap2 case17_61 67 = true := gap17_61_67_2_pl.down

theorem gap17_61_67 : scanGap case17_61 67 = true := powers_split gap17_61_67_1 gap17_61_67_2

theorem scan17_61 : ScanOK case17_61 := ⟨boot17_61, fun z hz => by
  simp only [case17_61, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_61_2
  · exact gap17_61_5
  · exact gap17_61_6
  · exact gap17_61_9
  · exact gap17_61_13
  · exact gap17_61_16
  · exact gap17_61_23
  · exact gap17_61_26
  · exact gap17_61_30
  · exact gap17_61_67
⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def seed17_67_pl : PLift (Seeded case17_67) := ⟨
  start (g:=30) (k:=180) (n:=81586) (last:=67)
    (L:=[1, 3, 7, 11, 17, 21, 33, 51, 67]) (D:=[77, 119, 187, 201, 231, 357, 469, 561, 737, 1139, 1309, 1407, 2211, 3417, 3927, 5159, 7973, 12529, 15477, 23919]) (by decide +kernel)⟩
theorem seed17_67 : Seeded case17_67 := seed17_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_67_1_pl : PLift (scanBoot1 case17_67 = true) := ⟨by decide +kernel⟩
theorem boot17_67_1 : scanBoot1 case17_67 = true := boot17_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def boot17_67_2_pl : PLift (scanBoot2 case17_67 = true) := ⟨by decide +kernel⟩
theorem boot17_67_2 : scanBoot2 case17_67 = true := boot17_67_2_pl.down

theorem boot17_67 : scanBoot case17_67 = true := powers_split boot17_67_1 boot17_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_2_1_pl : PLift (scanGap1 case17_67 2 = true) := ⟨by decide +kernel⟩
theorem gap17_67_2_1 : scanGap1 case17_67 2 = true := gap17_67_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_2_2_pl : PLift (scanGap2 case17_67 2 = true) := ⟨by decide +kernel⟩
theorem gap17_67_2_2 : scanGap2 case17_67 2 = true := gap17_67_2_2_pl.down

theorem gap17_67_2 : scanGap case17_67 2 = true := powers_split gap17_67_2_1 gap17_67_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_5_1_pl : PLift (scanGap1 case17_67 5 = true) := ⟨by decide +kernel⟩
theorem gap17_67_5_1 : scanGap1 case17_67 5 = true := gap17_67_5_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_5_2_pl : PLift (scanGap2 case17_67 5 = true) := ⟨by decide +kernel⟩
theorem gap17_67_5_2 : scanGap2 case17_67 5 = true := gap17_67_5_2_pl.down

theorem gap17_67_5 : scanGap case17_67 5 = true := powers_split gap17_67_5_1 gap17_67_5_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_6_1_pl : PLift (scanGap1 case17_67 6 = true) := ⟨by decide +kernel⟩
theorem gap17_67_6_1 : scanGap1 case17_67 6 = true := gap17_67_6_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_6_2_pl : PLift (scanGap2 case17_67 6 = true) := ⟨by decide +kernel⟩
theorem gap17_67_6_2 : scanGap2 case17_67 6 = true := gap17_67_6_2_pl.down

theorem gap17_67_6 : scanGap case17_67 6 = true := powers_split gap17_67_6_1 gap17_67_6_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_9_1_pl : PLift (scanGap1 case17_67 9 = true) := ⟨by decide +kernel⟩
theorem gap17_67_9_1 : scanGap1 case17_67 9 = true := gap17_67_9_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_9_2_pl : PLift (scanGap2 case17_67 9 = true) := ⟨by decide +kernel⟩
theorem gap17_67_9_2 : scanGap2 case17_67 9 = true := gap17_67_9_2_pl.down

theorem gap17_67_9 : scanGap case17_67 9 = true := powers_split gap17_67_9_1 gap17_67_9_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_13_1_pl : PLift (scanGap1 case17_67 13 = true) := ⟨by decide +kernel⟩
theorem gap17_67_13_1 : scanGap1 case17_67 13 = true := gap17_67_13_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_13_2_pl : PLift (scanGap2 case17_67 13 = true) := ⟨by decide +kernel⟩
theorem gap17_67_13_2 : scanGap2 case17_67 13 = true := gap17_67_13_2_pl.down

theorem gap17_67_13 : scanGap case17_67 13 = true := powers_split gap17_67_13_1 gap17_67_13_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_16_1_pl : PLift (scanGap1 case17_67 16 = true) := ⟨by decide +kernel⟩
theorem gap17_67_16_1 : scanGap1 case17_67 16 = true := gap17_67_16_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_16_2_pl : PLift (scanGap2 case17_67 16 = true) := ⟨by decide +kernel⟩
theorem gap17_67_16_2 : scanGap2 case17_67 16 = true := gap17_67_16_2_pl.down

theorem gap17_67_16 : scanGap case17_67 16 = true := powers_split gap17_67_16_1 gap17_67_16_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_23_1_pl : PLift (scanGap1 case17_67 23 = true) := ⟨by decide +kernel⟩
theorem gap17_67_23_1 : scanGap1 case17_67 23 = true := gap17_67_23_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_23_2_pl : PLift (scanGap2 case17_67 23 = true) := ⟨by decide +kernel⟩
theorem gap17_67_23_2 : scanGap2 case17_67 23 = true := gap17_67_23_2_pl.down

theorem gap17_67_23 : scanGap case17_67 23 = true := powers_split gap17_67_23_1 gap17_67_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_26_1_pl : PLift (scanGap1 case17_67 26 = true) := ⟨by decide +kernel⟩
theorem gap17_67_26_1 : scanGap1 case17_67 26 = true := gap17_67_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_26_2_pl : PLift (scanGap2 case17_67 26 = true) := ⟨by decide +kernel⟩
theorem gap17_67_26_2 : scanGap2 case17_67 26 = true := gap17_67_26_2_pl.down

theorem gap17_67_26 : scanGap case17_67 26 = true := powers_split gap17_67_26_1 gap17_67_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_30_1_pl : PLift (scanGap1 case17_67 30 = true) := ⟨by decide +kernel⟩
theorem gap17_67_30_1 : scanGap1 case17_67 30 = true := gap17_67_30_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def gap17_67_30_2_pl : PLift (scanGap2 case17_67 30 = true) := ⟨by decide +kernel⟩
theorem gap17_67_30_2 : scanGap2 case17_67 30 = true := gap17_67_30_2_pl.down

theorem gap17_67_30 : scanGap case17_67 30 = true := powers_split gap17_67_30_1 gap17_67_30_2

theorem scan17_67 : ScanOK case17_67 := ⟨boot17_67, fun z hz => by
  simp only [case17_67, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap17_67_2
  · exact gap17_67_5
  · exact gap17_67_6
  · exact gap17_67_9
  · exact gap17_67_13
  · exact gap17_67_16
  · exact gap17_67_23
  · exact gap17_67_26
  · exact gap17_67_30
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed17_43, scan17_43⟩, ⟨⟨seed17_47, scan17_47⟩, ⟨⟨seed17_53, scan17_53⟩, ⟨⟨seed17_59, scan17_59⟩, ⟨⟨seed17_61, scan17_61⟩, ⟨⟨seed17_67, scan17_67⟩, by simp⟩⟩⟩⟩⟩⟩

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

end OMA.ThreeSevenElevenNoThirteenChild3

theorem omaChildProof3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro b q h3le h5b h7b h11b h13b h17b hn19b hn23b hn29b hn31b hn37b hn41b hb hq _hq3 hcop largest _n bound odd abundant primitive h3n many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeSevenElevenNoThirteenChild3.filtered abundant (OMA.ThreeSevenElevenNoThirteenChild3.represent OMA.ThreeSevenElevenNoThirteenChild3.verified
    b q hb hq hcop largest h3le h5b h7b h11b h13b h17b hn19b hn23b hn29b hn31b hn37b hn41b h3n bound odd abundant primitive card)

end

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
