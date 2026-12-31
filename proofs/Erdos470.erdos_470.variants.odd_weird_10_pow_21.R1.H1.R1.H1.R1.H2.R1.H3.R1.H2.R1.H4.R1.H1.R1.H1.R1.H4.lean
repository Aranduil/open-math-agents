import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Split V5.H1.R1.H4 (5|b, 7..13 nmid b) by 17, 19, 23.

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1

open Finset ArithmeticFunction

-- 17 | b.
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 5 → 5 ∣ b →
    ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b →
    17 ∣ b →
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

-- 17 nmid b and 19 | b.
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 5 → 5 ∣ b →
    ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b →
    ¬ 17 ∣ b → 19 ∣ b →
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

-- 17 nmid b, 19 nmid b, and 23 | b.
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 5 → 5 ∣ b →
    ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b →
    ¬ 17 ∣ b → ¬ 19 ∣ b → 23 ∣ b →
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

-- 17 nmid b, 19 nmid b, and 23 nmid b.
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 5 → 5 ∣ b →
    ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b →
    ¬ 17 ∣ b → ¬ 19 ∣ b → ¬ 23 ∣ b →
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
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro f1 f2 f3 f4 b q h1 h2 h3 h4 h5
  by_cases d1 : 17 ∣ b
  · exact f1 b q h1 h2 h3 h4 h5 d1
  · by_cases d2 : 19 ∣ b
    · exact f2 b q h1 h2 h3 h4 h5 d1 d2
    · by_cases d3 : 23 ∣ b
      · exact f3 b q h1 h2 h3 h4 h5 d1 d2 d3
      · exact f4 b q h1 h2 h3 h4 h5 d1 d2 d3

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1: v_3=5, 5∣b
-- Adapted under Apache-2.0 from merged upstream proofs Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1, H2.R1.H1.R1.H1, and H3.R1.H3
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/-! The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 126500000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.ThreeHighSingle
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
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, minRem, q, m, s => step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def isTight (C : Case) : Bool :=
  C.gaps.all fun z => decide (z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps)

def caseMult (C : Case) : ℕ := if isTight C then 16 else 48

def caseMinM (C : Case) : ℕ := if isTight C then 8505 else 13365

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 126500000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (126500000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 126500000000 m s (bootstrap minM mult i (t+2)))


theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa using h2
  | succ a ih =>
    simp only [Nat.succ_add, testOdd, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 ?_⟩
    simpa only [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2

theorem bootstrap_unfold {minM mult i b m s : ℕ}
    (hhead : (Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hrange : testRange b (min (126500000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) (fun t =>
      !(rough t) || powers t 126500000000 m s (bootstrap minM mult i (t+2))) = true) :
    bootstrap minM mult (i+1) b m s = true := by
  simp only [bootstrap, hhead, hrange, Bool.and_true, Bool.or_true]

theorem walk_unfold {z k minRem q m s : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hrange : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 12) (fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))) = true) :
    walk z (k+1) minRem q m s = true := by
  simp only [walk, step, hhead, hrange, Bool.and_true, Bool.or_true]

def scanBoot (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 5) fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s) 29 (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) (powerSum 3 5)

def scanGap (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 5) fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s) 29 (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) (powerSum 3 5)

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true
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
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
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
      simp only [List.length_nil] at hmin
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

theorem bootstrap_bound {minM mult b m s i : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<126500000000) : minM ≤ m ∧ (s+1152≤2*m ∨ mult * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {minM mult b m s i t e : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<126500000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
    (le : m*t^e<126500000000) : bootstrap minM mult (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have ub : t≤126500000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 243*C.p*C.q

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
  lower : 5 ≤ C.p ∧ 7 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (5 ≤ C.p ∧ 7 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,C.p,C.q], bankOK ((L++D).take 10) C.base p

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
    (mem : p ∈ [3,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 1215*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 303≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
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

private theorem tight_reserve {C : Case} {p B : ℕ} (sc : Scaled C B)
    (hp : p.Prime) (ht : isTight C = true) (pl : C.q+2≤p)
    (size : 16*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  have htg : ∀ z ∈ C.gaps, z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps := by
    intro z hz
    have h := List.all_eq_true.mp ht z hz
    simpa [decide_eq_true_eq] using h
  intro z le
  have ub : 4 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i, hi, out⟩ : ∃ i ∈ List.range 2, z/p - 3 + i ∉ C.gaps := by
    by_cases h : z/p - 3 ∈ C.gaps
    · exact ⟨1, by decide, (htg _ h).2⟩
    · exact ⟨0, by decide, h⟩
  have hi' := List.mem_range.mp hi
  have vmin : 2 * p ≤ (3 - i) * p := Nat.mul_le_mul_right p (by omega)
  have vmax : (3 - i) * p ≤ 3 * p := Nat.mul_le_mul_right p (by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n, hbn, cov⟩ := sc
  have htiny : ∀ w ∈ C.gaps, w < 2 * p := fun w hw => by have := (htg w hw).1; omega
  obtain ⟨T, sub, eq⟩ := cov (z%p + (3 - i)*p) (by omega) (fun h => by have := htiny _ h; omega)
  refine ⟨3 - i, by omega, ?_, T, sub, ?_, eq⟩
  · rwa [show z/p - (3 - i) = z/p - 3 + i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : caseMinM C ≤ B ∧ caseMult C * p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases ht : isTight C = true
  · have hmult : caseMult C = 16 := by simp [caseMult, ht]
    rw [hmult] at size
    exact tight_reserve sc hp ht pl size.2 nd
  · have hmult : caseMult C = 48 := by simp [caseMult, ht]
    have hmin : caseMinM C = 13365 := by simp [caseMinM, ht]
    rw [hmult, hmin] at size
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

def case5_17 : Case := ⟨5,17,[2, 7, 11]⟩
def casesList := [case5_17]


theorem width {minM mult m s t e b i : ℕ} {xs : Coordinates}
    (hmin : minM ≤ 13365) (hmult : mult ≤ 16)
    (ok : m<126500000000 → bootstrap minM mult i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : minM ≤ m ∧ mult*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : minM ≤ m := by
    by_cases h : m < 126500000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<126500000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans ((Nat.mul_le_mul_right t hmult).trans (Nat.mul_le_mul_left 16 t1)))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have h48 : m < 16 * t := bad.trans_le (Nat.mul_le_mul_right t hmult)
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : mult * t ≤ mult * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left mult cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (ht : isTight C = true) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 126500000000 ≤ m*9^i) (ok : m<126500000000 → bootstrap (caseMinM C) (caseMult C) i b m s = true)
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
    have hminC : caseMinM C ≤ 13365 := by unfold caseMinM; split <;> decide
    have hmultC : caseMult C ≤ 16 := by simp only [caseMult, ht, ↓reduceIte]; decide
    have w := width hminC hmultC ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 126500000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<126500000000 → bootstrap (caseMinM C) (caseMult C) (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 12, 2 ≤ r ∧
    a*b*pMin c r ≤ 4115226337448559670 ∧
    4*((a-1)*(b-1)*pDen c r) < 3*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 2 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 4115226337448559670)
    (hi : 4*number ((p,i)::(q,j)::xs) < 3*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (pMin_le fit)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (4:ℚ)/3 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 3]; exact hi : 4*number ys < divisorSum ys*3)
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
  have ub : (4:ℚ)/3 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (3:ℚ)] at ub
  exact_mod_cast ub


theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega
theorem cofactor_facts {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 5≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    n = 3^(n.factorization 3)*number xs ∧
    0 < number xs ∧ number xs ≤ 4115226337448559670 ∧ 4*number xs < 3*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = powerSum 3 (n.factorization 3)*divisorSum xs ∧
    4*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let a := n.factorization 3
  have a9 : 5≤a := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have g := powerSum_three a
  have gp := powerSum_three (a-1)
  rw [show a-1+1=a by omega] at gp
  rw [pow_succ] at g
  rw [powRel] at gp
  have low : 4*number xs<3*divisorSum xs := by
    by_contra! bad
    have v := Nat.mul_le_mul_left (3^a) bad
    have eq := congrArg (fun z => z*divisorSum xs) g
    nlinarith
  have powCap : 243 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0<3) a9
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  have small : divisorSum xs < 2*number xs := by
    apply (deficient_iff_divisorSum_lt validTail).mp
    apply hprim
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨dvd_mul_left ..,by omega⟩
  refine ⟨nEq,mp,by norm_num at hn; omega,low,sigmaEq,?_⟩
  have ex : powerSum 3 a * divisorSum xs < 2*n+divisorSum xs := by
    have e : powerSum 3 a = 3*powerSum 3 (a-1)+1 := by
      rw [← powerSum_succ_mul,show a-1+1=a by omega]
    rw [e,nEq,powRel]
    nlinarith
  rw [sigmaEq]
  omega

theorem first_lift {C : Case} {a i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (a5 : 5≤a) (ip : 0 < i) (jp : 0 < j) : Scaled C (3^a*C.p^i*C.q^j) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have sf := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 3)
    (small_reserve hm (by decide) (by simp)) (a-5)
  have sp := lift_powers (dvd_mul_right C.base (3^(a-5))) (Nat.mul_pos bp (by positivity)) sf pp
    (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (3^(a-5))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have e3 : 3^a=243*3^(a-5) := by
    rw [show (243:ℕ)=3^5 by decide,←pow_add,show 5+(a-5)=a by omega]
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  rw [e3,ep,eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (ip : 0 < i) (jp : 0 < j)
    (lt : 3^5*C.p^i*C.q^j*C.q^2 < 10^21) :
    let m := 3^5*C.p^i*C.q^j
    let s := powerSum 3 5*powerSum C.p i*powerSum C.q j
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 2 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^5*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ppos : 0<C.p^i := by positivity
  have b₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok.1
  have b₂ := powers_sound (by omega) jp (by positivity) cap small b₁
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have g₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) (ok.2 z hz)
  have x := powers_sound (by omega) jp (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (ht : isTight C = true) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 2≤xs.length+1) (lu : xs.length+1 ≤ 12) (zp : 0<z) (odd : Odd (3^5*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3^5*C.p^i*C.q^j
    let s := powerSum 3 5*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m];positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td
        have := Nat.eq_one_of_dvd_one td;omega
    have h₃ := h.extend (j:=5) le_rfl Nat.prime_three
    simpa only [one_mul] using
      ((h₃.extend (j:=i) pl pp).extend (j:=j) pq qp)
  have cap : m*C.q^2<10^21 := by
    have lb := fit.1
    have pc : C.q^2 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 2).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK ip jp cap
  have init := first_lift (a:=5) hm pp qp (by omega) ip jp
  have enough : 126500000000 ≤ m*9^8 := by
    have v : 243 ≤ 3^5 := by decide
    have h : 8505 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm ht init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh;omega)
  intro gap
  have sz : z < s := by
    have p1 : 243≤powerSum 3 5 := (by decide : 243 ≤ 3^5).trans (pow_le_sum _ _)
    have p2 := Nat.mul_le_mul p1 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (powerSum 3 5*powerSum C.p i) (sPos qp.pos j)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [←mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u,hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n p q t i j e : ℕ} {xs : Coordinates} (aeq : n.factorization 3 = 5)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 5) (hv_eq : q = 17) (rep : LastSingle ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim (by omega) coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have ub := pMin_le fit
    have ld : 14≤((p,i)::(q,j)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (pMin_mono_length (by decide : 1≤5) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ pMin 5 14≤4115226337448559670) h
  obtain ⟨pl,_,pp,_,ip,pq,_,qp,_,jp,tl⟩ := fit
  have _poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp qp ip jp len lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1,tl.2⟩
  have hC : ∃ C ∈ casesList, p = C.p ∧ q = C.q := ⟨case5_17, List.mem_cons_self, hcond, hv_eq⟩
  obtain ⟨C,mem,rfl,rfl⟩ := hC
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n=3^5*C.p^i*C.q^j*number ((t,e)::xs) := by
    rw [← aeq]; simpa only [number_cons,mul_assoc] using ne
  have r := apply_case hm (by rw [show C = case5_17 from List.mem_singleton.mp mem]; decide) hc pp qp pq ip jp tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 5) (h5b : 5 ∣ b) (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b) (h17b : 17 ∣ b)
    (bound : b*q<10^21) (odd : Odd (b*q))
    (abundant : (b*q).Abundant)
    (primitive : ∀ d∈(b*q).properDivisors,d.Deficient)
    (many : 4<(b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let n := b*q
  change 4<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  have ep : 5≤b.factorization 3 := by omega
  have threeb : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have three : 3∣n := dvd_mul_of_dvd_left threeb _
  have q3 : 3<q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeb,bp⟩)
  obtain ⟨xs,coords,hfive⟩ := primeCoordinates_three odd three
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q∣b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq,h,bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no,hq.factorization]
    simp
  have qmem : (q,n.factorization q)∈xs := by
    have h : (q,n.factorization q)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega),np.ne'⟩,rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h|h
    · have := congrArg Prod.fst h
      change q=3 at this
      omega
    · exact h
  have xmax : ∀ x∈xs,x.1≤q := by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h|h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime,h,bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have single :=  lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1,primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4≤xs.length := by
    have h := primeCoordinates_length n
    rw [coords,List.length_cons] at h
    omega
  have aeq : n.factorization 3 = 5 := by
    dsimp [n]
    rw [Nat.factorization_mul bp hq.ne_zero,hq.factorization]
    simpa [q3.ne,q3.ne'] using exp3
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  have hp_eq : p = 5 := by
    have h5n : 5 ∣ n := dvd_mul_of_dvd_left h5b _
    have h5mem : (5, n.factorization 5) ∈ (p, i) :: (v, l) :: (t, e) :: ys := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h5n, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change 5 = 3 at this; omega
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hp5 : 5 ≤ p := tail.1
      have hlt : p < 5 := (List.pairwise_cons.mp sorted).1 _ h
      omega
  have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
  have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; omega
  have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) List.mem_cons_self
  have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hvb : v ∣ b := by
    have hvmem : (v, l) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hvn : v ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hvmem).1
    rcases hvpr.dvd_mul.mp hvn with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq hvpr hq).mp h; omega
  have hv_ne7 : v ≠ 7 := fun h => hn7b (h ▸ hvb)
  have hv_ne11 : v ≠ 11 := fun h => hn11b (h ▸ hvb)
  have hv_ne13 : v ≠ 13 := fun h => hn13b (h ▸ hvb)
  have hv_eq : v = 17 := by
    have hrn : 17 ∣ n := dvd_mul_of_dvd_left h17b _
    have hrmem : (17, n.factorization 17) ∈ (v, l) :: (t, e) :: ys := by
      have h : (17, n.factorization 17) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hrn, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change 17 = 3 at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change 17 = p at this; omega
        · exact h
    rcases List.mem_cons.mp hrmem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : v < 17 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
      have : v ≠ 6 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 8 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 9 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 10 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 12 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 14 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 15 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 16 := fun h => by subst h; exact absurd hvpr (by decide)
      omega
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq
    single (by simp only [List.length_cons] at len;omega)

set_option maxHeartbeats 40000000 in
theorem seed5_17 : Seeded case5_17 :=
  start (g:=11) (k:=38) (n:=5164) (last:=17)
    (L:=[1, 3, 5, 9, 15, 17]) (D:=[27, 45, 51, 81, 85, 135, 153, 243, 255, 405, 459, 765, 1215, 1377]) (by decide +kernel)

private def boot5_17_p1_q1_fn : ℕ → Bool := fun t => !(rough t) || powers t 126500000000 20655 39312 (bootstrap 8505 16 7 (t+2))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q1_c0_pl : PLift (testOdd boot5_17_p1_q1_fn 2 19 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q1_c0 : testOdd boot5_17_p1_q1_fn 2 19 = true := boot5_17_p1_q1_c0_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q1_c1_pl : PLift (testOdd boot5_17_p1_q1_fn 1 23 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q1_c1 : testOdd boot5_17_p1_q1_fn 1 23 = true := boot5_17_p1_q1_c1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q1_c2_pl : PLift (testOdd boot5_17_p1_q1_fn 3 25 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q1_c2 : testOdd boot5_17_p1_q1_fn 3 25 = true := boot5_17_p1_q1_c2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q1_c3_pl : PLift (testOdd boot5_17_p1_q1_fn 3 31 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q1_c3 : testOdd boot5_17_p1_q1_fn 3 31 = true := boot5_17_p1_q1_c3_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q1_c4_pl : PLift (testOdd boot5_17_p1_q1_fn 2 37 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q1_c4 : testOdd boot5_17_p1_q1_fn 2 37 = true := boot5_17_p1_q1_c4_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q1_c5_pl : PLift (testOdd boot5_17_p1_q1_fn 3 41 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q1_c5 : testOdd boot5_17_p1_q1_fn 3 41 = true := boot5_17_p1_q1_c5_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q1_c6_pl : PLift (testOdd boot5_17_p1_q1_fn 13 47 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q1_c6 : testOdd boot5_17_p1_q1_fn 13 47 = true := boot5_17_p1_q1_c6_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q1_c7_pl : PLift (testOdd boot5_17_p1_q1_fn 37 73 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q1_c7 : testOdd boot5_17_p1_q1_fn 37 73 = true := boot5_17_p1_q1_c7_pl.down

theorem boot5_17_p1_q1_m6 : testOdd boot5_17_p1_q1_fn 50 47 = true := by
  have h := testOdd_split (a:=13) (b:=37) boot5_17_p1_q1_c6 (by simpa only [show 47 + 2 * 13 = 73 by decide] using boot5_17_p1_q1_c7)
  simpa only [show 13 + 37 = 50 by decide] using h

theorem boot5_17_p1_q1_m5 : testOdd boot5_17_p1_q1_fn 53 41 = true := by
  have h := testOdd_split (a:=3) (b:=50) boot5_17_p1_q1_c5 (by simpa only [show 41 + 2 * 3 = 47 by decide] using boot5_17_p1_q1_m6)
  simpa only [show 3 + 50 = 53 by decide] using h

theorem boot5_17_p1_q1_m4 : testOdd boot5_17_p1_q1_fn 55 37 = true := by
  have h := testOdd_split (a:=2) (b:=53) boot5_17_p1_q1_c4 (by simpa only [show 37 + 2 * 2 = 41 by decide] using boot5_17_p1_q1_m5)
  simpa only [show 2 + 53 = 55 by decide] using h

theorem boot5_17_p1_q1_m3 : testOdd boot5_17_p1_q1_fn 58 31 = true := by
  have h := testOdd_split (a:=3) (b:=55) boot5_17_p1_q1_c3 (by simpa only [show 31 + 2 * 3 = 37 by decide] using boot5_17_p1_q1_m4)
  simpa only [show 3 + 55 = 58 by decide] using h

theorem boot5_17_p1_q1_m2 : testOdd boot5_17_p1_q1_fn 61 25 = true := by
  have h := testOdd_split (a:=3) (b:=58) boot5_17_p1_q1_c2 (by simpa only [show 25 + 2 * 3 = 31 by decide] using boot5_17_p1_q1_m3)
  simpa only [show 3 + 58 = 61 by decide] using h

theorem boot5_17_p1_q1_m1 : testOdd boot5_17_p1_q1_fn 62 23 = true := by
  have h := testOdd_split (a:=1) (b:=61) boot5_17_p1_q1_c1 (by simpa only [show 23 + 2 * 1 = 25 by decide] using boot5_17_p1_q1_m2)
  simpa only [show 1 + 61 = 62 by decide] using h

theorem boot5_17_p1_q1_m0 : testOdd boot5_17_p1_q1_fn 64 19 = true := by
  have h := testOdd_split (a:=2) (b:=62) boot5_17_p1_q1_c0 (by simpa only [show 19 + 2 * 2 = 23 by decide] using boot5_17_p1_q1_m1)
  simpa only [show 2 + 62 = 64 by decide] using h

theorem boot5_17_p1_q1 : bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) 20655 39312 = true := by
  refine bootstrap_unfold (by decide +kernel) ?_
  have hcnt : (min (126500000000 / 20655 + 1) (ceiling 20655 (39312 / (2 * 20655 - 39312) + 1 + 1) 12) - 19 + 1) / 2 = 64 := by decide +kernel
  have hlo : (if Nat.beq ((case5_17.q + 2) % 2) 1 then case5_17.q + 2 else case5_17.q + 2 + 1) = 19 := by decide +kernel
  have hmin : caseMinM case5_17 = 8505 := by decide +kernel
  have hmult : caseMult case5_17 = 16 := by decide +kernel
  unfold testRange
  dsimp only
  rw [hlo, hcnt, hmin, hmult]
  exact boot5_17_p1_q1_m0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q2_pl : PLift (bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) 351135 670488 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q2 : bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) 351135 670488 = true := boot5_17_p1_q2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p1_q3_pl : PLift (powLoop case5_17.q 3460207612456747405 (fun m s => bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) m s) 28 351135 670488 2184 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p1_q3 : powLoop case5_17.q 3460207612456747405 (fun m s => bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) m s) 28 351135 670488 2184 = true := boot5_17_p1_q3_pl.down

theorem boot5_17_1 : scanBoot1 case5_17 = true := by
  unfold scanBoot1
  dsimp only
  have hq2 : powLoop case5_17.q 3460207612456747405 (fun m s => bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) m s) 29 20655 39312 2184 = true :=
    powLoop_split
      (by rw [show 20655 * case5_17.q = 351135 by decide, show 39312 * case5_17.q + 2184 = 670488 by decide]; simp only [boot5_17_p1_q2, Bool.or_true])
      (by rw [show 20655 * case5_17.q = 351135 by decide, show 39312 * case5_17.q + 2184 = 670488 by decide]; exact boot5_17_p1_q3)
  have hq : powers case5_17.q 3460207612456747405 1215 2184 (fun m s => bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) m s) = true :=
    powers_split
      (by rw [show 1215 * case5_17.q = 20655 by decide, show 2184 * case5_17.q + 2184 = 39312 by decide]; simp only [boot5_17_p1_q1, Bool.or_true])
      (by rw [show 1215 * case5_17.q = 20655 by decide, show 2184 * case5_17.q + 2184 = 39312 by decide]; exact hq2)
  rw [show (10 ^ 21 - 1) / case5_17.q ^ 2 + 1 = 3460207612456747405 by decide,
      show 3 ^ 5 * case5_17.p = 1215 by decide,
      show powerSum 3 5 * case5_17.p + powerSum 3 5 = 2184 by decide, hq]
  simp only [Bool.or_true]

private def boot5_17_p2_q1_fn : ℕ → Bool := fun t => !(rough t) || powers t 126500000000 103275 203112 (bootstrap 8505 16 7 (t+2))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p2_q1_c0_pl : PLift (testOdd boot5_17_p2_q1_fn 87 19 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p2_q1_c0 : testOdd boot5_17_p2_q1_fn 87 19 = true := boot5_17_p2_q1_c0_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p2_q1_c1_pl : PLift (testOdd boot5_17_p2_q1_fn 87 193 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p2_q1_c1 : testOdd boot5_17_p2_q1_fn 87 193 = true := boot5_17_p2_q1_c1_pl.down

theorem boot5_17_p2_q1_m0 : testOdd boot5_17_p2_q1_fn 174 19 = true := by
  have h := testOdd_split (a:=87) (b:=87) boot5_17_p2_q1_c0 (by simpa only [show 19 + 2 * 87 = 193 by decide] using boot5_17_p2_q1_c1)
  simpa only [show 87 + 87 = 174 by decide] using h

theorem boot5_17_p2_q1 : bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) 103275 203112 = true := by
  refine bootstrap_unfold (by decide +kernel) ?_
  have hcnt : (min (126500000000 / 103275 + 1) (ceiling 103275 (203112 / (2 * 103275 - 203112) + 1 + 1) 12) - 19 + 1) / 2 = 174 := by decide +kernel
  have hlo : (if Nat.beq ((case5_17.q + 2) % 2) 1 then case5_17.q + 2 else case5_17.q + 2 + 1) = 19 := by decide +kernel
  have hmin : caseMinM case5_17 = 8505 := by decide +kernel
  have hmult : caseMult case5_17 = 16 := by decide +kernel
  unfold testRange
  dsimp only
  rw [hlo, hcnt, hmin, hmult]
  exact boot5_17_p2_q1_m0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p2_q2_pl : PLift (powLoop case5_17.q 3460207612456747405 (fun m s => bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) m s) 29 103275 203112 11284 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p2_q2 : powLoop case5_17.q 3460207612456747405 (fun m s => bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) m s) 29 103275 203112 11284 = true := boot5_17_p2_q2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_17_p3_pl : PLift (powLoop case5_17.p 3460207612456747405 (fun m s => powers case5_17.q 3460207612456747405 m s fun m s => bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) m s) 28 6075 11284 364 = true) := ⟨by decide +kernel⟩
theorem boot5_17_p3 : powLoop case5_17.p 3460207612456747405 (fun m s => powers case5_17.q 3460207612456747405 m s fun m s => bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) m s) 28 6075 11284 364 = true := boot5_17_p3_pl.down

theorem boot5_17_2 : scanBoot2 case5_17 = true := by
  unfold scanBoot2
  dsimp only
  have hp2 : powers case5_17.q 3460207612456747405 6075 11284 (fun m s => bootstrap (caseMinM case5_17) (caseMult case5_17) 8 (case5_17.q+2) m s) = true :=
    powers_split
      (by rw [show 6075 * case5_17.q = 103275 by decide, show 11284 * case5_17.q + 11284 = 203112 by decide]; simp only [boot5_17_p2_q1, Bool.or_true])
      (by rw [show 6075 * case5_17.q = 103275 by decide, show 11284 * case5_17.q + 11284 = 203112 by decide]; exact boot5_17_p2_q2)
  rw [show (10 ^ 21 - 1) / case5_17.q ^ 2 + 1 = 3460207612456747405 by decide,
      show 3 ^ 5 * case5_17.p = 1215 by decide,
      show powerSum 3 5 * case5_17.p + powerSum 3 5 = 2184 by decide,
      show powerSum 3 5 = 364 by decide]
  exact powLoop_split
    (by rw [show 1215 * case5_17.p = 6075 by decide, show 2184 * case5_17.p + 364 = 11284 by decide, hp2]; simp only [Bool.or_true])
    (by rw [show 1215 * case5_17.p = 6075 by decide, show 2184 * case5_17.p + 364 = 11284 by decide]; exact boot5_17_p3)

theorem boot5_17 : scanBoot case5_17 = true := powers_split boot5_17_1 boot5_17_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_17_2_1_pl : PLift (scanGap1 case5_17 2 = true) := ⟨by decide +kernel⟩
theorem gap5_17_2_1 : scanGap1 case5_17 2 = true := gap5_17_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_17_2_2_pl : PLift (scanGap2 case5_17 2 = true) := ⟨by decide +kernel⟩
theorem gap5_17_2_2 : scanGap2 case5_17 2 = true := gap5_17_2_2_pl.down

theorem gap5_17_2 : scanGap case5_17 2 = true := powers_split gap5_17_2_1 gap5_17_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_17_7_1_pl : PLift (scanGap1 case5_17 7 = true) := ⟨by decide +kernel⟩
theorem gap5_17_7_1 : scanGap1 case5_17 7 = true := gap5_17_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_17_7_2_pl : PLift (scanGap2 case5_17 7 = true) := ⟨by decide +kernel⟩
theorem gap5_17_7_2 : scanGap2 case5_17 7 = true := gap5_17_7_2_pl.down

theorem gap5_17_7 : scanGap case5_17 7 = true := powers_split gap5_17_7_1 gap5_17_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_17_11_1_pl : PLift (scanGap1 case5_17 11 = true) := ⟨by decide +kernel⟩
theorem gap5_17_11_1 : scanGap1 case5_17 11 = true := gap5_17_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_17_11_2_pl : PLift (scanGap2 case5_17 11 = true) := ⟨by decide +kernel⟩
theorem gap5_17_11_2 : scanGap2 case5_17 11 = true := gap5_17_11_2_pl.down

theorem gap5_17_11 : scanGap case5_17 11 = true := powers_split gap5_17_11_1 gap5_17_11_2

theorem scan5_17 : ScanOK case5_17 := ⟨boot5_17, fun z hz => by
  simp only [case5_17, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact gap5_17_2
  · exact gap5_17_7
  · exact gap5_17_11
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed5_17, scan5_17⟩, by simp⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T,sub,s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply,← Nat.cast_sum,s,Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T,?_,val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd,?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.ThreeHighSingle

theorem omaChildProof0 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro b q h3eq h5b hn7b hn11b hn13b h17b hb hq _hq3 _cop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingle.filtered abundant (OMA.ThreeHighSingle.represent OMA.ThreeHighSingle.verified
    b q hb hq largest h3eq h5b hn7b hn11b hn13b h17b bound odd abundant primitive card)

end

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1: v_3=5, 5∣b
-- Adapted under Apache-2.0 from merged upstream proofs Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1, H2.R1.H1.R1.H1, and H3.R1.H3
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/-! The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 126500000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.ThreeHighSingleChild1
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
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, minRem, q, m, s => step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def isTight (C : Case) : Bool :=
  C.gaps.all fun z => decide (z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps)

def caseMult (C : Case) : ℕ := if isTight C then 16 else 48

def caseMinM (C : Case) : ℕ := if isTight C then 8505 else 13365

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 126500000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (126500000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 126500000000 m s (bootstrap minM mult i (t+2)))


theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa using h2
  | succ a ih =>
    simp only [Nat.succ_add, testOdd, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 ?_⟩
    simpa only [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2

theorem bootstrap_unfold {minM mult i b m s : ℕ}
    (hhead : (Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hrange : testRange b (min (126500000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) (fun t =>
      !(rough t) || powers t 126500000000 m s (bootstrap minM mult i (t+2))) = true) :
    bootstrap minM mult (i+1) b m s = true := by
  simp only [bootstrap, hhead, hrange, Bool.and_true, Bool.or_true]

theorem walk_unfold {z k minRem q m s : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hrange : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 12) (fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))) = true) :
    walk z (k+1) minRem q m s = true := by
  simp only [walk, step, hhead, hrange, Bool.and_true, Bool.or_true]

def scanBoot (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 5) fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s) 29 (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) (powerSum 3 5)

def scanGap (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 5) fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s) 29 (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) (powerSum 3 5)

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true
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
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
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
      simp only [List.length_nil] at hmin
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

theorem bootstrap_bound {minM mult b m s i : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<126500000000) : minM ≤ m ∧ (s+1152≤2*m ∨ mult * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {minM mult b m s i t e : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<126500000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
    (le : m*t^e<126500000000) : bootstrap minM mult (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have ub : t≤126500000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 243*C.p*C.q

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
  lower : 5 ≤ C.p ∧ 7 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (5 ≤ C.p ∧ 7 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,C.p,C.q], bankOK ((L++D).take 10) C.base p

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
    (mem : p ∈ [3,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 1215*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 303≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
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

private theorem tight_reserve {C : Case} {p B : ℕ} (sc : Scaled C B)
    (hp : p.Prime) (ht : isTight C = true) (pl : C.q+2≤p)
    (size : 16*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  have htg : ∀ z ∈ C.gaps, z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps := by
    intro z hz
    have h := List.all_eq_true.mp ht z hz
    simpa [decide_eq_true_eq] using h
  intro z le
  have ub : 4 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i, hi, out⟩ : ∃ i ∈ List.range 2, z/p - 3 + i ∉ C.gaps := by
    by_cases h : z/p - 3 ∈ C.gaps
    · exact ⟨1, by decide, (htg _ h).2⟩
    · exact ⟨0, by decide, h⟩
  have hi' := List.mem_range.mp hi
  have vmin : 2 * p ≤ (3 - i) * p := Nat.mul_le_mul_right p (by omega)
  have vmax : (3 - i) * p ≤ 3 * p := Nat.mul_le_mul_right p (by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n, hbn, cov⟩ := sc
  have htiny : ∀ w ∈ C.gaps, w < 2 * p := fun w hw => by have := (htg w hw).1; omega
  obtain ⟨T, sub, eq⟩ := cov (z%p + (3 - i)*p) (by omega) (fun h => by have := htiny _ h; omega)
  refine ⟨3 - i, by omega, ?_, T, sub, ?_, eq⟩
  · rwa [show z/p - (3 - i) = z/p - 3 + i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : caseMinM C ≤ B ∧ caseMult C * p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases ht : isTight C = true
  · have hmult : caseMult C = 16 := by simp [caseMult, ht]
    rw [hmult] at size
    exact tight_reserve sc hp ht pl size.2 nd
  · have hmult : caseMult C = 48 := by simp [caseMult, ht]
    have hmin : caseMinM C = 13365 := by simp [caseMinM, ht]
    rw [hmult, hmin] at size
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

def case5_19 : Case := ⟨5,19,[2, 7, 11, 26]⟩
def casesList := [case5_19]


theorem width {minM mult m s t e b i : ℕ} {xs : Coordinates}
    (hmin : minM ≤ 13365) (hmult : mult ≤ 16)
    (ok : m<126500000000 → bootstrap minM mult i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : minM ≤ m ∧ mult*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : minM ≤ m := by
    by_cases h : m < 126500000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<126500000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans ((Nat.mul_le_mul_right t hmult).trans (Nat.mul_le_mul_left 16 t1)))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have h48 : m < 16 * t := bad.trans_le (Nat.mul_le_mul_right t hmult)
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : mult * t ≤ mult * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left mult cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (ht : isTight C = true) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 126500000000 ≤ m*9^i) (ok : m<126500000000 → bootstrap (caseMinM C) (caseMult C) i b m s = true)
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
    have hminC : caseMinM C ≤ 13365 := by unfold caseMinM; split <;> decide
    have hmultC : caseMult C ≤ 16 := by simp only [caseMult, ht, ↓reduceIte]; decide
    have w := width hminC hmultC ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 126500000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<126500000000 → bootstrap (caseMinM C) (caseMult C) (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 12, 2 ≤ r ∧
    a*b*pMin c r ≤ 4115226337448559670 ∧
    4*((a-1)*(b-1)*pDen c r) < 3*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 2 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 4115226337448559670)
    (hi : 4*number ((p,i)::(q,j)::xs) < 3*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (pMin_le fit)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (4:ℚ)/3 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 3]; exact hi : 4*number ys < divisorSum ys*3)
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
  have ub : (4:ℚ)/3 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (3:ℚ)] at ub
  exact_mod_cast ub


theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega
theorem cofactor_facts {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 5≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    n = 3^(n.factorization 3)*number xs ∧
    0 < number xs ∧ number xs ≤ 4115226337448559670 ∧ 4*number xs < 3*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = powerSum 3 (n.factorization 3)*divisorSum xs ∧
    4*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let a := n.factorization 3
  have a9 : 5≤a := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have g := powerSum_three a
  have gp := powerSum_three (a-1)
  rw [show a-1+1=a by omega] at gp
  rw [pow_succ] at g
  rw [powRel] at gp
  have low : 4*number xs<3*divisorSum xs := by
    by_contra! bad
    have v := Nat.mul_le_mul_left (3^a) bad
    have eq := congrArg (fun z => z*divisorSum xs) g
    nlinarith
  have powCap : 243 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0<3) a9
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  have small : divisorSum xs < 2*number xs := by
    apply (deficient_iff_divisorSum_lt validTail).mp
    apply hprim
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨dvd_mul_left ..,by omega⟩
  refine ⟨nEq,mp,by norm_num at hn; omega,low,sigmaEq,?_⟩
  have ex : powerSum 3 a * divisorSum xs < 2*n+divisorSum xs := by
    have e : powerSum 3 a = 3*powerSum 3 (a-1)+1 := by
      rw [← powerSum_succ_mul,show a-1+1=a by omega]
    rw [e,nEq,powRel]
    nlinarith
  rw [sigmaEq]
  omega

theorem first_lift {C : Case} {a i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (a5 : 5≤a) (ip : 0 < i) (jp : 0 < j) : Scaled C (3^a*C.p^i*C.q^j) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have sf := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 3)
    (small_reserve hm (by decide) (by simp)) (a-5)
  have sp := lift_powers (dvd_mul_right C.base (3^(a-5))) (Nat.mul_pos bp (by positivity)) sf pp
    (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (3^(a-5))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have e3 : 3^a=243*3^(a-5) := by
    rw [show (243:ℕ)=3^5 by decide,←pow_add,show 5+(a-5)=a by omega]
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  rw [e3,ep,eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (ip : 0 < i) (jp : 0 < j)
    (lt : 3^5*C.p^i*C.q^j*C.q^2 < 10^21) :
    let m := 3^5*C.p^i*C.q^j
    let s := powerSum 3 5*powerSum C.p i*powerSum C.q j
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 2 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^5*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ppos : 0<C.p^i := by positivity
  have b₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok.1
  have b₂ := powers_sound (by omega) jp (by positivity) cap small b₁
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have g₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) (ok.2 z hz)
  have x := powers_sound (by omega) jp (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (ht : isTight C = true) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 2≤xs.length+1) (lu : xs.length+1 ≤ 12) (zp : 0<z) (odd : Odd (3^5*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3^5*C.p^i*C.q^j
    let s := powerSum 3 5*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m];positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td
        have := Nat.eq_one_of_dvd_one td;omega
    have h₃ := h.extend (j:=5) le_rfl Nat.prime_three
    simpa only [one_mul] using
      ((h₃.extend (j:=i) pl pp).extend (j:=j) pq qp)
  have cap : m*C.q^2<10^21 := by
    have lb := fit.1
    have pc : C.q^2 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 2).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK ip jp cap
  have init := first_lift (a:=5) hm pp qp (by omega) ip jp
  have enough : 126500000000 ≤ m*9^8 := by
    have v : 243 ≤ 3^5 := by decide
    have h : 8505 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm ht init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh;omega)
  intro gap
  have sz : z < s := by
    have p1 : 243≤powerSum 3 5 := (by decide : 243 ≤ 3^5).trans (pow_le_sum _ _)
    have p2 := Nat.mul_le_mul p1 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (powerSum 3 5*powerSum C.p i) (sPos qp.pos j)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [←mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u,hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n p q t i j e : ℕ} {xs : Coordinates} (aeq : n.factorization 3 = 5)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 5) (hv_eq : q = 19) (rep : LastSingle ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim (by omega) coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have ub := pMin_le fit
    have ld : 14≤((p,i)::(q,j)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (pMin_mono_length (by decide : 1≤5) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ pMin 5 14≤4115226337448559670) h
  obtain ⟨pl,_,pp,_,ip,pq,_,qp,_,jp,tl⟩ := fit
  have _poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp qp ip jp len lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1,tl.2⟩
  have hC : ∃ C ∈ casesList, p = C.p ∧ q = C.q := ⟨case5_19, List.mem_cons_self, hcond, hv_eq⟩
  obtain ⟨C,mem,rfl,rfl⟩ := hC
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n=3^5*C.p^i*C.q^j*number ((t,e)::xs) := by
    rw [← aeq]; simpa only [number_cons,mul_assoc] using ne
  have r := apply_case hm (by rw [show C = case5_19 from List.mem_singleton.mp mem]; decide) hc pp qp pq ip jp tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 5) (h5b : 5 ∣ b) (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b) (hn17b : ¬ 17 ∣ b) (h19b : 19 ∣ b)
    (bound : b*q<10^21) (odd : Odd (b*q))
    (abundant : (b*q).Abundant)
    (primitive : ∀ d∈(b*q).properDivisors,d.Deficient)
    (many : 4<(b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let n := b*q
  change 4<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  have ep : 5≤b.factorization 3 := by omega
  have threeb : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have three : 3∣n := dvd_mul_of_dvd_left threeb _
  have q3 : 3<q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeb,bp⟩)
  obtain ⟨xs,coords,hfive⟩ := primeCoordinates_three odd three
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q∣b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq,h,bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no,hq.factorization]
    simp
  have qmem : (q,n.factorization q)∈xs := by
    have h : (q,n.factorization q)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega),np.ne'⟩,rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h|h
    · have := congrArg Prod.fst h
      change q=3 at this
      omega
    · exact h
  have xmax : ∀ x∈xs,x.1≤q := by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h|h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime,h,bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have single :=  lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1,primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4≤xs.length := by
    have h := primeCoordinates_length n
    rw [coords,List.length_cons] at h
    omega
  have aeq : n.factorization 3 = 5 := by
    dsimp [n]
    rw [Nat.factorization_mul bp hq.ne_zero,hq.factorization]
    simpa [q3.ne,q3.ne'] using exp3
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  have hp_eq : p = 5 := by
    have h5n : 5 ∣ n := dvd_mul_of_dvd_left h5b _
    have h5mem : (5, n.factorization 5) ∈ (p, i) :: (v, l) :: (t, e) :: ys := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h5n, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change 5 = 3 at this; omega
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hp5 : 5 ≤ p := tail.1
      have hlt : p < 5 := (List.pairwise_cons.mp sorted).1 _ h
      omega
  have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
  have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; omega
  have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) List.mem_cons_self
  have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hvb : v ∣ b := by
    have hvmem : (v, l) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hvn : v ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hvmem).1
    rcases hvpr.dvd_mul.mp hvn with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq hvpr hq).mp h; omega
  have hv_ne7 : v ≠ 7 := fun h => hn7b (h ▸ hvb)
  have hv_ne11 : v ≠ 11 := fun h => hn11b (h ▸ hvb)
  have hv_ne13 : v ≠ 13 := fun h => hn13b (h ▸ hvb)
  have hv_ne17 : v ≠ 17 := fun h => hn17b (h ▸ hvb)
  have hv_eq : v = 19 := by
    have hrn : 19 ∣ n := dvd_mul_of_dvd_left h19b _
    have hrmem : (19, n.factorization 19) ∈ (v, l) :: (t, e) :: ys := by
      have h : (19, n.factorization 19) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hrn, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change 19 = 3 at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change 19 = p at this; omega
        · exact h
    rcases List.mem_cons.mp hrmem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : v < 19 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
      have : v ≠ 6 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 8 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 9 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 10 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 12 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 14 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 15 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 16 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 18 := fun h => by subst h; exact absurd hvpr (by decide)
      omega
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq
    single (by simp only [List.length_cons] at len;omega)

set_option maxHeartbeats 40000000 in
theorem seed5_19 : Seeded case5_19 :=
  start (g:=26) (k:=97) (n:=5772) (last:=45)
    (L:=[1, 3, 5, 9, 15, 19, 27, 45]) (D:=[57, 81, 95, 135, 171, 243, 285, 405, 513, 855, 1215, 1539, 2565]) (by decide +kernel)

private def boot5_19_p1_q1_fn : ℕ → Bool := fun t => !(rough t) || powers t 126500000000 23085 43680 (bootstrap 8505 16 7 (t+2))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p1_q1_c0_pl : PLift (testOdd boot5_19_p1_q1_fn 2 21 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p1_q1_c0 : testOdd boot5_19_p1_q1_fn 2 21 = true := boot5_19_p1_q1_c0_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p1_q1_c1_pl : PLift (testOdd boot5_19_p1_q1_fn 3 25 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p1_q1_c1 : testOdd boot5_19_p1_q1_fn 3 25 = true := boot5_19_p1_q1_c1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p1_q1_c2_pl : PLift (testOdd boot5_19_p1_q1_fn 3 31 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p1_q1_c2 : testOdd boot5_19_p1_q1_fn 3 31 = true := boot5_19_p1_q1_c2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p1_q1_c3_pl : PLift (testOdd boot5_19_p1_q1_fn 5 37 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p1_q1_c3 : testOdd boot5_19_p1_q1_fn 5 37 = true := boot5_19_p1_q1_c3_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p1_q1_c4_pl : PLift (testOdd boot5_19_p1_q1_fn 43 47 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p1_q1_c4 : testOdd boot5_19_p1_q1_fn 43 47 = true := boot5_19_p1_q1_c4_pl.down

theorem boot5_19_p1_q1_m3 : testOdd boot5_19_p1_q1_fn 48 37 = true := by
  have h := testOdd_split (a:=5) (b:=43) boot5_19_p1_q1_c3 (by simpa only [show 37 + 2 * 5 = 47 by decide] using boot5_19_p1_q1_c4)
  simpa only [show 5 + 43 = 48 by decide] using h

theorem boot5_19_p1_q1_m2 : testOdd boot5_19_p1_q1_fn 51 31 = true := by
  have h := testOdd_split (a:=3) (b:=48) boot5_19_p1_q1_c2 (by simpa only [show 31 + 2 * 3 = 37 by decide] using boot5_19_p1_q1_m3)
  simpa only [show 3 + 48 = 51 by decide] using h

theorem boot5_19_p1_q1_m1 : testOdd boot5_19_p1_q1_fn 54 25 = true := by
  have h := testOdd_split (a:=3) (b:=51) boot5_19_p1_q1_c1 (by simpa only [show 25 + 2 * 3 = 31 by decide] using boot5_19_p1_q1_m2)
  simpa only [show 3 + 51 = 54 by decide] using h

theorem boot5_19_p1_q1_m0 : testOdd boot5_19_p1_q1_fn 56 21 = true := by
  have h := testOdd_split (a:=2) (b:=54) boot5_19_p1_q1_c0 (by simpa only [show 21 + 2 * 2 = 25 by decide] using boot5_19_p1_q1_m1)
  simpa only [show 2 + 54 = 56 by decide] using h

theorem boot5_19_p1_q1 : bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) 23085 43680 = true := by
  refine bootstrap_unfold (by decide +kernel) ?_
  have hcnt : (min (126500000000 / 23085 + 1) (ceiling 23085 (43680 / (2 * 23085 - 43680) + 1 + 1) 12) - 21 + 1) / 2 = 56 := by decide +kernel
  have hlo : (if Nat.beq ((case5_19.q + 2) % 2) 1 then case5_19.q + 2 else case5_19.q + 2 + 1) = 21 := by decide +kernel
  have hmin : caseMinM case5_19 = 8505 := by decide +kernel
  have hmult : caseMult case5_19 = 16 := by decide +kernel
  unfold testRange
  dsimp only
  rw [hlo, hcnt, hmin, hmult]
  exact boot5_19_p1_q1_m0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p1_q2_pl : PLift (bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) 438615 832104 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p1_q2 : bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) 438615 832104 = true := boot5_19_p1_q2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p1_q3_pl : PLift (powLoop case5_19.q 2770083102493074793 (fun m s => bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) m s) 28 438615 832104 2184 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p1_q3 : powLoop case5_19.q 2770083102493074793 (fun m s => bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) m s) 28 438615 832104 2184 = true := boot5_19_p1_q3_pl.down

theorem boot5_19_1 : scanBoot1 case5_19 = true := by
  unfold scanBoot1
  dsimp only
  have hq2 : powLoop case5_19.q 2770083102493074793 (fun m s => bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) m s) 29 23085 43680 2184 = true :=
    powLoop_split
      (by rw [show 23085 * case5_19.q = 438615 by decide, show 43680 * case5_19.q + 2184 = 832104 by decide]; simp only [boot5_19_p1_q2, Bool.or_true])
      (by rw [show 23085 * case5_19.q = 438615 by decide, show 43680 * case5_19.q + 2184 = 832104 by decide]; exact boot5_19_p1_q3)
  have hq : powers case5_19.q 2770083102493074793 1215 2184 (fun m s => bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) m s) = true :=
    powers_split
      (by rw [show 1215 * case5_19.q = 23085 by decide, show 2184 * case5_19.q + 2184 = 43680 by decide]; simp only [boot5_19_p1_q1, Bool.or_true])
      (by rw [show 1215 * case5_19.q = 23085 by decide, show 2184 * case5_19.q + 2184 = 43680 by decide]; exact hq2)
  rw [show (10 ^ 21 - 1) / case5_19.q ^ 2 + 1 = 2770083102493074793 by decide,
      show 3 ^ 5 * case5_19.p = 1215 by decide,
      show powerSum 3 5 * case5_19.p + powerSum 3 5 = 2184 by decide, hq]
  simp only [Bool.or_true]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p2_q1_pl : PLift (bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) 115425 225680 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p2_q1 : bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) 115425 225680 = true := boot5_19_p2_q1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p2_q2_pl : PLift (powLoop case5_19.q 2770083102493074793 (fun m s => bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) m s) 29 115425 225680 11284 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p2_q2 : powLoop case5_19.q 2770083102493074793 (fun m s => bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) m s) 29 115425 225680 11284 = true := boot5_19_p2_q2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_19_p3_pl : PLift (powLoop case5_19.p 2770083102493074793 (fun m s => powers case5_19.q 2770083102493074793 m s fun m s => bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) m s) 28 6075 11284 364 = true) := ⟨by decide +kernel⟩
theorem boot5_19_p3 : powLoop case5_19.p 2770083102493074793 (fun m s => powers case5_19.q 2770083102493074793 m s fun m s => bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) m s) 28 6075 11284 364 = true := boot5_19_p3_pl.down

theorem boot5_19_2 : scanBoot2 case5_19 = true := by
  unfold scanBoot2
  dsimp only
  have hp2 : powers case5_19.q 2770083102493074793 6075 11284 (fun m s => bootstrap (caseMinM case5_19) (caseMult case5_19) 8 (case5_19.q+2) m s) = true :=
    powers_split
      (by rw [show 6075 * case5_19.q = 115425 by decide, show 11284 * case5_19.q + 11284 = 225680 by decide]; simp only [boot5_19_p2_q1, Bool.or_true])
      (by rw [show 6075 * case5_19.q = 115425 by decide, show 11284 * case5_19.q + 11284 = 225680 by decide]; exact boot5_19_p2_q2)
  rw [show (10 ^ 21 - 1) / case5_19.q ^ 2 + 1 = 2770083102493074793 by decide,
      show 3 ^ 5 * case5_19.p = 1215 by decide,
      show powerSum 3 5 * case5_19.p + powerSum 3 5 = 2184 by decide,
      show powerSum 3 5 = 364 by decide]
  exact powLoop_split
    (by rw [show 1215 * case5_19.p = 6075 by decide, show 2184 * case5_19.p + 364 = 11284 by decide, hp2]; simp only [Bool.or_true])
    (by rw [show 1215 * case5_19.p = 6075 by decide, show 2184 * case5_19.p + 364 = 11284 by decide]; exact boot5_19_p3)

theorem boot5_19 : scanBoot case5_19 = true := powers_split boot5_19_1 boot5_19_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_19_2_1_pl : PLift (scanGap1 case5_19 2 = true) := ⟨by decide +kernel⟩
theorem gap5_19_2_1 : scanGap1 case5_19 2 = true := gap5_19_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_19_2_2_pl : PLift (scanGap2 case5_19 2 = true) := ⟨by decide +kernel⟩
theorem gap5_19_2_2 : scanGap2 case5_19 2 = true := gap5_19_2_2_pl.down

theorem gap5_19_2 : scanGap case5_19 2 = true := powers_split gap5_19_2_1 gap5_19_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_19_7_1_pl : PLift (scanGap1 case5_19 7 = true) := ⟨by decide +kernel⟩
theorem gap5_19_7_1 : scanGap1 case5_19 7 = true := gap5_19_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_19_7_2_pl : PLift (scanGap2 case5_19 7 = true) := ⟨by decide +kernel⟩
theorem gap5_19_7_2 : scanGap2 case5_19 7 = true := gap5_19_7_2_pl.down

theorem gap5_19_7 : scanGap case5_19 7 = true := powers_split gap5_19_7_1 gap5_19_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_19_11_1_pl : PLift (scanGap1 case5_19 11 = true) := ⟨by decide +kernel⟩
theorem gap5_19_11_1 : scanGap1 case5_19 11 = true := gap5_19_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_19_11_2_pl : PLift (scanGap2 case5_19 11 = true) := ⟨by decide +kernel⟩
theorem gap5_19_11_2 : scanGap2 case5_19 11 = true := gap5_19_11_2_pl.down

theorem gap5_19_11 : scanGap case5_19 11 = true := powers_split gap5_19_11_1 gap5_19_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_19_26_1_pl : PLift (scanGap1 case5_19 26 = true) := ⟨by decide +kernel⟩
theorem gap5_19_26_1 : scanGap1 case5_19 26 = true := gap5_19_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_19_26_2_pl : PLift (scanGap2 case5_19 26 = true) := ⟨by decide +kernel⟩
theorem gap5_19_26_2 : scanGap2 case5_19 26 = true := gap5_19_26_2_pl.down

theorem gap5_19_26 : scanGap case5_19 26 = true := powers_split gap5_19_26_1 gap5_19_26_2

theorem scan5_19 : ScanOK case5_19 := ⟨boot5_19, fun z hz => by
  simp only [case5_19, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact gap5_19_2
  · exact gap5_19_7
  · exact gap5_19_11
  · exact gap5_19_26
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed5_19, scan5_19⟩, by simp⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T,sub,s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply,← Nat.cast_sum,s,Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T,?_,val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd,?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.ThreeHighSingleChild1

theorem omaChildProof1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro b q h3eq h5b hn7b hn11b hn13b hn17b h19b hb hq _hq3 _cop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingleChild1.filtered abundant (OMA.ThreeHighSingleChild1.represent OMA.ThreeHighSingleChild1.verified
    b q hb hq largest h3eq h5b hn7b hn11b hn13b hn17b h19b bound odd abundant primitive card)

end

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1: v_3=5, 5∣b
-- Adapted under Apache-2.0 from merged upstream proofs Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1, H2.R1.H1.R1.H1, and H3.R1.H3
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/-! The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 126500000000, check a lower
   bound for 2*m - σ(m) by bounding the next prime from abundance. This
   gives enough width even for the last prime, whose exponent here is one.
   Exclude each remaining excess z by the congruence σ(m) ∣ 2*m*y+z for the
   suffix y, ending in the exact equation (2*m - σ(m))*y = σ(m) - z. -/
namespace OMA.ThreeHighSingleChild2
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
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, minRem, q, m, s => step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def isTight (C : Case) : Bool :=
  C.gaps.all fun z => decide (z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps)

def caseMult (C : Case) : ℕ := if isTight C then 16 else 48

def caseMinM (C : Case) : ℕ := if isTight C then 8505 else 13365

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 126500000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (126500000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 126500000000 m s (bootstrap minM mult i (t+2)))


theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa using h2
  | succ a ih =>
    simp only [Nat.succ_add, testOdd, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 ?_⟩
    simpa only [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2

theorem bootstrap_unfold {minM mult i b m s : ℕ}
    (hhead : (Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hrange : testRange b (min (126500000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) (fun t =>
      !(rough t) || powers t 126500000000 m s (bootstrap minM mult i (t+2))) = true) :
    bootstrap minM mult (i+1) b m s = true := by
  simp only [bootstrap, hhead, hrange, Bool.and_true, Bool.or_true]

theorem walk_unfold {z k minRem q m s : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hrange : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 12) (fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))) = true) :
    walk z (k+1) minRem q m s = true := by
  simp only [walk, step, hhead, hrange, Bool.and_true, Bool.or_true]

def scanBoot (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 5) fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s) 29 (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) (powerSum 3 5)

def scanGap (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 5) fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s) 29 (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) (powerSum 3 5)

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true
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
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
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
      simp only [List.length_nil] at hmin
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

theorem bootstrap_bound {minM mult b m s i : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<126500000000) : minM ≤ m ∧ (s+1152≤2*m ∨ mult * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {minM mult b m s i t e : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<126500000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
    (le : m*t^e<126500000000) : bootstrap minM mult (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have ub : t≤126500000000/m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp];decide
    exact powers_sound (by omega) ep mp (by decide) le (v.resolve_left nt)
def Case.base (C : Case) := 243*C.p*C.q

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
  lower : 5 ≤ C.p ∧ 7 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (5 ≤ C.p ∧ 7 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,C.p,C.q], bankOK ((L++D).take 10) C.base p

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
    (mem : p ∈ [3,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 1215*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 303≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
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

private theorem tight_reserve {C : Case} {p B : ℕ} (sc : Scaled C B)
    (hp : p.Prime) (ht : isTight C = true) (pl : C.q+2≤p)
    (size : 16*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  have htg : ∀ z ∈ C.gaps, z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps := by
    intro z hz
    have h := List.all_eq_true.mp ht z hz
    simpa [decide_eq_true_eq] using h
  intro z le
  have ub : 4 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i, hi, out⟩ : ∃ i ∈ List.range 2, z/p - 3 + i ∉ C.gaps := by
    by_cases h : z/p - 3 ∈ C.gaps
    · exact ⟨1, by decide, (htg _ h).2⟩
    · exact ⟨0, by decide, h⟩
  have hi' := List.mem_range.mp hi
  have vmin : 2 * p ≤ (3 - i) * p := Nat.mul_le_mul_right p (by omega)
  have vmax : (3 - i) * p ≤ 3 * p := Nat.mul_le_mul_right p (by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n, hbn, cov⟩ := sc
  have htiny : ∀ w ∈ C.gaps, w < 2 * p := fun w hw => by have := (htg w hw).1; omega
  obtain ⟨T, sub, eq⟩ := cov (z%p + (3 - i)*p) (by omega) (fun h => by have := htiny _ h; omega)
  refine ⟨3 - i, by omega, ?_, T, sub, ?_, eq⟩
  · rwa [show z/p - (3 - i) = z/p - 3 + i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : caseMinM C ≤ B ∧ caseMult C * p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases ht : isTight C = true
  · have hmult : caseMult C = 16 := by simp [caseMult, ht]
    rw [hmult] at size
    exact tight_reserve sc hp ht pl size.2 nd
  · have hmult : caseMult C = 48 := by simp [caseMult, ht]
    have hmin : caseMinM C = 13365 := by simp [caseMinM, ht]
    rw [hmult, hmin] at size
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

def case5_23 : Case := ⟨5,23,[2, 7, 11, 22, 34]⟩
def casesList := [case5_23]


theorem width {minM mult m s t e b i : ℕ} {xs : Coordinates}
    (hmin : minM ≤ 13365) (hmult : mult ≤ 16)
    (ok : m<126500000000 → bootstrap minM mult i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : minM ≤ m ∧ mult*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : minM ≤ m := by
    by_cases h : m < 126500000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<126500000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans ((Nat.mul_le_mul_right t hmult).trans (Nat.mul_le_mul_left 16 t1)))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have h48 : m < 16 * t := bad.trans_le (Nat.mul_le_mul_right t hmult)
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : mult * t ≤ mult * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left mult cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (ht : isTight C = true) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 126500000000 ≤ m*9^i) (ok : m<126500000000 → bootstrap (caseMinM C) (caseMult C) i b m s = true)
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
    have hminC : caseMinM C ≤ 13365 := by unfold caseMinM; split <;> decide
    have hmultC : caseMult C ≤ 16 := by simp only [caseMult, ht, ↓reduceIte]; decide
    have w := width hminC hmultC ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 126500000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<126500000000 → bootstrap (caseMinM C) (caseMult C) (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 12, 2 ≤ r ∧
    a*b*pMin c r ≤ 4115226337448559670 ∧
    4*((a-1)*(b-1)*pDen c r) < 3*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 2 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 4115226337448559670)
    (hi : 4*number ((p,i)::(q,j)::xs) < 3*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (pMin_le fit)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (4:ℚ)/3 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 3]; exact hi : 4*number ys < divisorSum ys*3)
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
  have ub : (4:ℚ)/3 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (3:ℚ)] at ub
  exact_mod_cast ub


theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega
theorem cofactor_facts {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 5≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    n = 3^(n.factorization 3)*number xs ∧
    0 < number xs ∧ number xs ≤ 4115226337448559670 ∧ 4*number xs < 3*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = powerSum 3 (n.factorization 3)*divisorSum xs ∧
    4*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let a := n.factorization 3
  have a9 : 5≤a := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have g := powerSum_three a
  have gp := powerSum_three (a-1)
  rw [show a-1+1=a by omega] at gp
  rw [pow_succ] at g
  rw [powRel] at gp
  have low : 4*number xs<3*divisorSum xs := by
    by_contra! bad
    have v := Nat.mul_le_mul_left (3^a) bad
    have eq := congrArg (fun z => z*divisorSum xs) g
    nlinarith
  have powCap : 243 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0<3) a9
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  have small : divisorSum xs < 2*number xs := by
    apply (deficient_iff_divisorSum_lt validTail).mp
    apply hprim
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨dvd_mul_left ..,by omega⟩
  refine ⟨nEq,mp,by norm_num at hn; omega,low,sigmaEq,?_⟩
  have ex : powerSum 3 a * divisorSum xs < 2*n+divisorSum xs := by
    have e : powerSum 3 a = 3*powerSum 3 (a-1)+1 := by
      rw [← powerSum_succ_mul,show a-1+1=a by omega]
    rw [e,nEq,powRel]
    nlinarith
  rw [sigmaEq]
  omega

theorem first_lift {C : Case} {a i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (a5 : 5≤a) (ip : 0 < i) (jp : 0 < j) : Scaled C (3^a*C.p^i*C.q^j) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have sf := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 3)
    (small_reserve hm (by decide) (by simp)) (a-5)
  have sp := lift_powers (dvd_mul_right C.base (3^(a-5))) (Nat.mul_pos bp (by positivity)) sf pp
    (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (3^(a-5))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have e3 : 3^a=243*3^(a-5) := by
    rw [show (243:ℕ)=3^5 by decide,←pow_add,show 5+(a-5)=a by omega]
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  rw [e3,ep,eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (ip : 0 < i) (jp : 0 < j)
    (lt : 3^5*C.p^i*C.q^j*C.q^2 < 10^21) :
    let m := 3^5*C.p^i*C.q^j
    let s := powerSum 3 5*powerSum C.p i*powerSum C.q j
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 2 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^5*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ppos : 0<C.p^i := by positivity
  have b₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok.1
  have b₂ := powers_sound (by omega) jp (by positivity) cap small b₁
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have g₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) (ok.2 z hz)
  have x := powers_sound (by omega) jp (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (ht : isTight C = true) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 2≤xs.length+1) (lu : xs.length+1 ≤ 12) (zp : 0<z) (odd : Odd (3^5*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3^5*C.p^i*C.q^j
    let s := powerSum 3 5*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m];positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td
        have := Nat.eq_one_of_dvd_one td;omega
    have h₃ := h.extend (j:=5) le_rfl Nat.prime_three
    simpa only [one_mul] using
      ((h₃.extend (j:=i) pl pp).extend (j:=j) pq qp)
  have cap : m*C.q^2<10^21 := by
    have lb := fit.1
    have pc : C.q^2 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 2).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK ip jp cap
  have init := first_lift (a:=5) hm pp qp (by omega) ip jp
  have enough : 126500000000 ≤ m*9^8 := by
    have v : 243 ≤ 3^5 := by decide
    have h : 8505 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm ht init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh;omega)
  intro gap
  have sz : z < s := by
    have p1 : 243≤powerSum 3 5 := (by decide : 243 ≤ 3^5).trans (pow_le_sum _ _)
    have p2 := Nat.mul_le_mul p1 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (powerSum 3 5*powerSum C.p i) (sPos qp.pos j)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [←mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u,hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n p q t i j e : ℕ} {xs : Coordinates} (aeq : n.factorization 3 = 5)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 5) (hv_eq : q = 23) (rep : LastSingle ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim (by omega) coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have ub := pMin_le fit
    have ld : 14≤((p,i)::(q,j)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (pMin_mono_length (by decide : 1≤5) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ pMin 5 14≤4115226337448559670) h
  obtain ⟨pl,_,pp,_,ip,pq,_,qp,_,jp,tl⟩ := fit
  have _poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp qp ip jp len lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1,tl.2⟩
  have hC : ∃ C ∈ casesList, p = C.p ∧ q = C.q := ⟨case5_23, List.mem_cons_self, hcond, hv_eq⟩
  obtain ⟨C,mem,rfl,rfl⟩ := hC
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n=3^5*C.p^i*C.q^j*number ((t,e)::xs) := by
    rw [← aeq]; simpa only [number_cons,mul_assoc] using ne
  have r := apply_case hm (by rw [show C = case5_23 from List.mem_singleton.mp mem]; decide) hc pp qp pq ip jp tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 5) (h5b : 5 ∣ b) (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b) (hn17b : ¬ 17 ∣ b) (hn19b : ¬ 19 ∣ b) (h23b : 23 ∣ b)
    (bound : b*q<10^21) (odd : Odd (b*q))
    (abundant : (b*q).Abundant)
    (primitive : ∀ d∈(b*q).properDivisors,d.Deficient)
    (many : 4<(b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let n := b*q
  change 4<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  have ep : 5≤b.factorization 3 := by omega
  have threeb : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have three : 3∣n := dvd_mul_of_dvd_left threeb _
  have q3 : 3<q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeb,bp⟩)
  obtain ⟨xs,coords,hfive⟩ := primeCoordinates_three odd three
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q∣b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq,h,bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no,hq.factorization]
    simp
  have qmem : (q,n.factorization q)∈xs := by
    have h : (q,n.factorization q)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega),np.ne'⟩,rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h|h
    · have := congrArg Prod.fst h
      change q=3 at this
      omega
    · exact h
  have xmax : ∀ x∈xs,x.1≤q := by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h|h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime,h,bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have single :=  lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1,primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4≤xs.length := by
    have h := primeCoordinates_length n
    rw [coords,List.length_cons] at h
    omega
  have aeq : n.factorization 3 = 5 := by
    dsimp [n]
    rw [Nat.factorization_mul bp hq.ne_zero,hq.factorization]
    simpa [q3.ne,q3.ne'] using exp3
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  have hp_eq : p = 5 := by
    have h5n : 5 ∣ n := dvd_mul_of_dvd_left h5b _
    have h5mem : (5, n.factorization 5) ∈ (p, i) :: (v, l) :: (t, e) :: ys := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h5n, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change 5 = 3 at this; omega
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hp5 : 5 ≤ p := tail.1
      have hlt : p < 5 := (List.pairwise_cons.mp sorted).1 _ h
      omega
  have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
  have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; omega
  have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) List.mem_cons_self
  have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hvb : v ∣ b := by
    have hvmem : (v, l) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hvn : v ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hvmem).1
    rcases hvpr.dvd_mul.mp hvn with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq hvpr hq).mp h; omega
  have hv_ne7 : v ≠ 7 := fun h => hn7b (h ▸ hvb)
  have hv_ne11 : v ≠ 11 := fun h => hn11b (h ▸ hvb)
  have hv_ne13 : v ≠ 13 := fun h => hn13b (h ▸ hvb)
  have hv_ne17 : v ≠ 17 := fun h => hn17b (h ▸ hvb)
  have hv_ne19 : v ≠ 19 := fun h => hn19b (h ▸ hvb)
  have hv_eq : v = 23 := by
    have hrn : 23 ∣ n := dvd_mul_of_dvd_left h23b _
    have hrmem : (23, n.factorization 23) ∈ (v, l) :: (t, e) :: ys := by
      have h : (23, n.factorization 23) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hrn, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change 23 = 3 at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; change 23 = p at this; omega
        · exact h
    rcases List.mem_cons.mp hrmem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : v < 23 := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ h
      have : v ≠ 6 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 8 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 9 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 10 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 12 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 14 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 15 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 16 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 18 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 20 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 21 := fun h => by subst h; exact absurd hvpr (by decide)
      have : v ≠ 22 := fun h => by subst h; exact absurd hvpr (by decide)
      omega
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_eq
    single (by simp only [List.length_cons] at len;omega)

set_option maxHeartbeats 40000000 in
theorem seed5_23 : Seeded case5_23 :=
  start (g:=34) (k:=162) (n:=6987) (last:=69)
    (L:=[1, 3, 5, 9, 15, 23, 27, 45, 69]) (D:=[81, 115, 135, 207, 243, 345, 405, 621, 1035, 1215, 1863, 3105]) (by decide +kernel)

private def boot5_23_p1_q1_fn : ℕ → Bool := fun t => !(rough t) || powers t 126500000000 27945 52416 (bootstrap 8505 16 7 (t+2))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_23_p1_q1_c0_pl : PLift (testOdd boot5_23_p1_q1_fn 8 25 = true) := ⟨by decide +kernel⟩
theorem boot5_23_p1_q1_c0 : testOdd boot5_23_p1_q1_fn 8 25 = true := boot5_23_p1_q1_c0_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_23_p1_q1_c1_pl : PLift (testOdd boot5_23_p1_q1_fn 39 41 = true) := ⟨by decide +kernel⟩
theorem boot5_23_p1_q1_c1 : testOdd boot5_23_p1_q1_fn 39 41 = true := boot5_23_p1_q1_c1_pl.down

theorem boot5_23_p1_q1_m0 : testOdd boot5_23_p1_q1_fn 47 25 = true := by
  have h := testOdd_split (a:=8) (b:=39) boot5_23_p1_q1_c0 (by simpa only [show 25 + 2 * 8 = 41 by decide] using boot5_23_p1_q1_c1)
  simpa only [show 8 + 39 = 47 by decide] using h

theorem boot5_23_p1_q1 : bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) 27945 52416 = true := by
  refine bootstrap_unfold (by decide +kernel) ?_
  have hcnt : (min (126500000000 / 27945 + 1) (ceiling 27945 (52416 / (2 * 27945 - 52416) + 1 + 1) 12) - 25 + 1) / 2 = 47 := by decide +kernel
  have hlo : (if Nat.beq ((case5_23.q + 2) % 2) 1 then case5_23.q + 2 else case5_23.q + 2 + 1) = 25 := by decide +kernel
  have hmin : caseMinM case5_23 = 8505 := by decide +kernel
  have hmult : caseMult case5_23 = 16 := by decide +kernel
  unfold testRange
  dsimp only
  rw [hlo, hcnt, hmin, hmult]
  exact boot5_23_p1_q1_m0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_23_p1_q2_pl : PLift (bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) 642735 1207752 = true) := ⟨by decide +kernel⟩
theorem boot5_23_p1_q2 : bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) 642735 1207752 = true := boot5_23_p1_q2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_23_p1_q3_pl : PLift (powLoop case5_23.q 1890359168241965974 (fun m s => bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) m s) 28 642735 1207752 2184 = true) := ⟨by decide +kernel⟩
theorem boot5_23_p1_q3 : powLoop case5_23.q 1890359168241965974 (fun m s => bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) m s) 28 642735 1207752 2184 = true := boot5_23_p1_q3_pl.down

theorem boot5_23_1 : scanBoot1 case5_23 = true := by
  unfold scanBoot1
  dsimp only
  have hq2 : powLoop case5_23.q 1890359168241965974 (fun m s => bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) m s) 29 27945 52416 2184 = true :=
    powLoop_split
      (by rw [show 27945 * case5_23.q = 642735 by decide, show 52416 * case5_23.q + 2184 = 1207752 by decide]; simp only [boot5_23_p1_q2, Bool.or_true])
      (by rw [show 27945 * case5_23.q = 642735 by decide, show 52416 * case5_23.q + 2184 = 1207752 by decide]; exact boot5_23_p1_q3)
  have hq : powers case5_23.q 1890359168241965974 1215 2184 (fun m s => bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) m s) = true :=
    powers_split
      (by rw [show 1215 * case5_23.q = 27945 by decide, show 2184 * case5_23.q + 2184 = 52416 by decide]; simp only [boot5_23_p1_q1, Bool.or_true])
      (by rw [show 1215 * case5_23.q = 27945 by decide, show 2184 * case5_23.q + 2184 = 52416 by decide]; exact hq2)
  rw [show (10 ^ 21 - 1) / case5_23.q ^ 2 + 1 = 1890359168241965974 by decide,
      show 3 ^ 5 * case5_23.p = 1215 by decide,
      show powerSum 3 5 * case5_23.p + powerSum 3 5 = 2184 by decide, hq]
  simp only [Bool.or_true]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_23_p2_q1_pl : PLift (bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) 139725 270816 = true) := ⟨by decide +kernel⟩
theorem boot5_23_p2_q1 : bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) 139725 270816 = true := boot5_23_p2_q1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_23_p2_q2_pl : PLift (powLoop case5_23.q 1890359168241965974 (fun m s => bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) m s) 29 139725 270816 11284 = true) := ⟨by decide +kernel⟩
theorem boot5_23_p2_q2 : powLoop case5_23.q 1890359168241965974 (fun m s => bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) m s) 29 139725 270816 11284 = true := boot5_23_p2_q2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_23_p3_pl : PLift (powLoop case5_23.p 1890359168241965974 (fun m s => powers case5_23.q 1890359168241965974 m s fun m s => bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) m s) 28 6075 11284 364 = true) := ⟨by decide +kernel⟩
theorem boot5_23_p3 : powLoop case5_23.p 1890359168241965974 (fun m s => powers case5_23.q 1890359168241965974 m s fun m s => bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) m s) 28 6075 11284 364 = true := boot5_23_p3_pl.down

theorem boot5_23_2 : scanBoot2 case5_23 = true := by
  unfold scanBoot2
  dsimp only
  have hp2 : powers case5_23.q 1890359168241965974 6075 11284 (fun m s => bootstrap (caseMinM case5_23) (caseMult case5_23) 8 (case5_23.q+2) m s) = true :=
    powers_split
      (by rw [show 6075 * case5_23.q = 139725 by decide, show 11284 * case5_23.q + 11284 = 270816 by decide]; simp only [boot5_23_p2_q1, Bool.or_true])
      (by rw [show 6075 * case5_23.q = 139725 by decide, show 11284 * case5_23.q + 11284 = 270816 by decide]; exact boot5_23_p2_q2)
  rw [show (10 ^ 21 - 1) / case5_23.q ^ 2 + 1 = 1890359168241965974 by decide,
      show 3 ^ 5 * case5_23.p = 1215 by decide,
      show powerSum 3 5 * case5_23.p + powerSum 3 5 = 2184 by decide,
      show powerSum 3 5 = 364 by decide]
  exact powLoop_split
    (by rw [show 1215 * case5_23.p = 6075 by decide, show 2184 * case5_23.p + 364 = 11284 by decide, hp2]; simp only [Bool.or_true])
    (by rw [show 1215 * case5_23.p = 6075 by decide, show 2184 * case5_23.p + 364 = 11284 by decide]; exact boot5_23_p3)

theorem boot5_23 : scanBoot case5_23 = true := powers_split boot5_23_1 boot5_23_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_2_1_pl : PLift (scanGap1 case5_23 2 = true) := ⟨by decide +kernel⟩
theorem gap5_23_2_1 : scanGap1 case5_23 2 = true := gap5_23_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_2_2_pl : PLift (scanGap2 case5_23 2 = true) := ⟨by decide +kernel⟩
theorem gap5_23_2_2 : scanGap2 case5_23 2 = true := gap5_23_2_2_pl.down

theorem gap5_23_2 : scanGap case5_23 2 = true := powers_split gap5_23_2_1 gap5_23_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_7_1_pl : PLift (scanGap1 case5_23 7 = true) := ⟨by decide +kernel⟩
theorem gap5_23_7_1 : scanGap1 case5_23 7 = true := gap5_23_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_7_2_pl : PLift (scanGap2 case5_23 7 = true) := ⟨by decide +kernel⟩
theorem gap5_23_7_2 : scanGap2 case5_23 7 = true := gap5_23_7_2_pl.down

theorem gap5_23_7 : scanGap case5_23 7 = true := powers_split gap5_23_7_1 gap5_23_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_11_1_pl : PLift (scanGap1 case5_23 11 = true) := ⟨by decide +kernel⟩
theorem gap5_23_11_1 : scanGap1 case5_23 11 = true := gap5_23_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_11_2_pl : PLift (scanGap2 case5_23 11 = true) := ⟨by decide +kernel⟩
theorem gap5_23_11_2 : scanGap2 case5_23 11 = true := gap5_23_11_2_pl.down

theorem gap5_23_11 : scanGap case5_23 11 = true := powers_split gap5_23_11_1 gap5_23_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_22_1_pl : PLift (scanGap1 case5_23 22 = true) := ⟨by decide +kernel⟩
theorem gap5_23_22_1 : scanGap1 case5_23 22 = true := gap5_23_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_22_2_pl : PLift (scanGap2 case5_23 22 = true) := ⟨by decide +kernel⟩
theorem gap5_23_22_2 : scanGap2 case5_23 22 = true := gap5_23_22_2_pl.down

theorem gap5_23_22 : scanGap case5_23 22 = true := powers_split gap5_23_22_1 gap5_23_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_34_1_pl : PLift (scanGap1 case5_23 34 = true) := ⟨by decide +kernel⟩
theorem gap5_23_34_1 : scanGap1 case5_23 34 = true := gap5_23_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_23_34_2_pl : PLift (scanGap2 case5_23 34 = true) := ⟨by decide +kernel⟩
theorem gap5_23_34_2 : scanGap2 case5_23 34 = true := gap5_23_34_2_pl.down

theorem gap5_23_34 : scanGap case5_23 34 = true := powers_split gap5_23_34_1 gap5_23_34_2

theorem scan5_23 : ScanOK case5_23 := ⟨boot5_23, fun z hz => by
  simp only [case5_23, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact gap5_23_2
  · exact gap5_23_7
  · exact gap5_23_11
  · exact gap5_23_22
  · exact gap5_23_34
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed5_23, scan5_23⟩, by simp⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T,sub,s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply,← Nat.cast_sum,s,Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T,?_,val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd,?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.ThreeHighSingleChild2

theorem omaChildProof2 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro b q h3eq h5b hn7b hn11b hn13b hn17b hn19b h23b hb hq _hq3 _cop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingleChild2.filtered abundant (OMA.ThreeHighSingleChild2.represent OMA.ThreeHighSingleChild2.verified
    b q hb hq largest h3eq h5b hn7b hn11b hn13b hn17b hn19b h23b bound odd abundant primitive card)

end

section

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1: v_3=5, 5∣b
-- Adapted under Apache-2.0 from merged upstream proofs Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1, H2.R1.H1.R1.H1, and H3.R1.H3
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
namespace OMA.ThreeHighSingleChild3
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
    testRange lo (ceiling m (a+1) 12) fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (next (t+2))))

def walk (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, minRem, q, m, s => step z minRem (walk z k (minRem - 1)) q m s

structure Case where
  p : ℕ
  q : ℕ
  gaps : List ℕ

def isTight (C : Case) : Bool :=
  C.gaps.all fun z => decide (z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps)

def caseMult (C : Case) : ℕ := if isTight C then 16 else 48

def caseMinM (C : Case) : ℕ := if isTight C then 8505 else 13365

def bootstrap (minM mult : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i+1, b, m, s =>
    (Nat.ble 220000000000 m || Nat.ble (2*m) s) ||
    ((Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) &&
     testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) fun t =>
       !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2)))


theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m*p) || f (m*p) (s*p + s₀)) = true)
    (h2 : powLoop p cap f k (m*p) (s*p + s₀) s₀ = true) :
    powLoop p cap f (k + 1) m s s₀ = true := by
  rw [powLoop]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with hcap | hf
  · exact Or.inl hcap
  · exact Or.inr ⟨hf, h2⟩

theorem testOdd_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testOdd f a s = true) (h2 : testOdd f b (s + 2 * a) = true) :
    testOdd f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa using h2
  | succ a ih =>
    simp only [Nat.succ_add, testOdd, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 ?_⟩
    simpa only [show s + 2 + 2 * a = s + 2 * (a + 1) by omega] using h2

theorem bootstrap_unfold {minM mult i b m s : ℕ}
    (hhead : (Nat.ble minM m && (Nat.ble (s+1152) (2*m) || Nat.ble (mult * ceiling m (s/(2*m-s)+1+1) 12) m)) = true)
    (hrange : testRange b (min (220000000000/m+1) (ceiling m (s/(2*m-s)+1+1) 12)) (fun t =>
      !(rough t) || powers t 220000000000 m s (bootstrap minM mult i (t+2))) = true) :
    bootstrap minM mult (i+1) b m s = true := by
  simp only [bootstrap, hhead, hrange, Bool.and_true, Bool.or_true]

theorem walk_unfold {z k minRem q m s : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s-z)%(2*m-s)) 0) || Nat.blt ((s-z)/(2*m-s)) q || Nat.ble (10^21) (m*((s-z)/(2*m-s)))) = true)
    (hrange : testRange (max q (s/(2*m-s)+1)) (ceiling m (s/(2*m-s)+1+1) 12) (fun t =>
      !(rough t) || powers t ((10^21-1)/t+1) m s (walk z k (minRem - 1) (t+2))) = true) :
    walk z (k+1) minRem q m s = true := by
  simp only [walk, step, hhead, hrange, Bool.and_true, Bool.or_true]

def scanBoot (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 5) fun m s =>
  powers C.q cap m s fun m s =>
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot1 (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s

def scanBoot2 (C : Case) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s) 29 (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) (powerSum 3 5)

def scanGap (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powers C.p cap h (powerSum 3 5) fun m s =>
  powers C.q cap m s fun m s =>
    ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap1 (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  Nat.ble cap (h*C.p) ||
    powers C.q cap (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s

def scanGap2 (C : Case) (z : ℕ) :=
  let h := 3^5
  let cap := (10^21-1)/(C.q^2)+1
  powLoop C.p cap (fun m s =>
    powers C.q cap m s fun m s =>
      ((Nat.beq (s % 4) 0 && !(Nat.beq (z % 4) 2)) || !(Nat.beq (z % Nat.gcd (2*m) s) 0)) || walk z 12 2 (C.q+2) m s) 29 (h*C.p) (powerSum 3 5*C.p + powerSum 3 5) (powerSum 3 5)

def ScanOK (C : Case) : Prop :=
  scanBoot C = true ∧ ∀ z ∈ C.gaps, scanGap C z = true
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
    (len : xs.length+1≤12) (fuel : xs.length+1≤k)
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
      simp only [List.length_nil] at hmin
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

theorem bootstrap_bound {minM mult b m s i : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<220000000000) : minM ≤ m ∧ (s+1152≤2*m ∨ mult * ceiling m (s/(2*m-s)+1+1) 12 ≤ m) := by
  cases i with
  | zero => simp [bootstrap] at ok
  | succ i =>
    simp only [bootstrap,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootstrap_extend {minM mult b m s i t e : ℕ} (ok : bootstrap minM mult i b m s = true) (df : s<2*m)
    (h : m<220000000000) (mp : 0 < m) (tlo : b≤t) (prime : t.Prime) (ep : 0<e) (tp : 7<t)
    (cup : t < ceiling m (s/(2*m-s)+1+1) 12)
    (le : m*t^e<220000000000) : bootstrap minM mult (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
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
def Case.base (C : Case) := 243*C.p*C.q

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
  lower : 5 ≤ C.p ∧ 7 ≤ C.q
  small : ∀ z ∈ C.gaps, z ≤ 310
  safe : ∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base
  tiny : ∀ z ∈ C.gaps, z < 11*(C.q+2)
  sparse : ∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps
  seed : Scaled C C.base
  bank : ∃ B, ∀ p ∈ [3,C.p,C.q], bankOK B C.base p

private def seedCheck (C : Case) (g k n last : ℕ) (L D : List ℕ) : Prop :=
  (5 ≤ C.p ∧ 7 ≤ C.q) ∧ g ≤ 310 ∧ (∀ z ∈ C.gaps, z ≤ g) ∧
  (∀ z ∈ C.gaps, ∀ p ∈ [3,C.p,C.q], 4*((z+9)*p) ≤ C.base) ∧
  (∀ z ∈ C.gaps, z < 11*(C.q+2)) ∧ (∀ z ∈ C.gaps, ∃ i ∈ List.range 10, z+i ∉ C.gaps) ∧
  L.Nodup ∧ (∀ d ∈ L, d ∣ C.base ∧ d < C.base ∧ d ≤ last) ∧
  (List.range (k+1)).all (fun z => decide (z ∈ C.gaps) || possible L z) = true ∧
  grow g C.base n k last D = true ∧ C.base ≤ 4*n ∧
  ∀ p ∈ [3,C.p,C.q], bankOK ((L++D).take 10) C.base p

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
    (mem : p ∈ [3,C.p,C.q]) : Reserve C C.base p := by
  intro z le
  have low : 1215*p ≤ C.base := by
    have pl := hm.lower.1
    have ql := hm.lower.2
    unfold Case.base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> nlinarith
  have ub : 303≤z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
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

private theorem tight_reserve {C : Case} {p B : ℕ} (sc : Scaled C B)
    (hp : p.Prime) (ht : isTight C = true) (pl : C.q+2≤p)
    (size : 16*p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  have htg : ∀ z ∈ C.gaps, z < 2 * (C.q + 2) ∧ z + 1 ∉ C.gaps := by
    intro z hz
    have h := List.all_eq_true.mp ht z hz
    simpa [decide_eq_true_eq] using h
  intro z le
  have ub : 4 ≤ z/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  obtain ⟨i, hi, out⟩ : ∃ i ∈ List.range 2, z/p - 3 + i ∉ C.gaps := by
    by_cases h : z/p - 3 ∈ C.gaps
    · exact ⟨1, by decide, (htg _ h).2⟩
    · exact ⟨0, by decide, h⟩
  have hi' := List.mem_range.mp hi
  have vmin : 2 * p ≤ (3 - i) * p := Nat.mul_le_mul_right p (by omega)
  have vmax : (3 - i) * p ≤ 3 * p := Nat.mul_le_mul_right p (by omega)
  have rem := Nat.mod_lt z hp.pos
  obtain ⟨n, hbn, cov⟩ := sc
  have htiny : ∀ w ∈ C.gaps, w < 2 * p := fun w hw => by have := (htg w hw).1; omega
  obtain ⟨T, sub, eq⟩ := cov (z%p + (3 - i)*p) (by omega) (fun h => by have := htiny _ h; omega)
  refine ⟨3 - i, by omega, ?_, T, sub, ?_, eq⟩
  · rwa [show z/p - (3 - i) = z/p - 3 + i by omega]
  · exact fun d hd dv => nd (dv.trans (Nat.mem_properDivisors.mp (sub hd)).1)

private theorem large_reserve {C : Case} {p B : ℕ} (hm : Seeded C) (sc : Scaled C B)
    (hp : p.Prime) (pl : C.q+2≤p) (size : caseMinM C ≤ B ∧ caseMult C * p ≤ B) (nd : ¬p ∣ B) : Reserve C B p := by
  by_cases ht : isTight C = true
  · have hmult : caseMult C = 16 := by simp [caseMult, ht]
    rw [hmult] at size
    exact tight_reserve sc hp ht pl size.2 nd
  · have hmult : caseMult C = 48 := by simp [caseMult, ht]
    have hmin : caseMinM C = 13365 := by simp [caseMinM, ht]
    rw [hmult, hmin] at size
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

def case5_29 : Case := ⟨5,29,[2, 7, 11, 22, 26, 67]⟩
def case5_31 : Case := ⟨5,31,[2, 7, 11, 22, 26, 38]⟩
def case5_37 : Case := ⟨5,37,[2, 7, 11, 22, 26, 34, 71]⟩
def case5_41 : Case := ⟨5,41,[2, 7, 11, 22, 26, 34, 38, 67, 79]⟩
def case5_43 : Case := ⟨5,43,[2, 7, 11, 22, 26, 34, 38]⟩
def case5_47 : Case := ⟨5,47,[2, 7, 11, 22, 26, 34, 38]⟩
def case5_53 : Case := ⟨5,53,[2, 7, 11, 22, 26, 34, 38, 79]⟩
def case5_59 : Case := ⟨5,59,[2, 7, 11, 22, 26, 34, 38]⟩
def case5_61 : Case := ⟨5,61,[2, 7, 11, 22, 26, 34, 38, 83]⟩
def case5_67 : Case := ⟨5,67,[2, 7, 11, 22, 26, 34, 38]⟩
def case5_71 : Case := ⟨5,71,[2, 7, 11, 22, 26, 34, 38, 67]⟩
def case5_73 : Case := ⟨5,73,[2, 7, 11, 22, 26, 34, 38, 67, 71, 107]⟩
def case5_79 : Case := ⟨5,79,[2, 7, 11, 22, 26, 34, 38, 67, 71]⟩
def case5_83 : Case := ⟨5,83,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 202]⟩
def case5_89 : Case := ⟨5,89,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 115]⟩
def case5_97 : Case := ⟨5,97,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 119]⟩
def case5_101 : Case := ⟨5,101,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 103]⟩
def case5_103 : Case := ⟨5,103,[2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 206, 218]⟩
def casesList := [case5_29, case5_31, case5_37, case5_41, case5_43, case5_47, case5_53, case5_59, case5_61, case5_67, case5_71, case5_73, case5_79, case5_83, case5_89, case5_97, case5_101, case5_103]


theorem width {minM mult m s t e b i : ℕ} {xs : Coordinates}
    (hmin : minM ≤ 13365) (hmult : mult ≤ 48)
    (ok : m<220000000000 → bootstrap minM mult i b m s = true) (df : s < 2*m)
    (fit : TailFits b ((t,e)::xs))
    (len : xs.length+1≤12) (nlt : m*number ((t,e)::xs)<10^21)
    (ab : 2*(m*number ((t,e)::xs)) < s*divisorSum ((t,e)::xs)) : minM ≤ m ∧ mult*t ≤ m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  have low : minM ≤ m := by
    by_cases h : m < 220000000000
    · exact (bootstrap_bound (ok h) df h).1
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have h : m<220000000000 := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length+1 ≠ 0) t).trans minpow
    have x := Nat.mul_le_mul big (bad.le.trans ((Nat.mul_le_mul_right t hmult).trans (Nat.mul_le_mul_left 48 t1)))
    nlinarith only [big,x,nlt]
  rcases (bootstrap_bound (ok h) df h).2 with bound | hceil
  · have d : 1152≤2*m-s := by omega
    have h48 : m < 48 * t := bad.trans_le (Nat.mul_le_mul_right t hmult)
    nlinarith only [slope',h48,Nat.mul_le_mul_right t d,Nat.mul_le_mul_left (2*m) len]
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : mult * t ≤ mult * ceiling m (s/(2*m-s)+1+1) 12 := Nat.mul_le_mul_left mult cup.le
    omega

theorem scale_tail {C : Case} {xs : Coordinates} {b m s i : ℕ}
    (hm : Seeded C) (sc : Scaled C m) (mp : 0 < m) (pp : Prefix b m s) (ql : C.q+2≤b)
    (fit : TailFits b xs) (len : xs.length≤12)
    (fuel : 220000000000 ≤ m*9^i) (ok : m<220000000000 → bootstrap (caseMinM C) (caseMult C) i b m s = true)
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
    have hminC : caseMinM C ≤ 13365 := by unfold caseMinM; split <;> decide
    have hmultC : caseMult C ≤ 48 := by unfold caseMult; split <;> decide
    have w := width hminC hmultC ok df fit len nlt ab
    have bank := large_reserve hm sc tp tlow w (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powers (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m*t^e*9^(i-1) := by
      rcases i with _|j
      · simpa only [Nat.zero_sub,pow_zero,mul_one] using fuel.trans (Nat.mul_le_mul_right (9^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · rw [pow_succ',←mul_assoc] at fuel
        exact fuel.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powL))
    have safe : m*t^e<220000000000 → bootstrap (caseMinM C) (caseMult C) (i-1) (t+2) (m*t^e) (s*powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootstrap_extend (ok h) df h mp bt tp ep (by omega) ceilingLim sm
    rw [number_cons,←mul_assoc] at nlt prim ⊢
    exact ih st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len;omega)
      more safe nlt (by simpa only [number,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ab) prim
def possiblePair (a b c : ℕ) := ∃ r ∈ List.range 12, 2 ≤ r ∧
    a*b*pMin c r ≤ 4115226337448559670 ∧
    4*((a-1)*(b-1)*pDen c r) < 3*(a*b*pNum c r)

instance (a b c : ℕ) : Decidable (possiblePair a b c) := by unfold possiblePair; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window {p q i j : ℕ} {xs : Coordinates}
    (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 2 ≤ xs.length) (lu : xs.length < 12)
    (pos : 0 < number ((p,i)::(q,j)::xs))
    (cap : number ((p,i)::(q,j)::xs) ≤ 4115226337448559670)
    (hi : 4*number ((p,i)::(q,j)::xs) < 3*divisorSum ((p,i)::(q,j)::xs))
    {a b c : ℕ} (ap : 1 < a) (aq : 1 < b) (ac : 1 < c)
    (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) : possiblePair a b c := by
  refine ⟨xs.length,List.mem_range.mpr lu,len,?_,?_⟩
  · change p^i*(q^j*number xs) ≤ _ at cap
    rw [← mul_assoc] at cap
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (pMin_le fit)) cap
  let ys := (p,i)::(q,j)::xs
  have low : (4:ℚ)/3 < (divisorSum ys:ℚ)/number ys := by
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    exact_mod_cast (by rw [mul_comm _ 3]; exact hi : 4*number ys < divisorSum ys*3)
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
  have ub : (4:ℚ)/3 < (↑a*↑b*↑(pNum c xs.length))/(↑(a-1)*↑(b-1)*↑(pDen c xs.length)) := by
    simpa only [limitingIndex,Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),
      Nat.cast_one,div_mul_div_comm] using bound
  rw [div_lt_div_iff₀ (by norm_num) hp,mul_comm _ (3:ℚ)] at ub
  exact_mod_cast ub



set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def candidates_pl : PLift (∀ q ∈ List.range 106, 29 ≤ q → q.Prime →
    possiblePair 5 q (q+2) → ∃ C ∈ casesList, 5 = C.p ∧ q = C.q) := ⟨by decide +kernel⟩

theorem candidates : ∀ q ∈ List.range 106, 29 ≤ q → q.Prime →
    possiblePair 5 q (q+2) → ∃ C ∈ casesList, 5 = C.p ∧ q = C.q := candidates_pl.down

theorem chooseCase {q : ℕ} (ql : 29 ≤ q) (qp : q.Prime)
    (poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ 5 → b ≤ q → c ≤ q+2 → possiblePair a b c) :
    ∃ C ∈ casesList, 5 = C.p ∧ q = C.q := by
  have qu : q < 106 := by
    by_contra! bad
    exact (by decide +kernel : ¬ possiblePair 5 106 108)
      (poss 5 106 108 (by decide) (by decide) (by decide) le_rfl bad (by omega))
  exact candidates q (List.mem_range.mpr qu) ql qp (poss 5 q _ (by decide) (by omega) (by omega) le_rfl le_rfl le_rfl)

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega
theorem cofactor_facts {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 5≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    n = 3^(n.factorization 3)*number xs ∧
    0 < number xs ∧ number xs ≤ 4115226337448559670 ∧ 4*number xs < 3*divisorSum xs ∧
    (∑ d ∈ n.divisors,d) = powerSum 3 (n.factorization 3)*divisorSum xs ∧
    4*((∑ d ∈ n.divisors,d) - 2*n) ≤ n := by
  let a := n.factorization 3
  have a9 : 5≤a := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have g := powerSum_three a
  have gp := powerSum_three (a-1)
  rw [show a-1+1=a by omega] at gp
  rw [pow_succ] at g
  rw [powRel] at gp
  have low : 4*number xs<3*divisorSum xs := by
    by_contra! bad
    have v := Nat.mul_le_mul_left (3^a) bad
    have eq := congrArg (fun z => z*divisorSum xs) g
    nlinarith
  have powCap : 243 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0<3) a9
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  have small : divisorSum xs < 2*number xs := by
    apply (deficient_iff_divisorSum_lt validTail).mp
    apply hprim
    rw [Nat.mem_properDivisors,nEq]
    exact ⟨dvd_mul_left ..,by omega⟩
  refine ⟨nEq,mp,by norm_num at hn; omega,low,sigmaEq,?_⟩
  have ex : powerSum 3 a * divisorSum xs < 2*n+divisorSum xs := by
    have e : powerSum 3 a = 3*powerSum 3 (a-1)+1 := by
      rw [← powerSum_succ_mul,show a-1+1=a by omega]
    rw [e,nEq,powRel]
    nlinarith
  rw [sigmaEq]
  omega

theorem first_lift {C : Case} {a i j : ℕ} (hm : Seeded C) (pp : C.p.Prime) (qp : C.q.Prime)
    (a5 : 5≤a) (ip : 0 < i) (jp : 0 < j) : Scaled C (3^a*C.p^i*C.q^j) := by
  have bp : 0<C.base := Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos
  have sf := lift_powers (dvd_refl _) bp hm.seed (by decide : Nat.Prime 3)
    (small_reserve hm (by decide) (by simp)) (a-5)
  have sp := lift_powers (dvd_mul_right C.base (3^(a-5))) (Nat.mul_pos bp (by positivity)) sf pp
    (small_reserve hm pp (by simp)) (i-1)
  have sq := lift_powers (dvd_mul_of_dvd_left (dvd_mul_right C.base (3^(a-5))) _)
    (Nat.mul_pos (Nat.mul_pos bp (by positivity)) (pow_pos pp.pos _)) sp qp
    (small_reserve hm qp (by simp)) (j-1)
  have e3 : 3^a=243*3^(a-5) := by
    rw [show (243:ℕ)=3^5 by decide,←pow_add,show 5+(a-5)=a by omega]
  have ep : C.p^i=C.p*C.p^(i-1) := by rw [←pow_succ',show i-1+1=i by omega]
  have eq : C.q^j=C.q*C.q^(j-1) := by rw [←pow_succ',show j-1+1=j by omega]
  rw [e3,ep,eq]
  unfold Case.base at sq
  convert sq using 1
  ring

theorem scan_extract {C : Case} {i j : ℕ} (hm : Seeded C) (ok : ScanOK C)
    (ip : 0 < i) (jp : 0 < j)
    (lt : 3^5*C.p^i*C.q^j*C.q^2 < 10^21) :
    let m := 3^5*C.p^i*C.q^j
    let s := powerSum 3 5*powerSum C.p i*powerSum C.q j
    bootstrap (caseMinM C) (caseMult C) 8 (C.q+2) m s = true ∧
    ∀ z ∈ C.gaps, (4 ∣ s → z%4=2) → Nat.gcd (2*m) s ∣ z → walk z 12 2 (C.q+2) m s = true := by
  obtain ⟨pl,ql⟩ := hm.lower
  have qpow : 0<C.q^2 := by positivity
  have cap : (10^21-1)/C.q^2+1≤10^21 := by have := Nat.div_le_self (10^21-1) (C.q^2);omega
  have small : 3^5*C.p^i*C.q^j < (10^21-1)/C.q^2+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le qpow).mpr (by omega))
  have qpos : 0<C.q^j := by positivity
  have ppos : 0<C.p^i := by positivity
  have b₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) ok.1
  have b₂ := powers_sound (by omega) jp (by positivity) cap small b₁
  refine ⟨b₂,?_⟩
  intro z hz mod4 dvd
  have g₁ := powers_sound pl ip (by positivity) cap ((Nat.le_mul_of_pos_right _ qpos).trans_lt small) (ok.2 z hz)
  have x := powers_sound (by omega) jp (by positivity) cap small g₁
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false_iff] at x
  exact x.resolve_left (by rintro (⟨h,u⟩|v); exact u (mod4 (Nat.dvd_of_mod_eq_zero h)); exact v (Nat.mod_eq_zero_of_dvd dvd))

set_option maxHeartbeats 1200000 in
theorem apply_case {C : Case} {i j t e z : ℕ} {xs : Coordinates}
    (hm : Seeded C) (scanOK : ScanOK C) (pp : C.p.Prime) (qp : C.q.Prime)
    (pq : C.p+2 ≤ C.q) (ip : 0 < i) (jp : 0 < j)
    (fit : TailFits (C.q+2) ((t,e)::xs)) (rep : LastSingle ((t,e)::xs))
    (ll : 2≤xs.length+1) (lu : xs.length+1 ≤ 12) (zp : 0<z) (odd : Odd (3^5*C.p^i*C.q^j*number ((t,e)::xs))) :
    let m := 3^5*C.p^i*C.q^j
    let s := powerSum 3 5*powerSum C.p i*powerSum C.q j
    let n := m*number ((t,e)::xs)
    n<10^21 → (∀ d∈n.properDivisors,d.Deficient) → s*divisorSum ((t,e)::xs)=2*n+z →
    4*z ≤ n → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = z := by
  intro m s n lt prim eq half
  obtain ⟨pl,ql⟩ := hm.lower
  have mp : 0 < m := by dsimp only [m];positivity
  have inv : Prefix (C.q+2) m s := by
    have h : Prefix 3 1 1 := by
      constructor
      · decide
      · intro t tp td
        have := Nat.eq_one_of_dvd_one td;omega
    have h₃ := h.extend (j:=5) le_rfl Nat.prime_three
    simpa only [one_mul] using
      ((h₃.extend (j:=i) pl pp).extend (j:=j) pq qp)
  have cap : m*C.q^2<10^21 := by
    have lb := fit.1
    have pc : C.q^2 ≤ number ((t,e)::xs) :=
      (Nat.pow_le_pow_left (by omega : C.q≤t) 2).trans
        ((Nat.pow_le_pow_right fit.2.2.1.pos (by omega : 2≤xs.length+1)).trans (power_min fit))
    exact (Nat.mul_le_mul_left _ pc).trans_lt lt
  obtain ⟨boot,checks⟩ := scan_extract hm scanOK ip jp cap
  have init := first_lift (a:=5) hm pp qp (by omega) ip jp
  have enough : 220000000000 ≤ m*9^8 := by
    have v : 243 ≤ 3^5 := by decide
    have h : 8505 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul v (pl.trans (Nat.le_self_pow ip.ne' _)))
      (ql.trans (Nat.le_self_pow jp.ne' _))
    omega
  have ab : 2*n < s*divisorSum ((t,e)::xs) := by omega
  obtain ⟨u,uh,cov⟩ := scale_tail hm init mp inv le_rfl fit lu enough (fun _ => boot) lt ab prim
  apply cov z (by have h : n ≤ 4*u := uh;omega)
  intro gap
  have sz : z < s := by
    have p1 : 243≤powerSum 3 5 := (by decide : 243 ≤ 3^5).trans (pow_le_sum _ _)
    have p2 := Nat.mul_le_mul p1 ((pl.trans (Nat.le_self_pow ip.ne' _)).trans (pow_le_sum _ _))
    have p3 := Nat.le_mul_of_pos_right (powerSum 3 5*powerSum C.p i) (sPos qp.pos j)
    have := hm.small _ gap
    unfold s
    omega
  have gd : Nat.gcd (2*m) s ∣ z := by
    have div := (Nat.gcd_dvd_right (2*m) s).trans (dvd_of_mul_right_eq _ eq)
    dsimp only [n] at div
    rw [←mul_assoc 2 m (number ((t,e)::xs))] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr div
  have mod4 : 4 ∣ s → z%4=2 := by
    intro h
    obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left h (divisorSum ((t,e)::xs))
    obtain ⟨u,hu⟩ : Odd n := odd
    omega
  exact walk_sound (checks z gap mod4 gd) ll (by omega) mp sz zp fit rep lu lu lt eq

set_option maxHeartbeats 1400000 in
theorem select_case (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    {n p q t i j e : ℕ} {xs : Coordinates} (aeq : n.factorization 3 = 5)
    (hn : n<10^21) (odd : Odd n) (ha : n.Abundant) (prim : ∀ d∈n.properDivisors,d.Deficient)
    (coords : primeCoordinates n=(3,n.factorization 3)::(p,i)::(q,j)::(t,e)::xs)
    (fit : TailFits 5 ((p,i)::(q,j)::(t,e)::xs)) (hcond : p = 5) (hv_ge : 29 ≤ q) (rep : LastSingle ((t,e)::xs))
    (len : 2 ≤ xs.length+1) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  obtain ⟨ne,positive,cap,high,sv,half⟩ := cofactor_facts hn odd ha prim (by omega) coords
  have lu : xs.length+1 < 12 := by
    by_contra! bad
    have ub := pMin_le fit
    have ld : 14≤((p,i)::(q,j)::(t,e)::xs).length := by simp only [List.length_cons];omega
    have h := (pMin_mono_length (by decide : 1≤5) ld).trans (ub.trans cap)
    exact (by decide +kernel : ¬ pMin 5 14≤4115226337448559670) h
  obtain ⟨pl,_,pp,_,ip,pq,_,qp,_,jp,tl⟩ := fit
  have _poss : ∀ a b c : ℕ, 1<a → 1<b → 1<c → a ≤ p → b ≤ q → c ≤ q+2 → possiblePair a b c := by
    intro d f g hd hf hg dp fq gt
    exact window (xs:=(t,e)::xs) pp qp ip jp len lu positive cap high hd hf hg dp fq
      ⟨gt.trans tl.1,tl.2⟩
  have hC : ∃ C ∈ casesList, p = C.p ∧ q = C.q := by subst hcond; exact chooseCase hv_ge qp _poss
  obtain ⟨C,mem,rfl,rfl⟩ := hC
  obtain ⟨hm,hc⟩ := certificate C mem
  let z := (∑ d ∈ n.divisors,d) - 2*n
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have zp : 0<z := Nat.sub_pos_of_lt ab
  have eq : (∑ d ∈ n.divisors,d) = 2*n+z := (Nat.add_sub_of_le ab.le).symm
  have nform : n=3^5*C.p^i*C.q^j*number ((t,e)::xs) := by
    rw [← aeq]; simpa only [number_cons,mul_assoc] using ne
  have r := apply_case hm hc pp qp pq ip jp tl rep len (by omega) zp (by rwa [←nform])
  dsimp only at r
  rw [←nform] at r
  exact r hn prim (by rw [←eq,sv,aeq];simp only [divisorSum,List.map_cons,List.prod_cons,mul_assoc]) half

set_option maxHeartbeats 1600000 in
theorem represent (certificate : ∀ C ∈ casesList, Seeded C ∧ ScanOK C)
    (b q : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : b.factorization 3 = 5) (h5b : 5 ∣ b) (hn7b : ¬ 7 ∣ b) (hn11b : ¬ 11 ∣ b) (hn13b : ¬ 13 ∣ b) (hn17b : ¬ 17 ∣ b) (hn19b : ¬ 19 ∣ b) (hn23b : ¬ 23 ∣ b)
    (bound : b*q<10^21) (odd : Odd (b*q))
    (abundant : (b*q).Abundant)
    (primitive : ∀ d∈(b*q).properDivisors,d.Deficient)
    (many : 4<(b*q).primeFactors.card) :
    let n := b*q
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n := by
  let n := b*q
  change 4<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  have threeb : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have three : 3∣n := dvd_mul_of_dvd_left threeb _
  have q3 : 3<q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeb,bp⟩)
  obtain ⟨xs,coords,hfive⟩ := primeCoordinates_three odd three
  have factorQ : n.factorization q = 1 := by
    have no : ¬ q∣b := fun h => (largest q (Nat.mem_primeFactors.mpr ⟨hq,h,bp⟩)).false
    dsimp only [n]
    rw [Nat.factorization_mul bp hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no,hq.factorization]
    simp
  have qmem : (q,n.factorization q)∈xs := by
    have h : (q,n.factorization q)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega),np.ne'⟩,rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h|h
    · have := congrArg Prod.fst h; change q=3 at this; omega
    · exact h
  have xmax : ∀ x∈xs,x.1≤q := by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h|h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime,h,bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have single := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1,primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 4≤xs.length := by
    have h := primeCoordinates_length n
    rw [coords,List.length_cons] at h
    omega
  have aeq : n.factorization 3 = 5 := by
    dsimp [n]
    rw [Nat.factorization_mul bp hq.ne_zero,hq.factorization]
    simpa [q3.ne,q3.ne'] using exp3
  obtain _|⟨⟨p,i⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨v,l⟩,xs⟩ := xs
  · simp at len
  obtain _|⟨⟨t,e⟩,ys⟩ := xs
  · simp at len
  have hp_eq : p = 5 := by
    have h5n : 5 ∣ n := dvd_mul_of_dvd_left h5b _
    have h5mem : (5, n.factorization 5) ∈ (p, i) :: (v, l) :: (t, e) :: ys := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h5n, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; change 5 = 3 at this; omega
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hp5 : 5 ≤ p := tail.1
      have hlt : p < 5 := (List.pairwise_cons.mp sorted).1 _ h
      omega
  have hvpr : v.Prime := tail.2.2.2.2.2.2.2.1
  have hvp_lt : p < v := by have := tail.2.2.2.2.2.1; omega
  have hvt_lt : v < t := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 (t, e) List.mem_cons_self
  have htq : t ≤ q := xmax (t, e) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hvb : v ∣ b := by
    have hvmem : (v, l) ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hvn : v ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hvmem).1
    rcases hvpr.dvd_mul.mp hvn with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq hvpr hq).mp h; omega
  have hv_ne7 : v ≠ 7 := fun h => hn7b (h ▸ hvb)
  have hv_ne11 : v ≠ 11 := fun h => hn11b (h ▸ hvb)
  have hv_ne13 : v ≠ 13 := fun h => hn13b (h ▸ hvb)
  have hv_ne17 : v ≠ 17 := fun h => hn17b (h ▸ hvb)
  have hv_ne19 : v ≠ 19 := fun h => hn19b (h ▸ hvb)
  have hv_ne23 : v ≠ 23 := fun h => hn23b (h ▸ hvb)
  have : v ≠ 6 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 8 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 9 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 10 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 12 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 14 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 15 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 16 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 18 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 20 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 21 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 22 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 24 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 25 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 26 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 27 := fun h => by subst h; exact absurd hvpr (by decide)
  have : v ≠ 28 := fun h => by subst h; exact absurd hvpr (by decide)
  have hv_ge : 29 ≤ v := by omega
  exact select_case certificate aeq bound odd abundant primitive coords tail hp_eq hv_ge
    single (by simp only [List.length_cons] at len;omega)

set_option maxHeartbeats 40000000 in
private def seed5_29_pl : PLift (Seeded case5_29) := ⟨
  start (g:=67) (k:=234) (n:=8809) (last:=87)
    (L:=[1, 3, 5, 9, 15, 27, 29, 45, 81, 87]) (D:=[135, 145, 243, 261, 405, 435, 783, 1215, 1305, 2349, 3915]) (by decide +kernel)⟩
theorem seed5_29 : Seeded case5_29 := seed5_29_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_29_1_pl : PLift (scanBoot1 case5_29 = true) := ⟨by decide +kernel⟩
theorem boot5_29_1 : scanBoot1 case5_29 = true := boot5_29_1_pl.down

private def boot5_29_p2_q1_fn : ℕ → Bool := fun t => !(rough t) || powers t 220000000000 176175 338520 (bootstrap 13365 48 7 (t+2))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_29_p2_q1_c0_pl : PLift (testOdd boot5_29_p2_q1_fn 8 31 = true) := ⟨by decide +kernel⟩
theorem boot5_29_p2_q1_c0 : testOdd boot5_29_p2_q1_fn 8 31 = true := boot5_29_p2_q1_c0_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_29_p2_q1_c1_pl : PLift (testOdd boot5_29_p2_q1_fn 28 47 = true) := ⟨by decide +kernel⟩
theorem boot5_29_p2_q1_c1 : testOdd boot5_29_p2_q1_fn 28 47 = true := boot5_29_p2_q1_c1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_29_p2_q1_c2_pl : PLift (testOdd boot5_29_p2_q1_fn 40 103 = true) := ⟨by decide +kernel⟩
theorem boot5_29_p2_q1_c2 : testOdd boot5_29_p2_q1_fn 40 103 = true := boot5_29_p2_q1_c2_pl.down

theorem boot5_29_p2_q1_m1 : testOdd boot5_29_p2_q1_fn 68 47 = true := by
  have h := testOdd_split (a:=28) (b:=40) boot5_29_p2_q1_c1 (by simpa only [show 47 + 2 * 28 = 103 by decide] using boot5_29_p2_q1_c2)
  simpa only [show 28 + 40 = 68 by decide] using h

theorem boot5_29_p2_q1_m0 : testOdd boot5_29_p2_q1_fn 76 31 = true := by
  have h := testOdd_split (a:=8) (b:=68) boot5_29_p2_q1_c0 (by simpa only [show 31 + 2 * 8 = 47 by decide] using boot5_29_p2_q1_m1)
  simpa only [show 8 + 68 = 76 by decide] using h

theorem boot5_29_p2_q1 : bootstrap (caseMinM case5_29) (caseMult case5_29) 8 (case5_29.q+2) 176175 338520 = true := by
  refine bootstrap_unfold (by decide +kernel) ?_
  have hcnt : (min (220000000000 / 176175 + 1) (ceiling 176175 (338520 / (2 * 176175 - 338520) + 1 + 1) 12) - 31 + 1) / 2 = 76 := by decide +kernel
  have hlo : (if Nat.beq ((case5_29.q + 2) % 2) 1 then case5_29.q + 2 else case5_29.q + 2 + 1) = 31 := by decide +kernel
  have hmin : caseMinM case5_29 = 13365 := by decide +kernel
  have hmult : caseMult case5_29 = 48 := by decide +kernel
  unfold testRange
  dsimp only
  rw [hlo, hcnt, hmin, hmult]
  exact boot5_29_p2_q1_m0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_29_p2_q2_pl : PLift (powLoop case5_29.q 1189060642092746731 (fun m s => bootstrap (caseMinM case5_29) (caseMult case5_29) 8 (case5_29.q+2) m s) 29 176175 338520 11284 = true) := ⟨by decide +kernel⟩
theorem boot5_29_p2_q2 : powLoop case5_29.q 1189060642092746731 (fun m s => bootstrap (caseMinM case5_29) (caseMult case5_29) 8 (case5_29.q+2) m s) 29 176175 338520 11284 = true := boot5_29_p2_q2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_29_p3_pl : PLift (powLoop case5_29.p 1189060642092746731 (fun m s => powers case5_29.q 1189060642092746731 m s fun m s => bootstrap (caseMinM case5_29) (caseMult case5_29) 8 (case5_29.q+2) m s) 28 6075 11284 364 = true) := ⟨by decide +kernel⟩
theorem boot5_29_p3 : powLoop case5_29.p 1189060642092746731 (fun m s => powers case5_29.q 1189060642092746731 m s fun m s => bootstrap (caseMinM case5_29) (caseMult case5_29) 8 (case5_29.q+2) m s) 28 6075 11284 364 = true := boot5_29_p3_pl.down

theorem boot5_29_2 : scanBoot2 case5_29 = true := by
  unfold scanBoot2
  dsimp only
  have hp2 : powers case5_29.q 1189060642092746731 6075 11284 (fun m s => bootstrap (caseMinM case5_29) (caseMult case5_29) 8 (case5_29.q+2) m s) = true :=
    powers_split
      (by rw [show 6075 * case5_29.q = 176175 by decide, show 11284 * case5_29.q + 11284 = 338520 by decide]; simp only [boot5_29_p2_q1, Bool.or_true])
      (by rw [show 6075 * case5_29.q = 176175 by decide, show 11284 * case5_29.q + 11284 = 338520 by decide]; exact boot5_29_p2_q2)
  rw [show (10 ^ 21 - 1) / case5_29.q ^ 2 + 1 = 1189060642092746731 by decide,
      show 3 ^ 5 * case5_29.p = 1215 by decide,
      show powerSum 3 5 * case5_29.p + powerSum 3 5 = 2184 by decide,
      show powerSum 3 5 = 364 by decide]
  exact powLoop_split
    (by rw [show 1215 * case5_29.p = 6075 by decide, show 2184 * case5_29.p + 364 = 11284 by decide, hp2]; simp only [Bool.or_true])
    (by rw [show 1215 * case5_29.p = 6075 by decide, show 2184 * case5_29.p + 364 = 11284 by decide]; exact boot5_29_p3)

theorem boot5_29 : scanBoot case5_29 = true := powers_split boot5_29_1 boot5_29_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_2_1_pl : PLift (scanGap1 case5_29 2 = true) := ⟨by decide +kernel⟩
theorem gap5_29_2_1 : scanGap1 case5_29 2 = true := gap5_29_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_2_2_pl : PLift (scanGap2 case5_29 2 = true) := ⟨by decide +kernel⟩
theorem gap5_29_2_2 : scanGap2 case5_29 2 = true := gap5_29_2_2_pl.down

theorem gap5_29_2 : scanGap case5_29 2 = true := powers_split gap5_29_2_1 gap5_29_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_7_1_pl : PLift (scanGap1 case5_29 7 = true) := ⟨by decide +kernel⟩
theorem gap5_29_7_1 : scanGap1 case5_29 7 = true := gap5_29_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_7_2_pl : PLift (scanGap2 case5_29 7 = true) := ⟨by decide +kernel⟩
theorem gap5_29_7_2 : scanGap2 case5_29 7 = true := gap5_29_7_2_pl.down

theorem gap5_29_7 : scanGap case5_29 7 = true := powers_split gap5_29_7_1 gap5_29_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_11_1_pl : PLift (scanGap1 case5_29 11 = true) := ⟨by decide +kernel⟩
theorem gap5_29_11_1 : scanGap1 case5_29 11 = true := gap5_29_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_11_2_pl : PLift (scanGap2 case5_29 11 = true) := ⟨by decide +kernel⟩
theorem gap5_29_11_2 : scanGap2 case5_29 11 = true := gap5_29_11_2_pl.down

theorem gap5_29_11 : scanGap case5_29 11 = true := powers_split gap5_29_11_1 gap5_29_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_22_1_pl : PLift (scanGap1 case5_29 22 = true) := ⟨by decide +kernel⟩
theorem gap5_29_22_1 : scanGap1 case5_29 22 = true := gap5_29_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_22_2_pl : PLift (scanGap2 case5_29 22 = true) := ⟨by decide +kernel⟩
theorem gap5_29_22_2 : scanGap2 case5_29 22 = true := gap5_29_22_2_pl.down

theorem gap5_29_22 : scanGap case5_29 22 = true := powers_split gap5_29_22_1 gap5_29_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_26_1_pl : PLift (scanGap1 case5_29 26 = true) := ⟨by decide +kernel⟩
theorem gap5_29_26_1 : scanGap1 case5_29 26 = true := gap5_29_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_26_2_pl : PLift (scanGap2 case5_29 26 = true) := ⟨by decide +kernel⟩
theorem gap5_29_26_2 : scanGap2 case5_29 26 = true := gap5_29_26_2_pl.down

theorem gap5_29_26 : scanGap case5_29 26 = true := powers_split gap5_29_26_1 gap5_29_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_67_1_pl : PLift (scanGap1 case5_29 67 = true) := ⟨by decide +kernel⟩
theorem gap5_29_67_1 : scanGap1 case5_29 67 = true := gap5_29_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_29_67_2_pl : PLift (scanGap2 case5_29 67 = true) := ⟨by decide +kernel⟩
theorem gap5_29_67_2 : scanGap2 case5_29 67 = true := gap5_29_67_2_pl.down

theorem gap5_29_67 : scanGap case5_29 67 = true := powers_split gap5_29_67_1 gap5_29_67_2

theorem scan5_29 : ScanOK case5_29 := ⟨boot5_29, fun z hz => by
  simp only [case5_29, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_29_2
  · exact gap5_29_7
  · exact gap5_29_11
  · exact gap5_29_22
  · exact gap5_29_26
  · exact gap5_29_67
⟩

set_option maxHeartbeats 40000000 in
private def seed5_31_pl : PLift (Seeded case5_31) := ⟨
  start (g:=38) (k:=178) (n:=9417) (last:=81)
    (L:=[1, 3, 5, 9, 15, 27, 31, 45, 81]) (D:=[93, 135, 155, 243, 279, 405, 465, 837, 1215, 1395, 2511, 4185]) (by decide +kernel)⟩
theorem seed5_31 : Seeded case5_31 := seed5_31_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_31_1_pl : PLift (scanBoot1 case5_31 = true) := ⟨by decide +kernel⟩
theorem boot5_31_1 : scanBoot1 case5_31 = true := boot5_31_1_pl.down

private def boot5_31_p2_q1_fn : ℕ → Bool := fun t => !(rough t) || powers t 220000000000 188325 361088 (bootstrap 8505 16 7 (t+2))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_31_p2_q1_c0_pl : PLift (testOdd boot5_31_p2_q1_fn 10 33 = true) := ⟨by decide +kernel⟩
theorem boot5_31_p2_q1_c0 : testOdd boot5_31_p2_q1_fn 10 33 = true := boot5_31_p2_q1_c0_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_31_p2_q1_c1_pl : PLift (testOdd boot5_31_p2_q1_fn 61 53 = true) := ⟨by decide +kernel⟩
theorem boot5_31_p2_q1_c1 : testOdd boot5_31_p2_q1_fn 61 53 = true := boot5_31_p2_q1_c1_pl.down

theorem boot5_31_p2_q1_m0 : testOdd boot5_31_p2_q1_fn 71 33 = true := by
  have h := testOdd_split (a:=10) (b:=61) boot5_31_p2_q1_c0 (by simpa only [show 33 + 2 * 10 = 53 by decide] using boot5_31_p2_q1_c1)
  simpa only [show 10 + 61 = 71 by decide] using h

theorem boot5_31_p2_q1 : bootstrap (caseMinM case5_31) (caseMult case5_31) 8 (case5_31.q+2) 188325 361088 = true := by
  refine bootstrap_unfold (by decide +kernel) ?_
  have hcnt : (min (220000000000 / 188325 + 1) (ceiling 188325 (361088 / (2 * 188325 - 361088) + 1 + 1) 12) - 33 + 1) / 2 = 71 := by decide +kernel
  have hlo : (if Nat.beq ((case5_31.q + 2) % 2) 1 then case5_31.q + 2 else case5_31.q + 2 + 1) = 33 := by decide +kernel
  have hmin : caseMinM case5_31 = 8505 := by decide +kernel
  have hmult : caseMult case5_31 = 16 := by decide +kernel
  unfold testRange
  dsimp only
  rw [hlo, hcnt, hmin, hmult]
  exact boot5_31_p2_q1_m0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_31_p2_q2_pl : PLift (powLoop case5_31.q 1040582726326742977 (fun m s => bootstrap (caseMinM case5_31) (caseMult case5_31) 8 (case5_31.q+2) m s) 29 188325 361088 11284 = true) := ⟨by decide +kernel⟩
theorem boot5_31_p2_q2 : powLoop case5_31.q 1040582726326742977 (fun m s => bootstrap (caseMinM case5_31) (caseMult case5_31) 8 (case5_31.q+2) m s) 29 188325 361088 11284 = true := boot5_31_p2_q2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_31_p3_pl : PLift (powLoop case5_31.p 1040582726326742977 (fun m s => powers case5_31.q 1040582726326742977 m s fun m s => bootstrap (caseMinM case5_31) (caseMult case5_31) 8 (case5_31.q+2) m s) 28 6075 11284 364 = true) := ⟨by decide +kernel⟩
theorem boot5_31_p3 : powLoop case5_31.p 1040582726326742977 (fun m s => powers case5_31.q 1040582726326742977 m s fun m s => bootstrap (caseMinM case5_31) (caseMult case5_31) 8 (case5_31.q+2) m s) 28 6075 11284 364 = true := boot5_31_p3_pl.down

theorem boot5_31_2 : scanBoot2 case5_31 = true := by
  unfold scanBoot2
  dsimp only
  have hp2 : powers case5_31.q 1040582726326742977 6075 11284 (fun m s => bootstrap (caseMinM case5_31) (caseMult case5_31) 8 (case5_31.q+2) m s) = true :=
    powers_split
      (by rw [show 6075 * case5_31.q = 188325 by decide, show 11284 * case5_31.q + 11284 = 361088 by decide]; simp only [boot5_31_p2_q1, Bool.or_true])
      (by rw [show 6075 * case5_31.q = 188325 by decide, show 11284 * case5_31.q + 11284 = 361088 by decide]; exact boot5_31_p2_q2)
  rw [show (10 ^ 21 - 1) / case5_31.q ^ 2 + 1 = 1040582726326742977 by decide,
      show 3 ^ 5 * case5_31.p = 1215 by decide,
      show powerSum 3 5 * case5_31.p + powerSum 3 5 = 2184 by decide,
      show powerSum 3 5 = 364 by decide]
  exact powLoop_split
    (by rw [show 1215 * case5_31.p = 6075 by decide, show 2184 * case5_31.p + 364 = 11284 by decide, hp2]; simp only [Bool.or_true])
    (by rw [show 1215 * case5_31.p = 6075 by decide, show 2184 * case5_31.p + 364 = 11284 by decide]; exact boot5_31_p3)

theorem boot5_31 : scanBoot case5_31 = true := powers_split boot5_31_1 boot5_31_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_2_1_pl : PLift (scanGap1 case5_31 2 = true) := ⟨by decide +kernel⟩
theorem gap5_31_2_1 : scanGap1 case5_31 2 = true := gap5_31_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_2_2_pl : PLift (scanGap2 case5_31 2 = true) := ⟨by decide +kernel⟩
theorem gap5_31_2_2 : scanGap2 case5_31 2 = true := gap5_31_2_2_pl.down

theorem gap5_31_2 : scanGap case5_31 2 = true := powers_split gap5_31_2_1 gap5_31_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_7_1_pl : PLift (scanGap1 case5_31 7 = true) := ⟨by decide +kernel⟩
theorem gap5_31_7_1 : scanGap1 case5_31 7 = true := gap5_31_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_7_2_pl : PLift (scanGap2 case5_31 7 = true) := ⟨by decide +kernel⟩
theorem gap5_31_7_2 : scanGap2 case5_31 7 = true := gap5_31_7_2_pl.down

theorem gap5_31_7 : scanGap case5_31 7 = true := powers_split gap5_31_7_1 gap5_31_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_11_1_pl : PLift (scanGap1 case5_31 11 = true) := ⟨by decide +kernel⟩
theorem gap5_31_11_1 : scanGap1 case5_31 11 = true := gap5_31_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_11_2_pl : PLift (scanGap2 case5_31 11 = true) := ⟨by decide +kernel⟩
theorem gap5_31_11_2 : scanGap2 case5_31 11 = true := gap5_31_11_2_pl.down

theorem gap5_31_11 : scanGap case5_31 11 = true := powers_split gap5_31_11_1 gap5_31_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_22_1_pl : PLift (scanGap1 case5_31 22 = true) := ⟨by decide +kernel⟩
theorem gap5_31_22_1 : scanGap1 case5_31 22 = true := gap5_31_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_22_2_pl : PLift (scanGap2 case5_31 22 = true) := ⟨by decide +kernel⟩
theorem gap5_31_22_2 : scanGap2 case5_31 22 = true := gap5_31_22_2_pl.down

theorem gap5_31_22 : scanGap case5_31 22 = true := powers_split gap5_31_22_1 gap5_31_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_26_1_pl : PLift (scanGap1 case5_31 26 = true) := ⟨by decide +kernel⟩
theorem gap5_31_26_1 : scanGap1 case5_31 26 = true := gap5_31_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_26_2_pl : PLift (scanGap2 case5_31 26 = true) := ⟨by decide +kernel⟩
theorem gap5_31_26_2 : scanGap2 case5_31 26 = true := gap5_31_26_2_pl.down

theorem gap5_31_26 : scanGap case5_31 26 = true := powers_split gap5_31_26_1 gap5_31_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_38_1_pl : PLift (scanGap1 case5_31 38 = true) := ⟨by decide +kernel⟩
theorem gap5_31_38_1 : scanGap1 case5_31 38 = true := gap5_31_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_31_38_2_pl : PLift (scanGap2 case5_31 38 = true) := ⟨by decide +kernel⟩
theorem gap5_31_38_2 : scanGap2 case5_31 38 = true := gap5_31_38_2_pl.down

theorem gap5_31_38 : scanGap case5_31 38 = true := powers_split gap5_31_38_1 gap5_31_38_2

theorem scan5_31 : ScanOK case5_31 := ⟨boot5_31, fun z hz => by
  simp only [case5_31, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_31_2
  · exact gap5_31_7
  · exact gap5_31_11
  · exact gap5_31_22
  · exact gap5_31_26
  · exact gap5_31_38
⟩

set_option maxHeartbeats 40000000 in
private def seed5_37_pl : PLift (Seeded case5_37) := ⟨
  start (g:=71) (k:=262) (n:=11239) (last:=111)
    (L:=[1, 3, 5, 9, 15, 27, 37, 45, 81, 111]) (D:=[135, 185, 243, 333, 405, 555, 999, 1215, 1665, 2997, 4995]) (by decide +kernel)⟩
theorem seed5_37 : Seeded case5_37 := seed5_37_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_37_1_pl : PLift (scanBoot1 case5_37 = true) := ⟨by decide +kernel⟩
theorem boot5_37_1 : scanBoot1 case5_37 = true := boot5_37_1_pl.down

private def boot5_37_p2_q1_fn : ℕ → Bool := fun t => !(rough t) || powers t 220000000000 224775 428792 (bootstrap 8505 16 7 (t+2))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_37_p2_q1_c0_pl : PLift (testOdd boot5_37_p2_q1_fn 16 39 = true) := ⟨by decide +kernel⟩
theorem boot5_37_p2_q1_c0 : testOdd boot5_37_p2_q1_fn 16 39 = true := boot5_37_p2_q1_c0_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_37_p2_q1_c1_pl : PLift (testOdd boot5_37_p2_q1_fn 42 71 = true) := ⟨by decide +kernel⟩
theorem boot5_37_p2_q1_c1 : testOdd boot5_37_p2_q1_fn 42 71 = true := boot5_37_p2_q1_c1_pl.down

theorem boot5_37_p2_q1_m0 : testOdd boot5_37_p2_q1_fn 58 39 = true := by
  have h := testOdd_split (a:=16) (b:=42) boot5_37_p2_q1_c0 (by simpa only [show 39 + 2 * 16 = 71 by decide] using boot5_37_p2_q1_c1)
  simpa only [show 16 + 42 = 58 by decide] using h

theorem boot5_37_p2_q1 : bootstrap (caseMinM case5_37) (caseMult case5_37) 8 (case5_37.q+2) 224775 428792 = true := by
  refine bootstrap_unfold (by decide +kernel) ?_
  have hcnt : (min (220000000000 / 224775 + 1) (ceiling 224775 (428792 / (2 * 224775 - 428792) + 1 + 1) 12) - 39 + 1) / 2 = 58 := by decide +kernel
  have hlo : (if Nat.beq ((case5_37.q + 2) % 2) 1 then case5_37.q + 2 else case5_37.q + 2 + 1) = 39 := by decide +kernel
  have hmin : caseMinM case5_37 = 8505 := by decide +kernel
  have hmult : caseMult case5_37 = 16 := by decide +kernel
  unfold testRange
  dsimp only
  rw [hlo, hcnt, hmin, hmult]
  exact boot5_37_p2_q1_m0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_37_p2_q2_pl : PLift (powLoop case5_37.q 730460189919649380 (fun m s => bootstrap (caseMinM case5_37) (caseMult case5_37) 8 (case5_37.q+2) m s) 29 224775 428792 11284 = true) := ⟨by decide +kernel⟩
theorem boot5_37_p2_q2 : powLoop case5_37.q 730460189919649380 (fun m s => bootstrap (caseMinM case5_37) (caseMult case5_37) 8 (case5_37.q+2) m s) 29 224775 428792 11284 = true := boot5_37_p2_q2_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_37_p3_pl : PLift (powLoop case5_37.p 730460189919649380 (fun m s => powers case5_37.q 730460189919649380 m s fun m s => bootstrap (caseMinM case5_37) (caseMult case5_37) 8 (case5_37.q+2) m s) 28 6075 11284 364 = true) := ⟨by decide +kernel⟩
theorem boot5_37_p3 : powLoop case5_37.p 730460189919649380 (fun m s => powers case5_37.q 730460189919649380 m s fun m s => bootstrap (caseMinM case5_37) (caseMult case5_37) 8 (case5_37.q+2) m s) 28 6075 11284 364 = true := boot5_37_p3_pl.down

theorem boot5_37_2 : scanBoot2 case5_37 = true := by
  unfold scanBoot2
  dsimp only
  have hp2 : powers case5_37.q 730460189919649380 6075 11284 (fun m s => bootstrap (caseMinM case5_37) (caseMult case5_37) 8 (case5_37.q+2) m s) = true :=
    powers_split
      (by rw [show 6075 * case5_37.q = 224775 by decide, show 11284 * case5_37.q + 11284 = 428792 by decide]; simp only [boot5_37_p2_q1, Bool.or_true])
      (by rw [show 6075 * case5_37.q = 224775 by decide, show 11284 * case5_37.q + 11284 = 428792 by decide]; exact boot5_37_p2_q2)
  rw [show (10 ^ 21 - 1) / case5_37.q ^ 2 + 1 = 730460189919649380 by decide,
      show 3 ^ 5 * case5_37.p = 1215 by decide,
      show powerSum 3 5 * case5_37.p + powerSum 3 5 = 2184 by decide,
      show powerSum 3 5 = 364 by decide]
  exact powLoop_split
    (by rw [show 1215 * case5_37.p = 6075 by decide, show 2184 * case5_37.p + 364 = 11284 by decide, hp2]; simp only [Bool.or_true])
    (by rw [show 1215 * case5_37.p = 6075 by decide, show 2184 * case5_37.p + 364 = 11284 by decide]; exact boot5_37_p3)

theorem boot5_37 : scanBoot case5_37 = true := powers_split boot5_37_1 boot5_37_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_2_1_pl : PLift (scanGap1 case5_37 2 = true) := ⟨by decide +kernel⟩
theorem gap5_37_2_1 : scanGap1 case5_37 2 = true := gap5_37_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_2_2_pl : PLift (scanGap2 case5_37 2 = true) := ⟨by decide +kernel⟩
theorem gap5_37_2_2 : scanGap2 case5_37 2 = true := gap5_37_2_2_pl.down

theorem gap5_37_2 : scanGap case5_37 2 = true := powers_split gap5_37_2_1 gap5_37_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_7_1_pl : PLift (scanGap1 case5_37 7 = true) := ⟨by decide +kernel⟩
theorem gap5_37_7_1 : scanGap1 case5_37 7 = true := gap5_37_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_7_2_pl : PLift (scanGap2 case5_37 7 = true) := ⟨by decide +kernel⟩
theorem gap5_37_7_2 : scanGap2 case5_37 7 = true := gap5_37_7_2_pl.down

theorem gap5_37_7 : scanGap case5_37 7 = true := powers_split gap5_37_7_1 gap5_37_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_11_1_pl : PLift (scanGap1 case5_37 11 = true) := ⟨by decide +kernel⟩
theorem gap5_37_11_1 : scanGap1 case5_37 11 = true := gap5_37_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_11_2_pl : PLift (scanGap2 case5_37 11 = true) := ⟨by decide +kernel⟩
theorem gap5_37_11_2 : scanGap2 case5_37 11 = true := gap5_37_11_2_pl.down

theorem gap5_37_11 : scanGap case5_37 11 = true := powers_split gap5_37_11_1 gap5_37_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_22_1_pl : PLift (scanGap1 case5_37 22 = true) := ⟨by decide +kernel⟩
theorem gap5_37_22_1 : scanGap1 case5_37 22 = true := gap5_37_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_22_2_pl : PLift (scanGap2 case5_37 22 = true) := ⟨by decide +kernel⟩
theorem gap5_37_22_2 : scanGap2 case5_37 22 = true := gap5_37_22_2_pl.down

theorem gap5_37_22 : scanGap case5_37 22 = true := powers_split gap5_37_22_1 gap5_37_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_26_1_pl : PLift (scanGap1 case5_37 26 = true) := ⟨by decide +kernel⟩
theorem gap5_37_26_1 : scanGap1 case5_37 26 = true := gap5_37_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_26_2_pl : PLift (scanGap2 case5_37 26 = true) := ⟨by decide +kernel⟩
theorem gap5_37_26_2 : scanGap2 case5_37 26 = true := gap5_37_26_2_pl.down

theorem gap5_37_26 : scanGap case5_37 26 = true := powers_split gap5_37_26_1 gap5_37_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_34_1_pl : PLift (scanGap1 case5_37 34 = true) := ⟨by decide +kernel⟩
theorem gap5_37_34_1 : scanGap1 case5_37 34 = true := gap5_37_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_34_2_pl : PLift (scanGap2 case5_37 34 = true) := ⟨by decide +kernel⟩
theorem gap5_37_34_2 : scanGap2 case5_37 34 = true := gap5_37_34_2_pl.down

theorem gap5_37_34 : scanGap case5_37 34 = true := powers_split gap5_37_34_1 gap5_37_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_71_1_pl : PLift (scanGap1 case5_37 71 = true) := ⟨by decide +kernel⟩
theorem gap5_37_71_1 : scanGap1 case5_37 71 = true := gap5_37_71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_37_71_2_pl : PLift (scanGap2 case5_37 71 = true) := ⟨by decide +kernel⟩
theorem gap5_37_71_2 : scanGap2 case5_37 71 = true := gap5_37_71_2_pl.down

theorem gap5_37_71 : scanGap case5_37 71 = true := powers_split gap5_37_71_1 gap5_37_71_2

theorem scan5_37 : ScanOK case5_37 := ⟨boot5_37, fun z hz => by
  simp only [case5_37, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_37_2
  · exact gap5_37_7
  · exact gap5_37_11
  · exact gap5_37_22
  · exact gap5_37_26
  · exact gap5_37_34
  · exact gap5_37_71
⟩

set_option maxHeartbeats 40000000 in
private def seed5_41_pl : PLift (Seeded case5_41) := ⟨
  start (g:=79) (k:=270) (n:=12454) (last:=123)
    (L:=[1, 3, 5, 9, 15, 27, 41, 45, 81, 123]) (D:=[135, 205, 243, 369, 405, 615, 1107, 1215, 1845, 3321, 5535]) (by decide +kernel)⟩
theorem seed5_41 : Seeded case5_41 := seed5_41_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_41_1_pl : PLift (scanBoot1 case5_41 = true) := ⟨by decide +kernel⟩
theorem boot5_41_1 : scanBoot1 case5_41 = true := boot5_41_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_41_2_pl : PLift (scanBoot2 case5_41 = true) := ⟨by decide +kernel⟩
theorem boot5_41_2 : scanBoot2 case5_41 = true := boot5_41_2_pl.down

theorem boot5_41 : scanBoot case5_41 = true := powers_split boot5_41_1 boot5_41_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_2_1_pl : PLift (scanGap1 case5_41 2 = true) := ⟨by decide +kernel⟩
theorem gap5_41_2_1 : scanGap1 case5_41 2 = true := gap5_41_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_2_2_pl : PLift (scanGap2 case5_41 2 = true) := ⟨by decide +kernel⟩
theorem gap5_41_2_2 : scanGap2 case5_41 2 = true := gap5_41_2_2_pl.down

theorem gap5_41_2 : scanGap case5_41 2 = true := powers_split gap5_41_2_1 gap5_41_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_7_1_pl : PLift (scanGap1 case5_41 7 = true) := ⟨by decide +kernel⟩
theorem gap5_41_7_1 : scanGap1 case5_41 7 = true := gap5_41_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_7_2_pl : PLift (scanGap2 case5_41 7 = true) := ⟨by decide +kernel⟩
theorem gap5_41_7_2 : scanGap2 case5_41 7 = true := gap5_41_7_2_pl.down

theorem gap5_41_7 : scanGap case5_41 7 = true := powers_split gap5_41_7_1 gap5_41_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_11_1_pl : PLift (scanGap1 case5_41 11 = true) := ⟨by decide +kernel⟩
theorem gap5_41_11_1 : scanGap1 case5_41 11 = true := gap5_41_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_11_2_pl : PLift (scanGap2 case5_41 11 = true) := ⟨by decide +kernel⟩
theorem gap5_41_11_2 : scanGap2 case5_41 11 = true := gap5_41_11_2_pl.down

theorem gap5_41_11 : scanGap case5_41 11 = true := powers_split gap5_41_11_1 gap5_41_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_22_1_pl : PLift (scanGap1 case5_41 22 = true) := ⟨by decide +kernel⟩
theorem gap5_41_22_1 : scanGap1 case5_41 22 = true := gap5_41_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_22_2_pl : PLift (scanGap2 case5_41 22 = true) := ⟨by decide +kernel⟩
theorem gap5_41_22_2 : scanGap2 case5_41 22 = true := gap5_41_22_2_pl.down

theorem gap5_41_22 : scanGap case5_41 22 = true := powers_split gap5_41_22_1 gap5_41_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_26_1_pl : PLift (scanGap1 case5_41 26 = true) := ⟨by decide +kernel⟩
theorem gap5_41_26_1 : scanGap1 case5_41 26 = true := gap5_41_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_26_2_pl : PLift (scanGap2 case5_41 26 = true) := ⟨by decide +kernel⟩
theorem gap5_41_26_2 : scanGap2 case5_41 26 = true := gap5_41_26_2_pl.down

theorem gap5_41_26 : scanGap case5_41 26 = true := powers_split gap5_41_26_1 gap5_41_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_34_1_pl : PLift (scanGap1 case5_41 34 = true) := ⟨by decide +kernel⟩
theorem gap5_41_34_1 : scanGap1 case5_41 34 = true := gap5_41_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_34_2_pl : PLift (scanGap2 case5_41 34 = true) := ⟨by decide +kernel⟩
theorem gap5_41_34_2 : scanGap2 case5_41 34 = true := gap5_41_34_2_pl.down

theorem gap5_41_34 : scanGap case5_41 34 = true := powers_split gap5_41_34_1 gap5_41_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_38_1_pl : PLift (scanGap1 case5_41 38 = true) := ⟨by decide +kernel⟩
theorem gap5_41_38_1 : scanGap1 case5_41 38 = true := gap5_41_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_38_2_pl : PLift (scanGap2 case5_41 38 = true) := ⟨by decide +kernel⟩
theorem gap5_41_38_2 : scanGap2 case5_41 38 = true := gap5_41_38_2_pl.down

theorem gap5_41_38 : scanGap case5_41 38 = true := powers_split gap5_41_38_1 gap5_41_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_67_1_pl : PLift (scanGap1 case5_41 67 = true) := ⟨by decide +kernel⟩
theorem gap5_41_67_1 : scanGap1 case5_41 67 = true := gap5_41_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_67_2_pl : PLift (scanGap2 case5_41 67 = true) := ⟨by decide +kernel⟩
theorem gap5_41_67_2 : scanGap2 case5_41 67 = true := gap5_41_67_2_pl.down

theorem gap5_41_67 : scanGap case5_41 67 = true := powers_split gap5_41_67_1 gap5_41_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_79_1_pl : PLift (scanGap1 case5_41 79 = true) := ⟨by decide +kernel⟩
theorem gap5_41_79_1 : scanGap1 case5_41 79 = true := gap5_41_79_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_41_79_2_pl : PLift (scanGap2 case5_41 79 = true) := ⟨by decide +kernel⟩
theorem gap5_41_79_2 : scanGap2 case5_41 79 = true := gap5_41_79_2_pl.down

theorem gap5_41_79 : scanGap case5_41 79 = true := powers_split gap5_41_79_1 gap5_41_79_2

theorem scan5_41 : ScanOK case5_41 := ⟨boot5_41, fun z hz => by
  simp only [case5_41, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_41_2
  · exact gap5_41_7
  · exact gap5_41_11
  · exact gap5_41_22
  · exact gap5_41_26
  · exact gap5_41_34
  · exact gap5_41_38
  · exact gap5_41_67
  · exact gap5_41_79
⟩

set_option maxHeartbeats 40000000 in
private def seed5_43_pl : PLift (Seeded case5_43) := ⟨
  start (g:=38) (k:=190) (n:=13062) (last:=81)
    (L:=[1, 3, 5, 9, 15, 27, 43, 45, 81]) (D:=[129, 135, 215, 243, 387, 405, 645, 1161, 1215, 1935, 3483, 5805]) (by decide +kernel)⟩
theorem seed5_43 : Seeded case5_43 := seed5_43_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_43_1_pl : PLift (scanBoot1 case5_43 = true) := ⟨by decide +kernel⟩
theorem boot5_43_1 : scanBoot1 case5_43 = true := boot5_43_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_43_2_pl : PLift (scanBoot2 case5_43 = true) := ⟨by decide +kernel⟩
theorem boot5_43_2 : scanBoot2 case5_43 = true := boot5_43_2_pl.down

theorem boot5_43 : scanBoot case5_43 = true := powers_split boot5_43_1 boot5_43_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_2_1_pl : PLift (scanGap1 case5_43 2 = true) := ⟨by decide +kernel⟩
theorem gap5_43_2_1 : scanGap1 case5_43 2 = true := gap5_43_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_2_2_pl : PLift (scanGap2 case5_43 2 = true) := ⟨by decide +kernel⟩
theorem gap5_43_2_2 : scanGap2 case5_43 2 = true := gap5_43_2_2_pl.down

theorem gap5_43_2 : scanGap case5_43 2 = true := powers_split gap5_43_2_1 gap5_43_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_7_1_pl : PLift (scanGap1 case5_43 7 = true) := ⟨by decide +kernel⟩
theorem gap5_43_7_1 : scanGap1 case5_43 7 = true := gap5_43_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_7_2_pl : PLift (scanGap2 case5_43 7 = true) := ⟨by decide +kernel⟩
theorem gap5_43_7_2 : scanGap2 case5_43 7 = true := gap5_43_7_2_pl.down

theorem gap5_43_7 : scanGap case5_43 7 = true := powers_split gap5_43_7_1 gap5_43_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_11_1_pl : PLift (scanGap1 case5_43 11 = true) := ⟨by decide +kernel⟩
theorem gap5_43_11_1 : scanGap1 case5_43 11 = true := gap5_43_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_11_2_pl : PLift (scanGap2 case5_43 11 = true) := ⟨by decide +kernel⟩
theorem gap5_43_11_2 : scanGap2 case5_43 11 = true := gap5_43_11_2_pl.down

theorem gap5_43_11 : scanGap case5_43 11 = true := powers_split gap5_43_11_1 gap5_43_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_22_1_pl : PLift (scanGap1 case5_43 22 = true) := ⟨by decide +kernel⟩
theorem gap5_43_22_1 : scanGap1 case5_43 22 = true := gap5_43_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_22_2_pl : PLift (scanGap2 case5_43 22 = true) := ⟨by decide +kernel⟩
theorem gap5_43_22_2 : scanGap2 case5_43 22 = true := gap5_43_22_2_pl.down

theorem gap5_43_22 : scanGap case5_43 22 = true := powers_split gap5_43_22_1 gap5_43_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_26_1_pl : PLift (scanGap1 case5_43 26 = true) := ⟨by decide +kernel⟩
theorem gap5_43_26_1 : scanGap1 case5_43 26 = true := gap5_43_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_26_2_pl : PLift (scanGap2 case5_43 26 = true) := ⟨by decide +kernel⟩
theorem gap5_43_26_2 : scanGap2 case5_43 26 = true := gap5_43_26_2_pl.down

theorem gap5_43_26 : scanGap case5_43 26 = true := powers_split gap5_43_26_1 gap5_43_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_34_1_pl : PLift (scanGap1 case5_43 34 = true) := ⟨by decide +kernel⟩
theorem gap5_43_34_1 : scanGap1 case5_43 34 = true := gap5_43_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_34_2_pl : PLift (scanGap2 case5_43 34 = true) := ⟨by decide +kernel⟩
theorem gap5_43_34_2 : scanGap2 case5_43 34 = true := gap5_43_34_2_pl.down

theorem gap5_43_34 : scanGap case5_43 34 = true := powers_split gap5_43_34_1 gap5_43_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_38_1_pl : PLift (scanGap1 case5_43 38 = true) := ⟨by decide +kernel⟩
theorem gap5_43_38_1 : scanGap1 case5_43 38 = true := gap5_43_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_43_38_2_pl : PLift (scanGap2 case5_43 38 = true) := ⟨by decide +kernel⟩
theorem gap5_43_38_2 : scanGap2 case5_43 38 = true := gap5_43_38_2_pl.down

theorem gap5_43_38 : scanGap case5_43 38 = true := powers_split gap5_43_38_1 gap5_43_38_2

theorem scan5_43 : ScanOK case5_43 := ⟨boot5_43, fun z hz => by
  simp only [case5_43, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_43_2
  · exact gap5_43_7
  · exact gap5_43_11
  · exact gap5_43_22
  · exact gap5_43_26
  · exact gap5_43_34
  · exact gap5_43_38
⟩

set_option maxHeartbeats 40000000 in
private def seed5_47_pl : PLift (Seeded case5_47) := ⟨
  start (g:=38) (k:=194) (n:=14277) (last:=81)
    (L:=[1, 3, 5, 9, 15, 27, 45, 47, 81]) (D:=[135, 141, 235, 243, 405, 423, 705, 1215, 1269, 2115, 3807, 6345]) (by decide +kernel)⟩
theorem seed5_47 : Seeded case5_47 := seed5_47_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_47_1_pl : PLift (scanBoot1 case5_47 = true) := ⟨by decide +kernel⟩
theorem boot5_47_1 : scanBoot1 case5_47 = true := boot5_47_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_47_2_pl : PLift (scanBoot2 case5_47 = true) := ⟨by decide +kernel⟩
theorem boot5_47_2 : scanBoot2 case5_47 = true := boot5_47_2_pl.down

theorem boot5_47 : scanBoot case5_47 = true := powers_split boot5_47_1 boot5_47_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_2_1_pl : PLift (scanGap1 case5_47 2 = true) := ⟨by decide +kernel⟩
theorem gap5_47_2_1 : scanGap1 case5_47 2 = true := gap5_47_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_2_2_pl : PLift (scanGap2 case5_47 2 = true) := ⟨by decide +kernel⟩
theorem gap5_47_2_2 : scanGap2 case5_47 2 = true := gap5_47_2_2_pl.down

theorem gap5_47_2 : scanGap case5_47 2 = true := powers_split gap5_47_2_1 gap5_47_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_7_1_pl : PLift (scanGap1 case5_47 7 = true) := ⟨by decide +kernel⟩
theorem gap5_47_7_1 : scanGap1 case5_47 7 = true := gap5_47_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_7_2_pl : PLift (scanGap2 case5_47 7 = true) := ⟨by decide +kernel⟩
theorem gap5_47_7_2 : scanGap2 case5_47 7 = true := gap5_47_7_2_pl.down

theorem gap5_47_7 : scanGap case5_47 7 = true := powers_split gap5_47_7_1 gap5_47_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_11_1_pl : PLift (scanGap1 case5_47 11 = true) := ⟨by decide +kernel⟩
theorem gap5_47_11_1 : scanGap1 case5_47 11 = true := gap5_47_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_11_2_pl : PLift (scanGap2 case5_47 11 = true) := ⟨by decide +kernel⟩
theorem gap5_47_11_2 : scanGap2 case5_47 11 = true := gap5_47_11_2_pl.down

theorem gap5_47_11 : scanGap case5_47 11 = true := powers_split gap5_47_11_1 gap5_47_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_22_1_pl : PLift (scanGap1 case5_47 22 = true) := ⟨by decide +kernel⟩
theorem gap5_47_22_1 : scanGap1 case5_47 22 = true := gap5_47_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_22_2_pl : PLift (scanGap2 case5_47 22 = true) := ⟨by decide +kernel⟩
theorem gap5_47_22_2 : scanGap2 case5_47 22 = true := gap5_47_22_2_pl.down

theorem gap5_47_22 : scanGap case5_47 22 = true := powers_split gap5_47_22_1 gap5_47_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_26_1_pl : PLift (scanGap1 case5_47 26 = true) := ⟨by decide +kernel⟩
theorem gap5_47_26_1 : scanGap1 case5_47 26 = true := gap5_47_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_26_2_pl : PLift (scanGap2 case5_47 26 = true) := ⟨by decide +kernel⟩
theorem gap5_47_26_2 : scanGap2 case5_47 26 = true := gap5_47_26_2_pl.down

theorem gap5_47_26 : scanGap case5_47 26 = true := powers_split gap5_47_26_1 gap5_47_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_34_1_pl : PLift (scanGap1 case5_47 34 = true) := ⟨by decide +kernel⟩
theorem gap5_47_34_1 : scanGap1 case5_47 34 = true := gap5_47_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_34_2_pl : PLift (scanGap2 case5_47 34 = true) := ⟨by decide +kernel⟩
theorem gap5_47_34_2 : scanGap2 case5_47 34 = true := gap5_47_34_2_pl.down

theorem gap5_47_34 : scanGap case5_47 34 = true := powers_split gap5_47_34_1 gap5_47_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_38_1_pl : PLift (scanGap1 case5_47 38 = true) := ⟨by decide +kernel⟩
theorem gap5_47_38_1 : scanGap1 case5_47 38 = true := gap5_47_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_47_38_2_pl : PLift (scanGap2 case5_47 38 = true) := ⟨by decide +kernel⟩
theorem gap5_47_38_2 : scanGap2 case5_47 38 = true := gap5_47_38_2_pl.down

theorem gap5_47_38 : scanGap case5_47 38 = true := powers_split gap5_47_38_1 gap5_47_38_2

theorem scan5_47 : ScanOK case5_47 := ⟨boot5_47, fun z hz => by
  simp only [case5_47, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_47_2
  · exact gap5_47_7
  · exact gap5_47_11
  · exact gap5_47_22
  · exact gap5_47_26
  · exact gap5_47_34
  · exact gap5_47_38
⟩

set_option maxHeartbeats 40000000 in
private def seed5_53_pl : PLift (Seeded case5_53) := ⟨
  start (g:=79) (k:=294) (n:=16099) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 53, 81, 135]) (D:=[159, 243, 265, 405, 477, 795, 1215, 1431, 2385, 4293, 7155]) (by decide +kernel)⟩
theorem seed5_53 : Seeded case5_53 := seed5_53_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_53_1_pl : PLift (scanBoot1 case5_53 = true) := ⟨by decide +kernel⟩
theorem boot5_53_1 : scanBoot1 case5_53 = true := boot5_53_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_53_2_pl : PLift (scanBoot2 case5_53 = true) := ⟨by decide +kernel⟩
theorem boot5_53_2 : scanBoot2 case5_53 = true := boot5_53_2_pl.down

theorem boot5_53 : scanBoot case5_53 = true := powers_split boot5_53_1 boot5_53_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_2_1_pl : PLift (scanGap1 case5_53 2 = true) := ⟨by decide +kernel⟩
theorem gap5_53_2_1 : scanGap1 case5_53 2 = true := gap5_53_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_2_2_pl : PLift (scanGap2 case5_53 2 = true) := ⟨by decide +kernel⟩
theorem gap5_53_2_2 : scanGap2 case5_53 2 = true := gap5_53_2_2_pl.down

theorem gap5_53_2 : scanGap case5_53 2 = true := powers_split gap5_53_2_1 gap5_53_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_7_1_pl : PLift (scanGap1 case5_53 7 = true) := ⟨by decide +kernel⟩
theorem gap5_53_7_1 : scanGap1 case5_53 7 = true := gap5_53_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_7_2_pl : PLift (scanGap2 case5_53 7 = true) := ⟨by decide +kernel⟩
theorem gap5_53_7_2 : scanGap2 case5_53 7 = true := gap5_53_7_2_pl.down

theorem gap5_53_7 : scanGap case5_53 7 = true := powers_split gap5_53_7_1 gap5_53_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_11_1_pl : PLift (scanGap1 case5_53 11 = true) := ⟨by decide +kernel⟩
theorem gap5_53_11_1 : scanGap1 case5_53 11 = true := gap5_53_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_11_2_pl : PLift (scanGap2 case5_53 11 = true) := ⟨by decide +kernel⟩
theorem gap5_53_11_2 : scanGap2 case5_53 11 = true := gap5_53_11_2_pl.down

theorem gap5_53_11 : scanGap case5_53 11 = true := powers_split gap5_53_11_1 gap5_53_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_22_1_pl : PLift (scanGap1 case5_53 22 = true) := ⟨by decide +kernel⟩
theorem gap5_53_22_1 : scanGap1 case5_53 22 = true := gap5_53_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_22_2_pl : PLift (scanGap2 case5_53 22 = true) := ⟨by decide +kernel⟩
theorem gap5_53_22_2 : scanGap2 case5_53 22 = true := gap5_53_22_2_pl.down

theorem gap5_53_22 : scanGap case5_53 22 = true := powers_split gap5_53_22_1 gap5_53_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_26_1_pl : PLift (scanGap1 case5_53 26 = true) := ⟨by decide +kernel⟩
theorem gap5_53_26_1 : scanGap1 case5_53 26 = true := gap5_53_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_26_2_pl : PLift (scanGap2 case5_53 26 = true) := ⟨by decide +kernel⟩
theorem gap5_53_26_2 : scanGap2 case5_53 26 = true := gap5_53_26_2_pl.down

theorem gap5_53_26 : scanGap case5_53 26 = true := powers_split gap5_53_26_1 gap5_53_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_34_1_pl : PLift (scanGap1 case5_53 34 = true) := ⟨by decide +kernel⟩
theorem gap5_53_34_1 : scanGap1 case5_53 34 = true := gap5_53_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_34_2_pl : PLift (scanGap2 case5_53 34 = true) := ⟨by decide +kernel⟩
theorem gap5_53_34_2 : scanGap2 case5_53 34 = true := gap5_53_34_2_pl.down

theorem gap5_53_34 : scanGap case5_53 34 = true := powers_split gap5_53_34_1 gap5_53_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_38_1_pl : PLift (scanGap1 case5_53 38 = true) := ⟨by decide +kernel⟩
theorem gap5_53_38_1 : scanGap1 case5_53 38 = true := gap5_53_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_38_2_pl : PLift (scanGap2 case5_53 38 = true) := ⟨by decide +kernel⟩
theorem gap5_53_38_2 : scanGap2 case5_53 38 = true := gap5_53_38_2_pl.down

theorem gap5_53_38 : scanGap case5_53 38 = true := powers_split gap5_53_38_1 gap5_53_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_79_1_pl : PLift (scanGap1 case5_53 79 = true) := ⟨by decide +kernel⟩
theorem gap5_53_79_1 : scanGap1 case5_53 79 = true := gap5_53_79_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_53_79_2_pl : PLift (scanGap2 case5_53 79 = true) := ⟨by decide +kernel⟩
theorem gap5_53_79_2 : scanGap2 case5_53 79 = true := gap5_53_79_2_pl.down

theorem gap5_53_79 : scanGap case5_53 79 = true := powers_split gap5_53_79_1 gap5_53_79_2

theorem scan5_53 : ScanOK case5_53 := ⟨boot5_53, fun z hz => by
  simp only [case5_53, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_53_2
  · exact gap5_53_7
  · exact gap5_53_11
  · exact gap5_53_22
  · exact gap5_53_26
  · exact gap5_53_34
  · exact gap5_53_38
  · exact gap5_53_79
⟩

set_option maxHeartbeats 40000000 in
private def seed5_59_pl : PLift (Seeded case5_59) := ⟨
  start (g:=38) (k:=125) (n:=17922) (last:=59)
    (L:=[1, 3, 5, 9, 15, 27, 45, 59]) (D:=[81, 135, 177, 243, 295, 405, 531, 885, 1215, 1593, 2655, 4779, 7965]) (by decide +kernel)⟩
theorem seed5_59 : Seeded case5_59 := seed5_59_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_59_1_pl : PLift (scanBoot1 case5_59 = true) := ⟨by decide +kernel⟩
theorem boot5_59_1 : scanBoot1 case5_59 = true := boot5_59_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_59_2_pl : PLift (scanBoot2 case5_59 = true) := ⟨by decide +kernel⟩
theorem boot5_59_2 : scanBoot2 case5_59 = true := boot5_59_2_pl.down

theorem boot5_59 : scanBoot case5_59 = true := powers_split boot5_59_1 boot5_59_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_2_1_pl : PLift (scanGap1 case5_59 2 = true) := ⟨by decide +kernel⟩
theorem gap5_59_2_1 : scanGap1 case5_59 2 = true := gap5_59_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_2_2_pl : PLift (scanGap2 case5_59 2 = true) := ⟨by decide +kernel⟩
theorem gap5_59_2_2 : scanGap2 case5_59 2 = true := gap5_59_2_2_pl.down

theorem gap5_59_2 : scanGap case5_59 2 = true := powers_split gap5_59_2_1 gap5_59_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_7_1_pl : PLift (scanGap1 case5_59 7 = true) := ⟨by decide +kernel⟩
theorem gap5_59_7_1 : scanGap1 case5_59 7 = true := gap5_59_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_7_2_pl : PLift (scanGap2 case5_59 7 = true) := ⟨by decide +kernel⟩
theorem gap5_59_7_2 : scanGap2 case5_59 7 = true := gap5_59_7_2_pl.down

theorem gap5_59_7 : scanGap case5_59 7 = true := powers_split gap5_59_7_1 gap5_59_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_11_1_pl : PLift (scanGap1 case5_59 11 = true) := ⟨by decide +kernel⟩
theorem gap5_59_11_1 : scanGap1 case5_59 11 = true := gap5_59_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_11_2_pl : PLift (scanGap2 case5_59 11 = true) := ⟨by decide +kernel⟩
theorem gap5_59_11_2 : scanGap2 case5_59 11 = true := gap5_59_11_2_pl.down

theorem gap5_59_11 : scanGap case5_59 11 = true := powers_split gap5_59_11_1 gap5_59_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_22_1_pl : PLift (scanGap1 case5_59 22 = true) := ⟨by decide +kernel⟩
theorem gap5_59_22_1 : scanGap1 case5_59 22 = true := gap5_59_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_22_2_pl : PLift (scanGap2 case5_59 22 = true) := ⟨by decide +kernel⟩
theorem gap5_59_22_2 : scanGap2 case5_59 22 = true := gap5_59_22_2_pl.down

theorem gap5_59_22 : scanGap case5_59 22 = true := powers_split gap5_59_22_1 gap5_59_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_26_1_pl : PLift (scanGap1 case5_59 26 = true) := ⟨by decide +kernel⟩
theorem gap5_59_26_1 : scanGap1 case5_59 26 = true := gap5_59_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_26_2_pl : PLift (scanGap2 case5_59 26 = true) := ⟨by decide +kernel⟩
theorem gap5_59_26_2 : scanGap2 case5_59 26 = true := gap5_59_26_2_pl.down

theorem gap5_59_26 : scanGap case5_59 26 = true := powers_split gap5_59_26_1 gap5_59_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_34_1_pl : PLift (scanGap1 case5_59 34 = true) := ⟨by decide +kernel⟩
theorem gap5_59_34_1 : scanGap1 case5_59 34 = true := gap5_59_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_34_2_pl : PLift (scanGap2 case5_59 34 = true) := ⟨by decide +kernel⟩
theorem gap5_59_34_2 : scanGap2 case5_59 34 = true := gap5_59_34_2_pl.down

theorem gap5_59_34 : scanGap case5_59 34 = true := powers_split gap5_59_34_1 gap5_59_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_38_1_pl : PLift (scanGap1 case5_59 38 = true) := ⟨by decide +kernel⟩
theorem gap5_59_38_1 : scanGap1 case5_59 38 = true := gap5_59_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_59_38_2_pl : PLift (scanGap2 case5_59 38 = true) := ⟨by decide +kernel⟩
theorem gap5_59_38_2 : scanGap2 case5_59 38 = true := gap5_59_38_2_pl.down

theorem gap5_59_38 : scanGap case5_59 38 = true := powers_split gap5_59_38_1 gap5_59_38_2

theorem scan5_59 : ScanOK case5_59 := ⟨boot5_59, fun z hz => by
  simp only [case5_59, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_59_2
  · exact gap5_59_7
  · exact gap5_59_11
  · exact gap5_59_22
  · exact gap5_59_26
  · exact gap5_59_34
  · exact gap5_59_38
⟩

set_option maxHeartbeats 40000000 in
private def seed5_61_pl : PLift (Seeded case5_61) := ⟨
  start (g:=83) (k:=298) (n:=18529) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 61, 81, 135]) (D:=[183, 243, 305, 405, 549, 915, 1215, 1647, 2745, 4941, 8235]) (by decide +kernel)⟩
theorem seed5_61 : Seeded case5_61 := seed5_61_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_61_1_pl : PLift (scanBoot1 case5_61 = true) := ⟨by decide +kernel⟩
theorem boot5_61_1 : scanBoot1 case5_61 = true := boot5_61_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_61_2_pl : PLift (scanBoot2 case5_61 = true) := ⟨by decide +kernel⟩
theorem boot5_61_2 : scanBoot2 case5_61 = true := boot5_61_2_pl.down

theorem boot5_61 : scanBoot case5_61 = true := powers_split boot5_61_1 boot5_61_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_2_1_pl : PLift (scanGap1 case5_61 2 = true) := ⟨by decide +kernel⟩
theorem gap5_61_2_1 : scanGap1 case5_61 2 = true := gap5_61_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_2_2_pl : PLift (scanGap2 case5_61 2 = true) := ⟨by decide +kernel⟩
theorem gap5_61_2_2 : scanGap2 case5_61 2 = true := gap5_61_2_2_pl.down

theorem gap5_61_2 : scanGap case5_61 2 = true := powers_split gap5_61_2_1 gap5_61_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_7_1_pl : PLift (scanGap1 case5_61 7 = true) := ⟨by decide +kernel⟩
theorem gap5_61_7_1 : scanGap1 case5_61 7 = true := gap5_61_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_7_2_pl : PLift (scanGap2 case5_61 7 = true) := ⟨by decide +kernel⟩
theorem gap5_61_7_2 : scanGap2 case5_61 7 = true := gap5_61_7_2_pl.down

theorem gap5_61_7 : scanGap case5_61 7 = true := powers_split gap5_61_7_1 gap5_61_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_11_1_pl : PLift (scanGap1 case5_61 11 = true) := ⟨by decide +kernel⟩
theorem gap5_61_11_1 : scanGap1 case5_61 11 = true := gap5_61_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_11_2_pl : PLift (scanGap2 case5_61 11 = true) := ⟨by decide +kernel⟩
theorem gap5_61_11_2 : scanGap2 case5_61 11 = true := gap5_61_11_2_pl.down

theorem gap5_61_11 : scanGap case5_61 11 = true := powers_split gap5_61_11_1 gap5_61_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_22_1_pl : PLift (scanGap1 case5_61 22 = true) := ⟨by decide +kernel⟩
theorem gap5_61_22_1 : scanGap1 case5_61 22 = true := gap5_61_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_22_2_pl : PLift (scanGap2 case5_61 22 = true) := ⟨by decide +kernel⟩
theorem gap5_61_22_2 : scanGap2 case5_61 22 = true := gap5_61_22_2_pl.down

theorem gap5_61_22 : scanGap case5_61 22 = true := powers_split gap5_61_22_1 gap5_61_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_26_1_pl : PLift (scanGap1 case5_61 26 = true) := ⟨by decide +kernel⟩
theorem gap5_61_26_1 : scanGap1 case5_61 26 = true := gap5_61_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_26_2_pl : PLift (scanGap2 case5_61 26 = true) := ⟨by decide +kernel⟩
theorem gap5_61_26_2 : scanGap2 case5_61 26 = true := gap5_61_26_2_pl.down

theorem gap5_61_26 : scanGap case5_61 26 = true := powers_split gap5_61_26_1 gap5_61_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_34_1_pl : PLift (scanGap1 case5_61 34 = true) := ⟨by decide +kernel⟩
theorem gap5_61_34_1 : scanGap1 case5_61 34 = true := gap5_61_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_34_2_pl : PLift (scanGap2 case5_61 34 = true) := ⟨by decide +kernel⟩
theorem gap5_61_34_2 : scanGap2 case5_61 34 = true := gap5_61_34_2_pl.down

theorem gap5_61_34 : scanGap case5_61 34 = true := powers_split gap5_61_34_1 gap5_61_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_38_1_pl : PLift (scanGap1 case5_61 38 = true) := ⟨by decide +kernel⟩
theorem gap5_61_38_1 : scanGap1 case5_61 38 = true := gap5_61_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_38_2_pl : PLift (scanGap2 case5_61 38 = true) := ⟨by decide +kernel⟩
theorem gap5_61_38_2 : scanGap2 case5_61 38 = true := gap5_61_38_2_pl.down

theorem gap5_61_38 : scanGap case5_61 38 = true := powers_split gap5_61_38_1 gap5_61_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_83_1_pl : PLift (scanGap1 case5_61 83 = true) := ⟨by decide +kernel⟩
theorem gap5_61_83_1 : scanGap1 case5_61 83 = true := gap5_61_83_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_61_83_2_pl : PLift (scanGap2 case5_61 83 = true) := ⟨by decide +kernel⟩
theorem gap5_61_83_2 : scanGap2 case5_61 83 = true := gap5_61_83_2_pl.down

theorem gap5_61_83 : scanGap case5_61 83 = true := powers_split gap5_61_83_1 gap5_61_83_2

theorem scan5_61 : ScanOK case5_61 := ⟨boot5_61, fun z hz => by
  simp only [case5_61, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_61_2
  · exact gap5_61_7
  · exact gap5_61_11
  · exact gap5_61_22
  · exact gap5_61_26
  · exact gap5_61_34
  · exact gap5_61_38
  · exact gap5_61_83
⟩

set_option maxHeartbeats 40000000 in
private def seed5_67_pl : PLift (Seeded case5_67) := ⟨
  start (g:=38) (k:=133) (n:=20352) (last:=67)
    (L:=[1, 3, 5, 9, 15, 27, 45, 67]) (D:=[81, 135, 201, 243, 335, 405, 603, 1005, 1215, 1809, 3015, 5427, 9045]) (by decide +kernel)⟩
theorem seed5_67 : Seeded case5_67 := seed5_67_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_67_1_pl : PLift (scanBoot1 case5_67 = true) := ⟨by decide +kernel⟩
theorem boot5_67_1 : scanBoot1 case5_67 = true := boot5_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_67_2_pl : PLift (scanBoot2 case5_67 = true) := ⟨by decide +kernel⟩
theorem boot5_67_2 : scanBoot2 case5_67 = true := boot5_67_2_pl.down

theorem boot5_67 : scanBoot case5_67 = true := powers_split boot5_67_1 boot5_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_2_1_pl : PLift (scanGap1 case5_67 2 = true) := ⟨by decide +kernel⟩
theorem gap5_67_2_1 : scanGap1 case5_67 2 = true := gap5_67_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_2_2_pl : PLift (scanGap2 case5_67 2 = true) := ⟨by decide +kernel⟩
theorem gap5_67_2_2 : scanGap2 case5_67 2 = true := gap5_67_2_2_pl.down

theorem gap5_67_2 : scanGap case5_67 2 = true := powers_split gap5_67_2_1 gap5_67_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_7_1_pl : PLift (scanGap1 case5_67 7 = true) := ⟨by decide +kernel⟩
theorem gap5_67_7_1 : scanGap1 case5_67 7 = true := gap5_67_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_7_2_pl : PLift (scanGap2 case5_67 7 = true) := ⟨by decide +kernel⟩
theorem gap5_67_7_2 : scanGap2 case5_67 7 = true := gap5_67_7_2_pl.down

theorem gap5_67_7 : scanGap case5_67 7 = true := powers_split gap5_67_7_1 gap5_67_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_11_1_pl : PLift (scanGap1 case5_67 11 = true) := ⟨by decide +kernel⟩
theorem gap5_67_11_1 : scanGap1 case5_67 11 = true := gap5_67_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_11_2_pl : PLift (scanGap2 case5_67 11 = true) := ⟨by decide +kernel⟩
theorem gap5_67_11_2 : scanGap2 case5_67 11 = true := gap5_67_11_2_pl.down

theorem gap5_67_11 : scanGap case5_67 11 = true := powers_split gap5_67_11_1 gap5_67_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_22_1_pl : PLift (scanGap1 case5_67 22 = true) := ⟨by decide +kernel⟩
theorem gap5_67_22_1 : scanGap1 case5_67 22 = true := gap5_67_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_22_2_pl : PLift (scanGap2 case5_67 22 = true) := ⟨by decide +kernel⟩
theorem gap5_67_22_2 : scanGap2 case5_67 22 = true := gap5_67_22_2_pl.down

theorem gap5_67_22 : scanGap case5_67 22 = true := powers_split gap5_67_22_1 gap5_67_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_26_1_pl : PLift (scanGap1 case5_67 26 = true) := ⟨by decide +kernel⟩
theorem gap5_67_26_1 : scanGap1 case5_67 26 = true := gap5_67_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_26_2_pl : PLift (scanGap2 case5_67 26 = true) := ⟨by decide +kernel⟩
theorem gap5_67_26_2 : scanGap2 case5_67 26 = true := gap5_67_26_2_pl.down

theorem gap5_67_26 : scanGap case5_67 26 = true := powers_split gap5_67_26_1 gap5_67_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_34_1_pl : PLift (scanGap1 case5_67 34 = true) := ⟨by decide +kernel⟩
theorem gap5_67_34_1 : scanGap1 case5_67 34 = true := gap5_67_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_34_2_pl : PLift (scanGap2 case5_67 34 = true) := ⟨by decide +kernel⟩
theorem gap5_67_34_2 : scanGap2 case5_67 34 = true := gap5_67_34_2_pl.down

theorem gap5_67_34 : scanGap case5_67 34 = true := powers_split gap5_67_34_1 gap5_67_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_38_1_pl : PLift (scanGap1 case5_67 38 = true) := ⟨by decide +kernel⟩
theorem gap5_67_38_1 : scanGap1 case5_67 38 = true := gap5_67_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_67_38_2_pl : PLift (scanGap2 case5_67 38 = true) := ⟨by decide +kernel⟩
theorem gap5_67_38_2 : scanGap2 case5_67 38 = true := gap5_67_38_2_pl.down

theorem gap5_67_38 : scanGap case5_67 38 = true := powers_split gap5_67_38_1 gap5_67_38_2

theorem scan5_67 : ScanOK case5_67 := ⟨boot5_67, fun z hz => by
  simp only [case5_67, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_67_2
  · exact gap5_67_7
  · exact gap5_67_11
  · exact gap5_67_22
  · exact gap5_67_26
  · exact gap5_67_34
  · exact gap5_67_38
⟩

set_option maxHeartbeats 40000000 in
private def seed5_71_pl : PLift (Seeded case5_71) := ⟨
  start (g:=67) (k:=324) (n:=21567) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 71, 81, 135]) (D:=[213, 243, 355, 405, 639, 1065, 1215, 1917, 3195, 5751, 9585]) (by decide +kernel)⟩
theorem seed5_71 : Seeded case5_71 := seed5_71_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_71_1_pl : PLift (scanBoot1 case5_71 = true) := ⟨by decide +kernel⟩
theorem boot5_71_1 : scanBoot1 case5_71 = true := boot5_71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_71_2_pl : PLift (scanBoot2 case5_71 = true) := ⟨by decide +kernel⟩
theorem boot5_71_2 : scanBoot2 case5_71 = true := boot5_71_2_pl.down

theorem boot5_71 : scanBoot case5_71 = true := powers_split boot5_71_1 boot5_71_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_2_1_pl : PLift (scanGap1 case5_71 2 = true) := ⟨by decide +kernel⟩
theorem gap5_71_2_1 : scanGap1 case5_71 2 = true := gap5_71_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_2_2_pl : PLift (scanGap2 case5_71 2 = true) := ⟨by decide +kernel⟩
theorem gap5_71_2_2 : scanGap2 case5_71 2 = true := gap5_71_2_2_pl.down

theorem gap5_71_2 : scanGap case5_71 2 = true := powers_split gap5_71_2_1 gap5_71_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_7_1_pl : PLift (scanGap1 case5_71 7 = true) := ⟨by decide +kernel⟩
theorem gap5_71_7_1 : scanGap1 case5_71 7 = true := gap5_71_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_7_2_pl : PLift (scanGap2 case5_71 7 = true) := ⟨by decide +kernel⟩
theorem gap5_71_7_2 : scanGap2 case5_71 7 = true := gap5_71_7_2_pl.down

theorem gap5_71_7 : scanGap case5_71 7 = true := powers_split gap5_71_7_1 gap5_71_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_11_1_pl : PLift (scanGap1 case5_71 11 = true) := ⟨by decide +kernel⟩
theorem gap5_71_11_1 : scanGap1 case5_71 11 = true := gap5_71_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_11_2_pl : PLift (scanGap2 case5_71 11 = true) := ⟨by decide +kernel⟩
theorem gap5_71_11_2 : scanGap2 case5_71 11 = true := gap5_71_11_2_pl.down

theorem gap5_71_11 : scanGap case5_71 11 = true := powers_split gap5_71_11_1 gap5_71_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_22_1_pl : PLift (scanGap1 case5_71 22 = true) := ⟨by decide +kernel⟩
theorem gap5_71_22_1 : scanGap1 case5_71 22 = true := gap5_71_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_22_2_pl : PLift (scanGap2 case5_71 22 = true) := ⟨by decide +kernel⟩
theorem gap5_71_22_2 : scanGap2 case5_71 22 = true := gap5_71_22_2_pl.down

theorem gap5_71_22 : scanGap case5_71 22 = true := powers_split gap5_71_22_1 gap5_71_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_26_1_pl : PLift (scanGap1 case5_71 26 = true) := ⟨by decide +kernel⟩
theorem gap5_71_26_1 : scanGap1 case5_71 26 = true := gap5_71_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_26_2_pl : PLift (scanGap2 case5_71 26 = true) := ⟨by decide +kernel⟩
theorem gap5_71_26_2 : scanGap2 case5_71 26 = true := gap5_71_26_2_pl.down

theorem gap5_71_26 : scanGap case5_71 26 = true := powers_split gap5_71_26_1 gap5_71_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_34_1_pl : PLift (scanGap1 case5_71 34 = true) := ⟨by decide +kernel⟩
theorem gap5_71_34_1 : scanGap1 case5_71 34 = true := gap5_71_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_34_2_pl : PLift (scanGap2 case5_71 34 = true) := ⟨by decide +kernel⟩
theorem gap5_71_34_2 : scanGap2 case5_71 34 = true := gap5_71_34_2_pl.down

theorem gap5_71_34 : scanGap case5_71 34 = true := powers_split gap5_71_34_1 gap5_71_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_38_1_pl : PLift (scanGap1 case5_71 38 = true) := ⟨by decide +kernel⟩
theorem gap5_71_38_1 : scanGap1 case5_71 38 = true := gap5_71_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_38_2_pl : PLift (scanGap2 case5_71 38 = true) := ⟨by decide +kernel⟩
theorem gap5_71_38_2 : scanGap2 case5_71 38 = true := gap5_71_38_2_pl.down

theorem gap5_71_38 : scanGap case5_71 38 = true := powers_split gap5_71_38_1 gap5_71_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_67_1_pl : PLift (scanGap1 case5_71 67 = true) := ⟨by decide +kernel⟩
theorem gap5_71_67_1 : scanGap1 case5_71 67 = true := gap5_71_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_71_67_2_pl : PLift (scanGap2 case5_71 67 = true) := ⟨by decide +kernel⟩
theorem gap5_71_67_2 : scanGap2 case5_71 67 = true := gap5_71_67_2_pl.down

theorem gap5_71_67 : scanGap case5_71 67 = true := powers_split gap5_71_67_1 gap5_71_67_2

theorem scan5_71 : ScanOK case5_71 := ⟨boot5_71, fun z hz => by
  simp only [case5_71, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_71_2
  · exact gap5_71_7
  · exact gap5_71_11
  · exact gap5_71_22
  · exact gap5_71_26
  · exact gap5_71_34
  · exact gap5_71_38
  · exact gap5_71_67
⟩

set_option maxHeartbeats 40000000 in
private def seed5_73_pl : PLift (Seeded case5_73) := ⟨
  start (g:=107) (k:=505) (n:=22174) (last:=219)
    (L:=[1, 3, 5, 9, 15, 27, 45, 73, 81, 135, 219]) (D:=[243, 365, 405, 657, 1095, 1215, 1971, 3285, 5913, 9855]) (by decide +kernel)⟩
theorem seed5_73 : Seeded case5_73 := seed5_73_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_73_1_pl : PLift (scanBoot1 case5_73 = true) := ⟨by decide +kernel⟩
theorem boot5_73_1 : scanBoot1 case5_73 = true := boot5_73_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_73_2_pl : PLift (scanBoot2 case5_73 = true) := ⟨by decide +kernel⟩
theorem boot5_73_2 : scanBoot2 case5_73 = true := boot5_73_2_pl.down

theorem boot5_73 : scanBoot case5_73 = true := powers_split boot5_73_1 boot5_73_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_2_1_pl : PLift (scanGap1 case5_73 2 = true) := ⟨by decide +kernel⟩
theorem gap5_73_2_1 : scanGap1 case5_73 2 = true := gap5_73_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_2_2_pl : PLift (scanGap2 case5_73 2 = true) := ⟨by decide +kernel⟩
theorem gap5_73_2_2 : scanGap2 case5_73 2 = true := gap5_73_2_2_pl.down

theorem gap5_73_2 : scanGap case5_73 2 = true := powers_split gap5_73_2_1 gap5_73_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_7_1_pl : PLift (scanGap1 case5_73 7 = true) := ⟨by decide +kernel⟩
theorem gap5_73_7_1 : scanGap1 case5_73 7 = true := gap5_73_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_7_2_pl : PLift (scanGap2 case5_73 7 = true) := ⟨by decide +kernel⟩
theorem gap5_73_7_2 : scanGap2 case5_73 7 = true := gap5_73_7_2_pl.down

theorem gap5_73_7 : scanGap case5_73 7 = true := powers_split gap5_73_7_1 gap5_73_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_11_1_pl : PLift (scanGap1 case5_73 11 = true) := ⟨by decide +kernel⟩
theorem gap5_73_11_1 : scanGap1 case5_73 11 = true := gap5_73_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_11_2_pl : PLift (scanGap2 case5_73 11 = true) := ⟨by decide +kernel⟩
theorem gap5_73_11_2 : scanGap2 case5_73 11 = true := gap5_73_11_2_pl.down

theorem gap5_73_11 : scanGap case5_73 11 = true := powers_split gap5_73_11_1 gap5_73_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_22_1_pl : PLift (scanGap1 case5_73 22 = true) := ⟨by decide +kernel⟩
theorem gap5_73_22_1 : scanGap1 case5_73 22 = true := gap5_73_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_22_2_pl : PLift (scanGap2 case5_73 22 = true) := ⟨by decide +kernel⟩
theorem gap5_73_22_2 : scanGap2 case5_73 22 = true := gap5_73_22_2_pl.down

theorem gap5_73_22 : scanGap case5_73 22 = true := powers_split gap5_73_22_1 gap5_73_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_26_1_pl : PLift (scanGap1 case5_73 26 = true) := ⟨by decide +kernel⟩
theorem gap5_73_26_1 : scanGap1 case5_73 26 = true := gap5_73_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_26_2_pl : PLift (scanGap2 case5_73 26 = true) := ⟨by decide +kernel⟩
theorem gap5_73_26_2 : scanGap2 case5_73 26 = true := gap5_73_26_2_pl.down

theorem gap5_73_26 : scanGap case5_73 26 = true := powers_split gap5_73_26_1 gap5_73_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_34_1_pl : PLift (scanGap1 case5_73 34 = true) := ⟨by decide +kernel⟩
theorem gap5_73_34_1 : scanGap1 case5_73 34 = true := gap5_73_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_34_2_pl : PLift (scanGap2 case5_73 34 = true) := ⟨by decide +kernel⟩
theorem gap5_73_34_2 : scanGap2 case5_73 34 = true := gap5_73_34_2_pl.down

theorem gap5_73_34 : scanGap case5_73 34 = true := powers_split gap5_73_34_1 gap5_73_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_38_1_pl : PLift (scanGap1 case5_73 38 = true) := ⟨by decide +kernel⟩
theorem gap5_73_38_1 : scanGap1 case5_73 38 = true := gap5_73_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_38_2_pl : PLift (scanGap2 case5_73 38 = true) := ⟨by decide +kernel⟩
theorem gap5_73_38_2 : scanGap2 case5_73 38 = true := gap5_73_38_2_pl.down

theorem gap5_73_38 : scanGap case5_73 38 = true := powers_split gap5_73_38_1 gap5_73_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_67_1_pl : PLift (scanGap1 case5_73 67 = true) := ⟨by decide +kernel⟩
theorem gap5_73_67_1 : scanGap1 case5_73 67 = true := gap5_73_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_67_2_pl : PLift (scanGap2 case5_73 67 = true) := ⟨by decide +kernel⟩
theorem gap5_73_67_2 : scanGap2 case5_73 67 = true := gap5_73_67_2_pl.down

theorem gap5_73_67 : scanGap case5_73 67 = true := powers_split gap5_73_67_1 gap5_73_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_71_1_pl : PLift (scanGap1 case5_73 71 = true) := ⟨by decide +kernel⟩
theorem gap5_73_71_1 : scanGap1 case5_73 71 = true := gap5_73_71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_71_2_pl : PLift (scanGap2 case5_73 71 = true) := ⟨by decide +kernel⟩
theorem gap5_73_71_2 : scanGap2 case5_73 71 = true := gap5_73_71_2_pl.down

theorem gap5_73_71 : scanGap case5_73 71 = true := powers_split gap5_73_71_1 gap5_73_71_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_107_1_pl : PLift (scanGap1 case5_73 107 = true) := ⟨by decide +kernel⟩
theorem gap5_73_107_1 : scanGap1 case5_73 107 = true := gap5_73_107_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_73_107_2_pl : PLift (scanGap2 case5_73 107 = true) := ⟨by decide +kernel⟩
theorem gap5_73_107_2 : scanGap2 case5_73 107 = true := gap5_73_107_2_pl.down

theorem gap5_73_107 : scanGap case5_73 107 = true := powers_split gap5_73_107_1 gap5_73_107_2

theorem scan5_73 : ScanOK case5_73 := ⟨boot5_73, fun z hz => by
  simp only [case5_73, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_73_2
  · exact gap5_73_7
  · exact gap5_73_11
  · exact gap5_73_22
  · exact gap5_73_26
  · exact gap5_73_34
  · exact gap5_73_38
  · exact gap5_73_67
  · exact gap5_73_71
  · exact gap5_73_107
⟩

set_option maxHeartbeats 40000000 in
private def seed5_79_pl : PLift (Seeded case5_79) := ⟨
  start (g:=71) (k:=328) (n:=23997) (last:=135)
    (L:=[1, 3, 5, 9, 15, 27, 45, 79, 81, 135]) (D:=[237, 243, 395, 405, 711, 1185, 1215, 2133, 3555, 6399, 10665]) (by decide +kernel)⟩
theorem seed5_79 : Seeded case5_79 := seed5_79_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_79_1_pl : PLift (scanBoot1 case5_79 = true) := ⟨by decide +kernel⟩
theorem boot5_79_1 : scanBoot1 case5_79 = true := boot5_79_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_79_2_pl : PLift (scanBoot2 case5_79 = true) := ⟨by decide +kernel⟩
theorem boot5_79_2 : scanBoot2 case5_79 = true := boot5_79_2_pl.down

theorem boot5_79 : scanBoot case5_79 = true := powers_split boot5_79_1 boot5_79_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_2_1_pl : PLift (scanGap1 case5_79 2 = true) := ⟨by decide +kernel⟩
theorem gap5_79_2_1 : scanGap1 case5_79 2 = true := gap5_79_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_2_2_pl : PLift (scanGap2 case5_79 2 = true) := ⟨by decide +kernel⟩
theorem gap5_79_2_2 : scanGap2 case5_79 2 = true := gap5_79_2_2_pl.down

theorem gap5_79_2 : scanGap case5_79 2 = true := powers_split gap5_79_2_1 gap5_79_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_7_1_pl : PLift (scanGap1 case5_79 7 = true) := ⟨by decide +kernel⟩
theorem gap5_79_7_1 : scanGap1 case5_79 7 = true := gap5_79_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_7_2_pl : PLift (scanGap2 case5_79 7 = true) := ⟨by decide +kernel⟩
theorem gap5_79_7_2 : scanGap2 case5_79 7 = true := gap5_79_7_2_pl.down

theorem gap5_79_7 : scanGap case5_79 7 = true := powers_split gap5_79_7_1 gap5_79_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_11_1_pl : PLift (scanGap1 case5_79 11 = true) := ⟨by decide +kernel⟩
theorem gap5_79_11_1 : scanGap1 case5_79 11 = true := gap5_79_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_11_2_pl : PLift (scanGap2 case5_79 11 = true) := ⟨by decide +kernel⟩
theorem gap5_79_11_2 : scanGap2 case5_79 11 = true := gap5_79_11_2_pl.down

theorem gap5_79_11 : scanGap case5_79 11 = true := powers_split gap5_79_11_1 gap5_79_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_22_1_pl : PLift (scanGap1 case5_79 22 = true) := ⟨by decide +kernel⟩
theorem gap5_79_22_1 : scanGap1 case5_79 22 = true := gap5_79_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_22_2_pl : PLift (scanGap2 case5_79 22 = true) := ⟨by decide +kernel⟩
theorem gap5_79_22_2 : scanGap2 case5_79 22 = true := gap5_79_22_2_pl.down

theorem gap5_79_22 : scanGap case5_79 22 = true := powers_split gap5_79_22_1 gap5_79_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_26_1_pl : PLift (scanGap1 case5_79 26 = true) := ⟨by decide +kernel⟩
theorem gap5_79_26_1 : scanGap1 case5_79 26 = true := gap5_79_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_26_2_pl : PLift (scanGap2 case5_79 26 = true) := ⟨by decide +kernel⟩
theorem gap5_79_26_2 : scanGap2 case5_79 26 = true := gap5_79_26_2_pl.down

theorem gap5_79_26 : scanGap case5_79 26 = true := powers_split gap5_79_26_1 gap5_79_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_34_1_pl : PLift (scanGap1 case5_79 34 = true) := ⟨by decide +kernel⟩
theorem gap5_79_34_1 : scanGap1 case5_79 34 = true := gap5_79_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_34_2_pl : PLift (scanGap2 case5_79 34 = true) := ⟨by decide +kernel⟩
theorem gap5_79_34_2 : scanGap2 case5_79 34 = true := gap5_79_34_2_pl.down

theorem gap5_79_34 : scanGap case5_79 34 = true := powers_split gap5_79_34_1 gap5_79_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_38_1_pl : PLift (scanGap1 case5_79 38 = true) := ⟨by decide +kernel⟩
theorem gap5_79_38_1 : scanGap1 case5_79 38 = true := gap5_79_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_38_2_pl : PLift (scanGap2 case5_79 38 = true) := ⟨by decide +kernel⟩
theorem gap5_79_38_2 : scanGap2 case5_79 38 = true := gap5_79_38_2_pl.down

theorem gap5_79_38 : scanGap case5_79 38 = true := powers_split gap5_79_38_1 gap5_79_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_67_1_pl : PLift (scanGap1 case5_79 67 = true) := ⟨by decide +kernel⟩
theorem gap5_79_67_1 : scanGap1 case5_79 67 = true := gap5_79_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_67_2_pl : PLift (scanGap2 case5_79 67 = true) := ⟨by decide +kernel⟩
theorem gap5_79_67_2 : scanGap2 case5_79 67 = true := gap5_79_67_2_pl.down

theorem gap5_79_67 : scanGap case5_79 67 = true := powers_split gap5_79_67_1 gap5_79_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_71_1_pl : PLift (scanGap1 case5_79 71 = true) := ⟨by decide +kernel⟩
theorem gap5_79_71_1 : scanGap1 case5_79 71 = true := gap5_79_71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_79_71_2_pl : PLift (scanGap2 case5_79 71 = true) := ⟨by decide +kernel⟩
theorem gap5_79_71_2 : scanGap2 case5_79 71 = true := gap5_79_71_2_pl.down

theorem gap5_79_71 : scanGap case5_79 71 = true := powers_split gap5_79_71_1 gap5_79_71_2

theorem scan5_79 : ScanOK case5_79 := ⟨boot5_79, fun z hz => by
  simp only [case5_79, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_79_2
  · exact gap5_79_7
  · exact gap5_79_11
  · exact gap5_79_22
  · exact gap5_79_26
  · exact gap5_79_34
  · exact gap5_79_38
  · exact gap5_79_67
  · exact gap5_79_71
⟩

set_option maxHeartbeats 40000000 in
private def seed5_83_pl : PLift (Seeded case5_83) := ⟨
  start (g:=202) (k:=693) (n:=25212) (last:=249)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 83, 135, 243, 249]) (D:=[405, 415, 747, 1215, 1245, 2241, 3735, 6723, 11205]) (by decide +kernel)⟩
theorem seed5_83 : Seeded case5_83 := seed5_83_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_83_1_pl : PLift (scanBoot1 case5_83 = true) := ⟨by decide +kernel⟩
theorem boot5_83_1 : scanBoot1 case5_83 = true := boot5_83_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_83_2_pl : PLift (scanBoot2 case5_83 = true) := ⟨by decide +kernel⟩
theorem boot5_83_2 : scanBoot2 case5_83 = true := boot5_83_2_pl.down

theorem boot5_83 : scanBoot case5_83 = true := powers_split boot5_83_1 boot5_83_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_2_1_pl : PLift (scanGap1 case5_83 2 = true) := ⟨by decide +kernel⟩
theorem gap5_83_2_1 : scanGap1 case5_83 2 = true := gap5_83_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_2_2_pl : PLift (scanGap2 case5_83 2 = true) := ⟨by decide +kernel⟩
theorem gap5_83_2_2 : scanGap2 case5_83 2 = true := gap5_83_2_2_pl.down

theorem gap5_83_2 : scanGap case5_83 2 = true := powers_split gap5_83_2_1 gap5_83_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_7_1_pl : PLift (scanGap1 case5_83 7 = true) := ⟨by decide +kernel⟩
theorem gap5_83_7_1 : scanGap1 case5_83 7 = true := gap5_83_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_7_2_pl : PLift (scanGap2 case5_83 7 = true) := ⟨by decide +kernel⟩
theorem gap5_83_7_2 : scanGap2 case5_83 7 = true := gap5_83_7_2_pl.down

theorem gap5_83_7 : scanGap case5_83 7 = true := powers_split gap5_83_7_1 gap5_83_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_11_1_pl : PLift (scanGap1 case5_83 11 = true) := ⟨by decide +kernel⟩
theorem gap5_83_11_1 : scanGap1 case5_83 11 = true := gap5_83_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_11_2_pl : PLift (scanGap2 case5_83 11 = true) := ⟨by decide +kernel⟩
theorem gap5_83_11_2 : scanGap2 case5_83 11 = true := gap5_83_11_2_pl.down

theorem gap5_83_11 : scanGap case5_83 11 = true := powers_split gap5_83_11_1 gap5_83_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_22_1_pl : PLift (scanGap1 case5_83 22 = true) := ⟨by decide +kernel⟩
theorem gap5_83_22_1 : scanGap1 case5_83 22 = true := gap5_83_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_22_2_pl : PLift (scanGap2 case5_83 22 = true) := ⟨by decide +kernel⟩
theorem gap5_83_22_2 : scanGap2 case5_83 22 = true := gap5_83_22_2_pl.down

theorem gap5_83_22 : scanGap case5_83 22 = true := powers_split gap5_83_22_1 gap5_83_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_26_1_pl : PLift (scanGap1 case5_83 26 = true) := ⟨by decide +kernel⟩
theorem gap5_83_26_1 : scanGap1 case5_83 26 = true := gap5_83_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_26_2_pl : PLift (scanGap2 case5_83 26 = true) := ⟨by decide +kernel⟩
theorem gap5_83_26_2 : scanGap2 case5_83 26 = true := gap5_83_26_2_pl.down

theorem gap5_83_26 : scanGap case5_83 26 = true := powers_split gap5_83_26_1 gap5_83_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_34_1_pl : PLift (scanGap1 case5_83 34 = true) := ⟨by decide +kernel⟩
theorem gap5_83_34_1 : scanGap1 case5_83 34 = true := gap5_83_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_34_2_pl : PLift (scanGap2 case5_83 34 = true) := ⟨by decide +kernel⟩
theorem gap5_83_34_2 : scanGap2 case5_83 34 = true := gap5_83_34_2_pl.down

theorem gap5_83_34 : scanGap case5_83 34 = true := powers_split gap5_83_34_1 gap5_83_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_38_1_pl : PLift (scanGap1 case5_83 38 = true) := ⟨by decide +kernel⟩
theorem gap5_83_38_1 : scanGap1 case5_83 38 = true := gap5_83_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_38_2_pl : PLift (scanGap2 case5_83 38 = true) := ⟨by decide +kernel⟩
theorem gap5_83_38_2 : scanGap2 case5_83 38 = true := gap5_83_38_2_pl.down

theorem gap5_83_38 : scanGap case5_83 38 = true := powers_split gap5_83_38_1 gap5_83_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_67_1_pl : PLift (scanGap1 case5_83 67 = true) := ⟨by decide +kernel⟩
theorem gap5_83_67_1 : scanGap1 case5_83 67 = true := gap5_83_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_67_2_pl : PLift (scanGap2 case5_83 67 = true) := ⟨by decide +kernel⟩
theorem gap5_83_67_2 : scanGap2 case5_83 67 = true := gap5_83_67_2_pl.down

theorem gap5_83_67 : scanGap case5_83 67 = true := powers_split gap5_83_67_1 gap5_83_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_71_1_pl : PLift (scanGap1 case5_83 71 = true) := ⟨by decide +kernel⟩
theorem gap5_83_71_1 : scanGap1 case5_83 71 = true := gap5_83_71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_71_2_pl : PLift (scanGap2 case5_83 71 = true) := ⟨by decide +kernel⟩
theorem gap5_83_71_2 : scanGap2 case5_83 71 = true := gap5_83_71_2_pl.down

theorem gap5_83_71 : scanGap case5_83 71 = true := powers_split gap5_83_71_1 gap5_83_71_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_79_1_pl : PLift (scanGap1 case5_83 79 = true) := ⟨by decide +kernel⟩
theorem gap5_83_79_1 : scanGap1 case5_83 79 = true := gap5_83_79_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_79_2_pl : PLift (scanGap2 case5_83 79 = true) := ⟨by decide +kernel⟩
theorem gap5_83_79_2 : scanGap2 case5_83 79 = true := gap5_83_79_2_pl.down

theorem gap5_83_79 : scanGap case5_83 79 = true := powers_split gap5_83_79_1 gap5_83_79_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_202_1_pl : PLift (scanGap1 case5_83 202 = true) := ⟨by decide +kernel⟩
theorem gap5_83_202_1 : scanGap1 case5_83 202 = true := gap5_83_202_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_83_202_2_pl : PLift (scanGap2 case5_83 202 = true) := ⟨by decide +kernel⟩
theorem gap5_83_202_2 : scanGap2 case5_83 202 = true := gap5_83_202_2_pl.down

theorem gap5_83_202 : scanGap case5_83 202 = true := powers_split gap5_83_202_1 gap5_83_202_2

theorem scan5_83 : ScanOK case5_83 := ⟨boot5_83, fun z hz => by
  simp only [case5_83, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_83_2
  · exact gap5_83_7
  · exact gap5_83_11
  · exact gap5_83_22
  · exact gap5_83_26
  · exact gap5_83_34
  · exact gap5_83_38
  · exact gap5_83_67
  · exact gap5_83_71
  · exact gap5_83_79
  · exact gap5_83_202
⟩

set_option maxHeartbeats 40000000 in
private def seed5_89_pl : PLift (Seeded case5_89) := ⟨
  start (g:=115) (k:=537) (n:=27034) (last:=243)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 89, 135, 243]) (D:=[267, 405, 445, 801, 1215, 1335, 2403, 4005, 7209, 12015]) (by decide +kernel)⟩
theorem seed5_89 : Seeded case5_89 := seed5_89_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_89_1_pl : PLift (scanBoot1 case5_89 = true) := ⟨by decide +kernel⟩
theorem boot5_89_1 : scanBoot1 case5_89 = true := boot5_89_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_89_2_pl : PLift (scanBoot2 case5_89 = true) := ⟨by decide +kernel⟩
theorem boot5_89_2 : scanBoot2 case5_89 = true := boot5_89_2_pl.down

theorem boot5_89 : scanBoot case5_89 = true := powers_split boot5_89_1 boot5_89_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_2_1_pl : PLift (scanGap1 case5_89 2 = true) := ⟨by decide +kernel⟩
theorem gap5_89_2_1 : scanGap1 case5_89 2 = true := gap5_89_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_2_2_pl : PLift (scanGap2 case5_89 2 = true) := ⟨by decide +kernel⟩
theorem gap5_89_2_2 : scanGap2 case5_89 2 = true := gap5_89_2_2_pl.down

theorem gap5_89_2 : scanGap case5_89 2 = true := powers_split gap5_89_2_1 gap5_89_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_7_1_pl : PLift (scanGap1 case5_89 7 = true) := ⟨by decide +kernel⟩
theorem gap5_89_7_1 : scanGap1 case5_89 7 = true := gap5_89_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_7_2_pl : PLift (scanGap2 case5_89 7 = true) := ⟨by decide +kernel⟩
theorem gap5_89_7_2 : scanGap2 case5_89 7 = true := gap5_89_7_2_pl.down

theorem gap5_89_7 : scanGap case5_89 7 = true := powers_split gap5_89_7_1 gap5_89_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_11_1_pl : PLift (scanGap1 case5_89 11 = true) := ⟨by decide +kernel⟩
theorem gap5_89_11_1 : scanGap1 case5_89 11 = true := gap5_89_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_11_2_pl : PLift (scanGap2 case5_89 11 = true) := ⟨by decide +kernel⟩
theorem gap5_89_11_2 : scanGap2 case5_89 11 = true := gap5_89_11_2_pl.down

theorem gap5_89_11 : scanGap case5_89 11 = true := powers_split gap5_89_11_1 gap5_89_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_22_1_pl : PLift (scanGap1 case5_89 22 = true) := ⟨by decide +kernel⟩
theorem gap5_89_22_1 : scanGap1 case5_89 22 = true := gap5_89_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_22_2_pl : PLift (scanGap2 case5_89 22 = true) := ⟨by decide +kernel⟩
theorem gap5_89_22_2 : scanGap2 case5_89 22 = true := gap5_89_22_2_pl.down

theorem gap5_89_22 : scanGap case5_89 22 = true := powers_split gap5_89_22_1 gap5_89_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_26_1_pl : PLift (scanGap1 case5_89 26 = true) := ⟨by decide +kernel⟩
theorem gap5_89_26_1 : scanGap1 case5_89 26 = true := gap5_89_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_26_2_pl : PLift (scanGap2 case5_89 26 = true) := ⟨by decide +kernel⟩
theorem gap5_89_26_2 : scanGap2 case5_89 26 = true := gap5_89_26_2_pl.down

theorem gap5_89_26 : scanGap case5_89 26 = true := powers_split gap5_89_26_1 gap5_89_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_34_1_pl : PLift (scanGap1 case5_89 34 = true) := ⟨by decide +kernel⟩
theorem gap5_89_34_1 : scanGap1 case5_89 34 = true := gap5_89_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_34_2_pl : PLift (scanGap2 case5_89 34 = true) := ⟨by decide +kernel⟩
theorem gap5_89_34_2 : scanGap2 case5_89 34 = true := gap5_89_34_2_pl.down

theorem gap5_89_34 : scanGap case5_89 34 = true := powers_split gap5_89_34_1 gap5_89_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_38_1_pl : PLift (scanGap1 case5_89 38 = true) := ⟨by decide +kernel⟩
theorem gap5_89_38_1 : scanGap1 case5_89 38 = true := gap5_89_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_38_2_pl : PLift (scanGap2 case5_89 38 = true) := ⟨by decide +kernel⟩
theorem gap5_89_38_2 : scanGap2 case5_89 38 = true := gap5_89_38_2_pl.down

theorem gap5_89_38 : scanGap case5_89 38 = true := powers_split gap5_89_38_1 gap5_89_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_67_1_pl : PLift (scanGap1 case5_89 67 = true) := ⟨by decide +kernel⟩
theorem gap5_89_67_1 : scanGap1 case5_89 67 = true := gap5_89_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_67_2_pl : PLift (scanGap2 case5_89 67 = true) := ⟨by decide +kernel⟩
theorem gap5_89_67_2 : scanGap2 case5_89 67 = true := gap5_89_67_2_pl.down

theorem gap5_89_67 : scanGap case5_89 67 = true := powers_split gap5_89_67_1 gap5_89_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_71_1_pl : PLift (scanGap1 case5_89 71 = true) := ⟨by decide +kernel⟩
theorem gap5_89_71_1 : scanGap1 case5_89 71 = true := gap5_89_71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_71_2_pl : PLift (scanGap2 case5_89 71 = true) := ⟨by decide +kernel⟩
theorem gap5_89_71_2 : scanGap2 case5_89 71 = true := gap5_89_71_2_pl.down

theorem gap5_89_71 : scanGap case5_89 71 = true := powers_split gap5_89_71_1 gap5_89_71_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_79_1_pl : PLift (scanGap1 case5_89 79 = true) := ⟨by decide +kernel⟩
theorem gap5_89_79_1 : scanGap1 case5_89 79 = true := gap5_89_79_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_79_2_pl : PLift (scanGap2 case5_89 79 = true) := ⟨by decide +kernel⟩
theorem gap5_89_79_2 : scanGap2 case5_89 79 = true := gap5_89_79_2_pl.down

theorem gap5_89_79 : scanGap case5_89 79 = true := powers_split gap5_89_79_1 gap5_89_79_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_83_1_pl : PLift (scanGap1 case5_89 83 = true) := ⟨by decide +kernel⟩
theorem gap5_89_83_1 : scanGap1 case5_89 83 = true := gap5_89_83_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_83_2_pl : PLift (scanGap2 case5_89 83 = true) := ⟨by decide +kernel⟩
theorem gap5_89_83_2 : scanGap2 case5_89 83 = true := gap5_89_83_2_pl.down

theorem gap5_89_83 : scanGap case5_89 83 = true := powers_split gap5_89_83_1 gap5_89_83_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_115_1_pl : PLift (scanGap1 case5_89 115 = true) := ⟨by decide +kernel⟩
theorem gap5_89_115_1 : scanGap1 case5_89 115 = true := gap5_89_115_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_89_115_2_pl : PLift (scanGap2 case5_89 115 = true) := ⟨by decide +kernel⟩
theorem gap5_89_115_2 : scanGap2 case5_89 115 = true := gap5_89_115_2_pl.down

theorem gap5_89_115 : scanGap case5_89 115 = true := powers_split gap5_89_115_1 gap5_89_115_2

theorem scan5_89 : ScanOK case5_89 := ⟨boot5_89, fun z hz => by
  simp only [case5_89, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_89_2
  · exact gap5_89_7
  · exact gap5_89_11
  · exact gap5_89_22
  · exact gap5_89_26
  · exact gap5_89_34
  · exact gap5_89_38
  · exact gap5_89_67
  · exact gap5_89_71
  · exact gap5_89_79
  · exact gap5_89_83
  · exact gap5_89_115
⟩

set_option maxHeartbeats 40000000 in
private def seed5_97_pl : PLift (Seeded case5_97) := ⟨
  start (g:=119) (k:=541) (n:=29464) (last:=243)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 97, 135, 243]) (D:=[291, 405, 485, 873, 1215, 1455, 2619, 4365, 7857, 13095]) (by decide +kernel)⟩
theorem seed5_97 : Seeded case5_97 := seed5_97_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_97_1_pl : PLift (scanBoot1 case5_97 = true) := ⟨by decide +kernel⟩
theorem boot5_97_1 : scanBoot1 case5_97 = true := boot5_97_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_97_2_pl : PLift (scanBoot2 case5_97 = true) := ⟨by decide +kernel⟩
theorem boot5_97_2 : scanBoot2 case5_97 = true := boot5_97_2_pl.down

theorem boot5_97 : scanBoot case5_97 = true := powers_split boot5_97_1 boot5_97_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_2_1_pl : PLift (scanGap1 case5_97 2 = true) := ⟨by decide +kernel⟩
theorem gap5_97_2_1 : scanGap1 case5_97 2 = true := gap5_97_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_2_2_pl : PLift (scanGap2 case5_97 2 = true) := ⟨by decide +kernel⟩
theorem gap5_97_2_2 : scanGap2 case5_97 2 = true := gap5_97_2_2_pl.down

theorem gap5_97_2 : scanGap case5_97 2 = true := powers_split gap5_97_2_1 gap5_97_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_7_1_pl : PLift (scanGap1 case5_97 7 = true) := ⟨by decide +kernel⟩
theorem gap5_97_7_1 : scanGap1 case5_97 7 = true := gap5_97_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_7_2_pl : PLift (scanGap2 case5_97 7 = true) := ⟨by decide +kernel⟩
theorem gap5_97_7_2 : scanGap2 case5_97 7 = true := gap5_97_7_2_pl.down

theorem gap5_97_7 : scanGap case5_97 7 = true := powers_split gap5_97_7_1 gap5_97_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_11_1_pl : PLift (scanGap1 case5_97 11 = true) := ⟨by decide +kernel⟩
theorem gap5_97_11_1 : scanGap1 case5_97 11 = true := gap5_97_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_11_2_pl : PLift (scanGap2 case5_97 11 = true) := ⟨by decide +kernel⟩
theorem gap5_97_11_2 : scanGap2 case5_97 11 = true := gap5_97_11_2_pl.down

theorem gap5_97_11 : scanGap case5_97 11 = true := powers_split gap5_97_11_1 gap5_97_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_22_1_pl : PLift (scanGap1 case5_97 22 = true) := ⟨by decide +kernel⟩
theorem gap5_97_22_1 : scanGap1 case5_97 22 = true := gap5_97_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_22_2_pl : PLift (scanGap2 case5_97 22 = true) := ⟨by decide +kernel⟩
theorem gap5_97_22_2 : scanGap2 case5_97 22 = true := gap5_97_22_2_pl.down

theorem gap5_97_22 : scanGap case5_97 22 = true := powers_split gap5_97_22_1 gap5_97_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_26_1_pl : PLift (scanGap1 case5_97 26 = true) := ⟨by decide +kernel⟩
theorem gap5_97_26_1 : scanGap1 case5_97 26 = true := gap5_97_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_26_2_pl : PLift (scanGap2 case5_97 26 = true) := ⟨by decide +kernel⟩
theorem gap5_97_26_2 : scanGap2 case5_97 26 = true := gap5_97_26_2_pl.down

theorem gap5_97_26 : scanGap case5_97 26 = true := powers_split gap5_97_26_1 gap5_97_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_34_1_pl : PLift (scanGap1 case5_97 34 = true) := ⟨by decide +kernel⟩
theorem gap5_97_34_1 : scanGap1 case5_97 34 = true := gap5_97_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_34_2_pl : PLift (scanGap2 case5_97 34 = true) := ⟨by decide +kernel⟩
theorem gap5_97_34_2 : scanGap2 case5_97 34 = true := gap5_97_34_2_pl.down

theorem gap5_97_34 : scanGap case5_97 34 = true := powers_split gap5_97_34_1 gap5_97_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_38_1_pl : PLift (scanGap1 case5_97 38 = true) := ⟨by decide +kernel⟩
theorem gap5_97_38_1 : scanGap1 case5_97 38 = true := gap5_97_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_38_2_pl : PLift (scanGap2 case5_97 38 = true) := ⟨by decide +kernel⟩
theorem gap5_97_38_2 : scanGap2 case5_97 38 = true := gap5_97_38_2_pl.down

theorem gap5_97_38 : scanGap case5_97 38 = true := powers_split gap5_97_38_1 gap5_97_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_67_1_pl : PLift (scanGap1 case5_97 67 = true) := ⟨by decide +kernel⟩
theorem gap5_97_67_1 : scanGap1 case5_97 67 = true := gap5_97_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_67_2_pl : PLift (scanGap2 case5_97 67 = true) := ⟨by decide +kernel⟩
theorem gap5_97_67_2 : scanGap2 case5_97 67 = true := gap5_97_67_2_pl.down

theorem gap5_97_67 : scanGap case5_97 67 = true := powers_split gap5_97_67_1 gap5_97_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_71_1_pl : PLift (scanGap1 case5_97 71 = true) := ⟨by decide +kernel⟩
theorem gap5_97_71_1 : scanGap1 case5_97 71 = true := gap5_97_71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_71_2_pl : PLift (scanGap2 case5_97 71 = true) := ⟨by decide +kernel⟩
theorem gap5_97_71_2 : scanGap2 case5_97 71 = true := gap5_97_71_2_pl.down

theorem gap5_97_71 : scanGap case5_97 71 = true := powers_split gap5_97_71_1 gap5_97_71_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_79_1_pl : PLift (scanGap1 case5_97 79 = true) := ⟨by decide +kernel⟩
theorem gap5_97_79_1 : scanGap1 case5_97 79 = true := gap5_97_79_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_79_2_pl : PLift (scanGap2 case5_97 79 = true) := ⟨by decide +kernel⟩
theorem gap5_97_79_2 : scanGap2 case5_97 79 = true := gap5_97_79_2_pl.down

theorem gap5_97_79 : scanGap case5_97 79 = true := powers_split gap5_97_79_1 gap5_97_79_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_83_1_pl : PLift (scanGap1 case5_97 83 = true) := ⟨by decide +kernel⟩
theorem gap5_97_83_1 : scanGap1 case5_97 83 = true := gap5_97_83_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_83_2_pl : PLift (scanGap2 case5_97 83 = true) := ⟨by decide +kernel⟩
theorem gap5_97_83_2 : scanGap2 case5_97 83 = true := gap5_97_83_2_pl.down

theorem gap5_97_83 : scanGap case5_97 83 = true := powers_split gap5_97_83_1 gap5_97_83_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_119_1_pl : PLift (scanGap1 case5_97 119 = true) := ⟨by decide +kernel⟩
theorem gap5_97_119_1 : scanGap1 case5_97 119 = true := gap5_97_119_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_97_119_2_pl : PLift (scanGap2 case5_97 119 = true) := ⟨by decide +kernel⟩
theorem gap5_97_119_2 : scanGap2 case5_97 119 = true := gap5_97_119_2_pl.down

theorem gap5_97_119 : scanGap case5_97 119 = true := powers_split gap5_97_119_1 gap5_97_119_2

theorem scan5_97 : ScanOK case5_97 := ⟨boot5_97, fun z hz => by
  simp only [case5_97, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_97_2
  · exact gap5_97_7
  · exact gap5_97_11
  · exact gap5_97_22
  · exact gap5_97_26
  · exact gap5_97_34
  · exact gap5_97_38
  · exact gap5_97_67
  · exact gap5_97_71
  · exact gap5_97_79
  · exact gap5_97_83
  · exact gap5_97_119
⟩

set_option maxHeartbeats 40000000 in
private def seed5_101_pl : PLift (Seeded case5_101) := ⟨
  start (g:=103) (k:=561) (n:=30679) (last:=243)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 101, 135, 243]) (D:=[303, 405, 505, 909, 1215, 1515, 2727, 4545, 8181, 13635]) (by decide +kernel)⟩
theorem seed5_101 : Seeded case5_101 := seed5_101_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_101_1_pl : PLift (scanBoot1 case5_101 = true) := ⟨by decide +kernel⟩
theorem boot5_101_1 : scanBoot1 case5_101 = true := boot5_101_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_101_2_pl : PLift (scanBoot2 case5_101 = true) := ⟨by decide +kernel⟩
theorem boot5_101_2 : scanBoot2 case5_101 = true := boot5_101_2_pl.down

theorem boot5_101 : scanBoot case5_101 = true := powers_split boot5_101_1 boot5_101_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_2_1_pl : PLift (scanGap1 case5_101 2 = true) := ⟨by decide +kernel⟩
theorem gap5_101_2_1 : scanGap1 case5_101 2 = true := gap5_101_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_2_2_pl : PLift (scanGap2 case5_101 2 = true) := ⟨by decide +kernel⟩
theorem gap5_101_2_2 : scanGap2 case5_101 2 = true := gap5_101_2_2_pl.down

theorem gap5_101_2 : scanGap case5_101 2 = true := powers_split gap5_101_2_1 gap5_101_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_7_1_pl : PLift (scanGap1 case5_101 7 = true) := ⟨by decide +kernel⟩
theorem gap5_101_7_1 : scanGap1 case5_101 7 = true := gap5_101_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_7_2_pl : PLift (scanGap2 case5_101 7 = true) := ⟨by decide +kernel⟩
theorem gap5_101_7_2 : scanGap2 case5_101 7 = true := gap5_101_7_2_pl.down

theorem gap5_101_7 : scanGap case5_101 7 = true := powers_split gap5_101_7_1 gap5_101_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_11_1_pl : PLift (scanGap1 case5_101 11 = true) := ⟨by decide +kernel⟩
theorem gap5_101_11_1 : scanGap1 case5_101 11 = true := gap5_101_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_11_2_pl : PLift (scanGap2 case5_101 11 = true) := ⟨by decide +kernel⟩
theorem gap5_101_11_2 : scanGap2 case5_101 11 = true := gap5_101_11_2_pl.down

theorem gap5_101_11 : scanGap case5_101 11 = true := powers_split gap5_101_11_1 gap5_101_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_22_1_pl : PLift (scanGap1 case5_101 22 = true) := ⟨by decide +kernel⟩
theorem gap5_101_22_1 : scanGap1 case5_101 22 = true := gap5_101_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_22_2_pl : PLift (scanGap2 case5_101 22 = true) := ⟨by decide +kernel⟩
theorem gap5_101_22_2 : scanGap2 case5_101 22 = true := gap5_101_22_2_pl.down

theorem gap5_101_22 : scanGap case5_101 22 = true := powers_split gap5_101_22_1 gap5_101_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_26_1_pl : PLift (scanGap1 case5_101 26 = true) := ⟨by decide +kernel⟩
theorem gap5_101_26_1 : scanGap1 case5_101 26 = true := gap5_101_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_26_2_pl : PLift (scanGap2 case5_101 26 = true) := ⟨by decide +kernel⟩
theorem gap5_101_26_2 : scanGap2 case5_101 26 = true := gap5_101_26_2_pl.down

theorem gap5_101_26 : scanGap case5_101 26 = true := powers_split gap5_101_26_1 gap5_101_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_34_1_pl : PLift (scanGap1 case5_101 34 = true) := ⟨by decide +kernel⟩
theorem gap5_101_34_1 : scanGap1 case5_101 34 = true := gap5_101_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_34_2_pl : PLift (scanGap2 case5_101 34 = true) := ⟨by decide +kernel⟩
theorem gap5_101_34_2 : scanGap2 case5_101 34 = true := gap5_101_34_2_pl.down

theorem gap5_101_34 : scanGap case5_101 34 = true := powers_split gap5_101_34_1 gap5_101_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_38_1_pl : PLift (scanGap1 case5_101 38 = true) := ⟨by decide +kernel⟩
theorem gap5_101_38_1 : scanGap1 case5_101 38 = true := gap5_101_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_38_2_pl : PLift (scanGap2 case5_101 38 = true) := ⟨by decide +kernel⟩
theorem gap5_101_38_2 : scanGap2 case5_101 38 = true := gap5_101_38_2_pl.down

theorem gap5_101_38 : scanGap case5_101 38 = true := powers_split gap5_101_38_1 gap5_101_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_67_1_pl : PLift (scanGap1 case5_101 67 = true) := ⟨by decide +kernel⟩
theorem gap5_101_67_1 : scanGap1 case5_101 67 = true := gap5_101_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_67_2_pl : PLift (scanGap2 case5_101 67 = true) := ⟨by decide +kernel⟩
theorem gap5_101_67_2 : scanGap2 case5_101 67 = true := gap5_101_67_2_pl.down

theorem gap5_101_67 : scanGap case5_101 67 = true := powers_split gap5_101_67_1 gap5_101_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_71_1_pl : PLift (scanGap1 case5_101 71 = true) := ⟨by decide +kernel⟩
theorem gap5_101_71_1 : scanGap1 case5_101 71 = true := gap5_101_71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_71_2_pl : PLift (scanGap2 case5_101 71 = true) := ⟨by decide +kernel⟩
theorem gap5_101_71_2 : scanGap2 case5_101 71 = true := gap5_101_71_2_pl.down

theorem gap5_101_71 : scanGap case5_101 71 = true := powers_split gap5_101_71_1 gap5_101_71_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_79_1_pl : PLift (scanGap1 case5_101 79 = true) := ⟨by decide +kernel⟩
theorem gap5_101_79_1 : scanGap1 case5_101 79 = true := gap5_101_79_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_79_2_pl : PLift (scanGap2 case5_101 79 = true) := ⟨by decide +kernel⟩
theorem gap5_101_79_2 : scanGap2 case5_101 79 = true := gap5_101_79_2_pl.down

theorem gap5_101_79 : scanGap case5_101 79 = true := powers_split gap5_101_79_1 gap5_101_79_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_83_1_pl : PLift (scanGap1 case5_101 83 = true) := ⟨by decide +kernel⟩
theorem gap5_101_83_1 : scanGap1 case5_101 83 = true := gap5_101_83_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_83_2_pl : PLift (scanGap2 case5_101 83 = true) := ⟨by decide +kernel⟩
theorem gap5_101_83_2 : scanGap2 case5_101 83 = true := gap5_101_83_2_pl.down

theorem gap5_101_83 : scanGap case5_101 83 = true := powers_split gap5_101_83_1 gap5_101_83_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_103_1_pl : PLift (scanGap1 case5_101 103 = true) := ⟨by decide +kernel⟩
theorem gap5_101_103_1 : scanGap1 case5_101 103 = true := gap5_101_103_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_101_103_2_pl : PLift (scanGap2 case5_101 103 = true) := ⟨by decide +kernel⟩
theorem gap5_101_103_2 : scanGap2 case5_101 103 = true := gap5_101_103_2_pl.down

theorem gap5_101_103 : scanGap case5_101 103 = true := powers_split gap5_101_103_1 gap5_101_103_2

theorem scan5_101 : ScanOK case5_101 := ⟨boot5_101, fun z hz => by
  simp only [case5_101, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_101_2
  · exact gap5_101_7
  · exact gap5_101_11
  · exact gap5_101_22
  · exact gap5_101_26
  · exact gap5_101_34
  · exact gap5_101_38
  · exact gap5_101_67
  · exact gap5_101_71
  · exact gap5_101_79
  · exact gap5_101_83
  · exact gap5_101_103
⟩

set_option maxHeartbeats 40000000 in
private def seed5_103_pl : PLift (Seeded case5_103) := ⟨
  start (g:=218) (k:=757) (n:=31287) (last:=309)
    (L:=[1, 3, 5, 9, 15, 27, 45, 81, 103, 135, 243, 309]) (D:=[405, 515, 927, 1215, 1545, 2781, 4635, 8343, 13905]) (by decide +kernel)⟩
theorem seed5_103 : Seeded case5_103 := seed5_103_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_103_1_pl : PLift (scanBoot1 case5_103 = true) := ⟨by decide +kernel⟩
theorem boot5_103_1 : scanBoot1 case5_103 = true := boot5_103_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def boot5_103_2_pl : PLift (scanBoot2 case5_103 = true) := ⟨by decide +kernel⟩
theorem boot5_103_2 : scanBoot2 case5_103 = true := boot5_103_2_pl.down

theorem boot5_103 : scanBoot case5_103 = true := powers_split boot5_103_1 boot5_103_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_2_1_pl : PLift (scanGap1 case5_103 2 = true) := ⟨by decide +kernel⟩
theorem gap5_103_2_1 : scanGap1 case5_103 2 = true := gap5_103_2_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_2_2_pl : PLift (scanGap2 case5_103 2 = true) := ⟨by decide +kernel⟩
theorem gap5_103_2_2 : scanGap2 case5_103 2 = true := gap5_103_2_2_pl.down

theorem gap5_103_2 : scanGap case5_103 2 = true := powers_split gap5_103_2_1 gap5_103_2_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_7_1_pl : PLift (scanGap1 case5_103 7 = true) := ⟨by decide +kernel⟩
theorem gap5_103_7_1 : scanGap1 case5_103 7 = true := gap5_103_7_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_7_2_pl : PLift (scanGap2 case5_103 7 = true) := ⟨by decide +kernel⟩
theorem gap5_103_7_2 : scanGap2 case5_103 7 = true := gap5_103_7_2_pl.down

theorem gap5_103_7 : scanGap case5_103 7 = true := powers_split gap5_103_7_1 gap5_103_7_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_11_1_pl : PLift (scanGap1 case5_103 11 = true) := ⟨by decide +kernel⟩
theorem gap5_103_11_1 : scanGap1 case5_103 11 = true := gap5_103_11_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_11_2_pl : PLift (scanGap2 case5_103 11 = true) := ⟨by decide +kernel⟩
theorem gap5_103_11_2 : scanGap2 case5_103 11 = true := gap5_103_11_2_pl.down

theorem gap5_103_11 : scanGap case5_103 11 = true := powers_split gap5_103_11_1 gap5_103_11_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_22_1_pl : PLift (scanGap1 case5_103 22 = true) := ⟨by decide +kernel⟩
theorem gap5_103_22_1 : scanGap1 case5_103 22 = true := gap5_103_22_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_22_2_pl : PLift (scanGap2 case5_103 22 = true) := ⟨by decide +kernel⟩
theorem gap5_103_22_2 : scanGap2 case5_103 22 = true := gap5_103_22_2_pl.down

theorem gap5_103_22 : scanGap case5_103 22 = true := powers_split gap5_103_22_1 gap5_103_22_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_26_1_pl : PLift (scanGap1 case5_103 26 = true) := ⟨by decide +kernel⟩
theorem gap5_103_26_1 : scanGap1 case5_103 26 = true := gap5_103_26_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_26_2_pl : PLift (scanGap2 case5_103 26 = true) := ⟨by decide +kernel⟩
theorem gap5_103_26_2 : scanGap2 case5_103 26 = true := gap5_103_26_2_pl.down

theorem gap5_103_26 : scanGap case5_103 26 = true := powers_split gap5_103_26_1 gap5_103_26_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_34_1_pl : PLift (scanGap1 case5_103 34 = true) := ⟨by decide +kernel⟩
theorem gap5_103_34_1 : scanGap1 case5_103 34 = true := gap5_103_34_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_34_2_pl : PLift (scanGap2 case5_103 34 = true) := ⟨by decide +kernel⟩
theorem gap5_103_34_2 : scanGap2 case5_103 34 = true := gap5_103_34_2_pl.down

theorem gap5_103_34 : scanGap case5_103 34 = true := powers_split gap5_103_34_1 gap5_103_34_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_38_1_pl : PLift (scanGap1 case5_103 38 = true) := ⟨by decide +kernel⟩
theorem gap5_103_38_1 : scanGap1 case5_103 38 = true := gap5_103_38_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_38_2_pl : PLift (scanGap2 case5_103 38 = true) := ⟨by decide +kernel⟩
theorem gap5_103_38_2 : scanGap2 case5_103 38 = true := gap5_103_38_2_pl.down

theorem gap5_103_38 : scanGap case5_103 38 = true := powers_split gap5_103_38_1 gap5_103_38_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_67_1_pl : PLift (scanGap1 case5_103 67 = true) := ⟨by decide +kernel⟩
theorem gap5_103_67_1 : scanGap1 case5_103 67 = true := gap5_103_67_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_67_2_pl : PLift (scanGap2 case5_103 67 = true) := ⟨by decide +kernel⟩
theorem gap5_103_67_2 : scanGap2 case5_103 67 = true := gap5_103_67_2_pl.down

theorem gap5_103_67 : scanGap case5_103 67 = true := powers_split gap5_103_67_1 gap5_103_67_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_71_1_pl : PLift (scanGap1 case5_103 71 = true) := ⟨by decide +kernel⟩
theorem gap5_103_71_1 : scanGap1 case5_103 71 = true := gap5_103_71_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_71_2_pl : PLift (scanGap2 case5_103 71 = true) := ⟨by decide +kernel⟩
theorem gap5_103_71_2 : scanGap2 case5_103 71 = true := gap5_103_71_2_pl.down

theorem gap5_103_71 : scanGap case5_103 71 = true := powers_split gap5_103_71_1 gap5_103_71_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_79_1_pl : PLift (scanGap1 case5_103 79 = true) := ⟨by decide +kernel⟩
theorem gap5_103_79_1 : scanGap1 case5_103 79 = true := gap5_103_79_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_79_2_pl : PLift (scanGap2 case5_103 79 = true) := ⟨by decide +kernel⟩
theorem gap5_103_79_2 : scanGap2 case5_103 79 = true := gap5_103_79_2_pl.down

theorem gap5_103_79 : scanGap case5_103 79 = true := powers_split gap5_103_79_1 gap5_103_79_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_83_1_pl : PLift (scanGap1 case5_103 83 = true) := ⟨by decide +kernel⟩
theorem gap5_103_83_1 : scanGap1 case5_103 83 = true := gap5_103_83_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_83_2_pl : PLift (scanGap2 case5_103 83 = true) := ⟨by decide +kernel⟩
theorem gap5_103_83_2 : scanGap2 case5_103 83 = true := gap5_103_83_2_pl.down

theorem gap5_103_83 : scanGap case5_103 83 = true := powers_split gap5_103_83_1 gap5_103_83_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_206_1_pl : PLift (scanGap1 case5_103 206 = true) := ⟨by decide +kernel⟩
theorem gap5_103_206_1 : scanGap1 case5_103 206 = true := gap5_103_206_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_206_2_pl : PLift (scanGap2 case5_103 206 = true) := ⟨by decide +kernel⟩
theorem gap5_103_206_2 : scanGap2 case5_103 206 = true := gap5_103_206_2_pl.down

theorem gap5_103_206 : scanGap case5_103 206 = true := powers_split gap5_103_206_1 gap5_103_206_2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_218_1_pl : PLift (scanGap1 case5_103 218 = true) := ⟨by decide +kernel⟩
theorem gap5_103_218_1 : scanGap1 case5_103 218 = true := gap5_103_218_1_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def gap5_103_218_2_pl : PLift (scanGap2 case5_103 218 = true) := ⟨by decide +kernel⟩
theorem gap5_103_218_2 : scanGap2 case5_103 218 = true := gap5_103_218_2_pl.down

theorem gap5_103_218 : scanGap case5_103 218 = true := powers_split gap5_103_218_1 gap5_103_218_2

theorem scan5_103 : ScanOK case5_103 := ⟨boot5_103, fun z hz => by
  simp only [case5_103, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap5_103_2
  · exact gap5_103_7
  · exact gap5_103_11
  · exact gap5_103_22
  · exact gap5_103_26
  · exact gap5_103_34
  · exact gap5_103_38
  · exact gap5_103_67
  · exact gap5_103_71
  · exact gap5_103_79
  · exact gap5_103_83
  · exact gap5_103_206
  · exact gap5_103_218
⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem verified : ∀ C ∈ casesList, Seeded C ∧ ScanOK C := by
  simp only [casesList, List.forall_mem_cons]
  exact ⟨⟨seed5_29, scan5_29⟩, ⟨⟨seed5_31, scan5_31⟩, ⟨⟨seed5_37, scan5_37⟩, ⟨⟨seed5_41, scan5_41⟩, ⟨⟨seed5_43, scan5_43⟩, ⟨⟨seed5_47, scan5_47⟩, ⟨⟨seed5_53, scan5_53⟩, ⟨⟨seed5_59, scan5_59⟩, ⟨⟨seed5_61, scan5_61⟩, ⟨⟨seed5_67, scan5_67⟩, ⟨⟨seed5_71, scan5_71⟩, ⟨⟨seed5_73, scan5_73⟩, ⟨⟨seed5_79, scan5_79⟩, ⟨⟨seed5_83, scan5_83⟩, ⟨⟨seed5_89, scan5_89⟩, ⟨⟨seed5_97, scan5_97⟩, ⟨⟨seed5_101, scan5_101⟩, ⟨⟨seed5_103, scan5_103⟩, by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem filtered {n : ℕ} (ha : n.Abundant)
    (h : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = (∑ d ∈ n.divisors,d) - 2*n) :
    let E : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2*(n:ℤ)
    ∃ T ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ T, (d : ℤ)) = E := by
  obtain ⟨T,sub,s⟩ := h
  have ab := Nat.abundant_iff_sum_divisors.mp ha
  have val : (∑ d ∈ T, (d:ℤ)) = (ArithmeticFunction.sigma 1 n:ℤ) - 2*(n:ℤ) := by
    rw [ArithmeticFunction.sigma_one_apply,← Nat.cast_sum,s,Nat.cast_sub ab.le]
    push_cast
    rfl
  refine ⟨T,?_,val⟩
  intro d hd
  refine mem_filter.mpr ⟨sub hd,?_⟩
  rw [← val]
  exact single_le_sum (fun x _ => Int.natCast_nonneg x) hd

end OMA.ThreeHighSingleChild3

theorem omaChildProof3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro b q h3eq h5b hn7b hn11b hn13b hn17b hn19b hn23b hb hq _hq3 _cop largest _n bound odd abundant primitive _three many _E _P _R _G _gap _dvd _pos _cover
  have card : 4 < (b*q).primeFactors.card := lt_of_not_ge (fun h => many (Or.inl h))
  exact OMA.ThreeHighSingleChild3.filtered abundant (OMA.ThreeHighSingleChild3.represent OMA.ThreeHighSingleChild3.verified
    b q hb hq largest h3eq h5b hn7b hn11b hn13b hn17b hn19b hn23b bound odd abundant primitive card)

end

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
