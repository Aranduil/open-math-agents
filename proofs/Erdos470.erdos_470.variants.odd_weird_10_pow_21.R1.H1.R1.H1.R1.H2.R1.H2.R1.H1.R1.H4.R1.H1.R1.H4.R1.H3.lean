import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3: v_3=5, 5∤b, 7∤b, 11∣b
-- Adapted under Apache-2.0 from merged upstream proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3
-- Credit: @para1lel
-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean

/- The sorted prime estimates adapt AndrewRegnier's PR #15985 and the
   high-valuation and repeated-maximum branches of this problem. Deficiency
   at n/3 bounds the excess by n/4. For each possible first pair p,q after
   3, lift a quarter interval of subset sums from 243*p*q, retaining a fixed
   finite set of gaps. For prefixes m below 220000000000, check a lower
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



def bootFrac (num den capB L : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | i + 1, b, m, s =>
    (Nat.ble capB m || Nat.ble (2 * m) s) ||
    ((Nat.ble (den * s + 2 * L * num) (den * 2 * m) || Nat.ble (num * ceiling m (s / (2 * m - s) + 1 + 1) L) (den * m)) &&
     testRange b (min (capB / m + 1) (ceiling m (s / (2 * m - s) + 1 + 1) L)) fun t =>
       !(rough t) || powers t capB m s (bootFrac num den capB L i (t + 2)))

def bootFracStep (num den capB L i m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || powers t capB m s (bootFrac num den capB L i (t + 2))

theorem powLoop_split {p cap k m s s₀ : ℕ} {f : ℕ → ℕ → Bool}
    (h1 : (Nat.ble cap (m * p) || f (m * p) (s * p + s₀)) = true)
    (h2 : powLoop p cap f k (m * p) (s * p + s₀) s₀ = true) :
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

theorem bootFrac_from_testOdd {num den capB L i b m s count start : ℕ}
    (hpre : (Nat.ble (den * s + 2 * L * num) (den * 2 * m) || Nat.ble (num * ceiling m (s / (2 * m - s) + 1 + 1) L) (den * m)) = true)
    (hst : (if Nat.beq (b % 2) 1 then b else b + 1) = start)
    (hcnt : ((min (capB / m + 1) (ceiling m (s / (2 * m - s) + 1 + 1) L) - start + 1) / 2) = count)
    (hodd : testOdd (bootFracStep num den capB L i m s) count start = true) :
    bootFrac num den capB L (i + 1) b m s = true := by
  have hr : testRange b (min (capB / m + 1) (ceiling m (s / (2 * m - s) + 1 + 1) L))
      (fun t => !(rough t) || powers t capB m s (bootFrac num den capB L i (t + 2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold bootFrac; rw [hpre, hr]; simp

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



def divs315 : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]
def divs315p : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

def ok315 (a : ℕ) : Bool :=
  decide (a ≤ 624 ∧ a ≠ 2 ∧ a ≠ 307 ∧ (a < 310 ∨ 314 < a) ∧ a ≠ 317 ∧ a ≠ 622)

def ok315p (a : ℕ) : Bool :=
  decide (a ≤ 309 ∧ a ≠ 2 ∧ a ≠ 307)

private def choices32 : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices32 L; bits ||| (bits <<< d)

private def possible32 (L : List ℕ) (z : ℕ) := (choices32 L).testBit z

private theorem possible32_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible32 L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible32, choices32, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible32, choices32, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def ok315_pl : PLift (divs315.Nodup ∧ (∀ d ∈ divs315, d ∣ 315) ∧
    (List.range 625).all (fun z => !ok315 z || possible32 divs315 z) = true) := ⟨by decide +kernel⟩

private def ok315p_pl : PLift (divs315p.Nodup ∧ (∀ d ∈ divs315p, d ∣ 315 ∧ d < 315) ∧
    (List.range 310).all (fun z => !ok315p z || possible32 divs315p z) = true) := ⟨by decide +kernel⟩

theorem ok315_sound {a : ℕ} (h : ok315 a = true) :
    ∃ T ⊆ (315 : ℕ).divisors, ∑ x ∈ T, x = a := by
  obtain ⟨hn, hd, hall⟩ := ok315_pl.down
  have ha_le : a ≤ 624 := by unfold ok315 at h; simp only [decide_eq_true_eq] at h; exact h.1
  have h0 := List.all_eq_true.mp hall a (List.mem_range.mpr (by omega))
  simp only [h, Bool.not_true, Bool.false_or] at h0
  obtain ⟨T, hT, eT⟩ := possible32_sound hn h0
  exact ⟨T, fun x hx => Nat.mem_divisors.mpr ⟨hd x (List.mem_toFinset.mp (hT hx)), by decide⟩, eT⟩

theorem ok315p_sound {a : ℕ} (h : ok315p a = true) :
    ∃ T ⊆ (315 : ℕ).properDivisors, ∑ x ∈ T, x = a := by
  obtain ⟨hn, hd, hall⟩ := ok315p_pl.down
  have ha_le : a ≤ 309 := by unfold ok315p at h; simp only [decide_eq_true_eq] at h; exact h.1
  have h0 := List.all_eq_true.mp hall a (List.mem_range.mpr (by omega))
  simp only [h, Bool.not_true, Bool.false_or] at h0
  obtain ⟨T, hT, eT⟩ := possible32_sound hn h0
  exact ⟨T, fun x hx => Nat.mem_properDivisors.mpr (hd x (List.mem_toFinset.mp (hT hx))), eT⟩

theorem bootFrac_bound {num den capB L b m s i : ℕ} (ok : bootFrac num den capB L i b m s = true) (df : s < 2 * m) (h : m < capB) :
    den * s + 2 * L * num ≤ den * 2 * m ∨ num * ceiling m (s / (2 * m - s) + 1 + 1) L ≤ den * m := by
  cases i with
  | zero => simp [bootFrac] at ok
  | succ i =>
    simp only [bootFrac, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact (ok.resolve_left (by omega)).1

theorem bootFrac_extend {num den capB L b m s i t e : ℕ} (ok : bootFrac num den capB L i b m s = true) (df : s < 2 * m)
    (h : m < capB) (mp : 0 < m) (tlo : b ≤ t) (prime : t.Prime) (ep : 0 < e) (tp : 7 < t)
    (hcap_le : capB ≤ 10^21) (cup : t < ceiling m (s / (2 * m - s) + 1 + 1) L) (le : m * t ^ e < capB) :
    bootFrac num den capB L (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  cases i with
  | zero => simp [bootFrac] at ok
  | succ i =>
    simp only [bootFrac, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    have ub : t ≤ capB / m := (Nat.le_div_iff_mul_le mp).mpr (by
      rw [mul_comm]; exact (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' t)).trans le.le)
    have v := range_sound (ok.resolve_left (by omega)).2 (prime.odd_of_ne_two (by omega)) tlo (by omega)
    simp only [Bool.or_eq_true] at v
    have nt : ¬(!rough t) = true := by rw [rough_sound prime tp]; decide
    exact powers_sound (by omega) ep mp hcap_le le (v.resolve_left nt)

theorem widthFrac {num den capB L m s t e b i : ℕ} {xs : Coordinates}
    (hnum_pos : 0 < num) (hden_pos : 0 < den) (hcap : num * 10^21 ≤ den * capB * capB)
    (ok : m < capB → bootFrac num den capB L i b m s = true) (df : s < 2 * m)
    (fit : TailFits b ((t, e) :: xs)) (len : xs.length + 1 ≤ L) (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) : num * t ≤ den * m := by
  have tp := fit.2.2.1.pos
  have minpow := power_min fit
  have slope' := next_bound fit df ab
  by_contra! bad
  have h : m < capB := by
    by_contra! big
    have t1 := (Nat.le_self_pow (by omega : xs.length + 1 ≠ 0) t).trans minpow
    have h1 : den * capB ≤ num * number ((t, e) :: xs) := by
      have hdm : den * capB ≤ den * m := Nat.mul_le_mul_left den big
      have hnt : num * t ≤ num * number ((t, e) :: xs) := Nat.mul_le_mul_left num t1
      omega
    have h2 : (den * capB) * capB ≤ (num * number ((t, e) :: xs)) * m := Nat.mul_le_mul h1 big
    have h3 : (num * number ((t, e) :: xs)) * m = num * (m * number ((t, e) :: xs)) := by ring
    have h4 : num * (m * number ((t, e) :: xs)) < num * 10^21 := Nat.mul_lt_mul_of_pos_left nlt hnum_pos
    omega
  rcases bootFrac_bound (ok h) df h with bound | hceil
  · have d : 2 * L * num ≤ den * (2 * m - s) := by
      have h1 : den * (2 * m - s) + den * s = den * (2 * m) := by rw [← Nat.mul_add, Nat.sub_add_cancel df.le]
      have h2 : den * 2 * m = den * (2 * m) := by ring
      omega
    have hdt : 2 * L * num * t ≤ den * (2 * m - s) * t := Nat.mul_le_mul_right t d
    have hslope_den : den * (2 * m - s) * t < den * (2 * m * (xs.length + 1)) := by
      have h1 : den * (2 * m - s) * t = den * ((2 * m - s) * t) := by ring
      rw [h1]; exact Nat.mul_lt_mul_of_pos_left slope' hden_pos
    have hlen_m : den * (2 * m * (xs.length + 1)) ≤ den * (2 * m * L) :=
      Nat.mul_le_mul_left den (Nat.mul_le_mul_left (2 * m) len)
    have hbad_L : 2 * L * (den * m) < 2 * L * (num * t) := by
      have hLpos : 0 < 2 * L := by omega
      exact Nat.mul_lt_mul_of_pos_left bad hLpos
    have eq1 : 2 * L * (den * m) = den * (2 * m * L) := by ring
    have eq2 : 2 * L * (num * t) = 2 * L * num * t := by ring
    omega
  · have powLim := (Nat.mul_le_mul_left _ minpow).trans_lt nlt
    have cup := ceiling_bound len tp powLim (single_upper fit ab df rfl).1
    have hmt : num * t ≤ num * ceiling m (s / (2 * m - s) + 1 + 1) L := Nat.mul_le_mul_left num cup.le
    omega

theorem cofactor_facts_315 {n : ℕ} (_hn : n < 10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : n.factorization 3 = 2) {xs : Coordinates}
    (coords : primeCoordinates n = (3, n.factorization 3) :: (5, 1) :: (7, 1) :: xs) :
    n = 315 * number xs ∧
    (∑ d ∈ n.divisors, d) = 624 * divisorSum xs ∧
    4 * ((∑ d ∈ n.divisors, d) - 2 * n) ≤ n := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  rw [coords, he3] at valid
  have valid5 : PrimeCoordinates ((5, 1) :: (7, 1) :: xs) :=
    ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp valid.2).2⟩
  have validPrev3 : PrimeCoordinates ((3, 1) :: (5, 1) :: (7, 1) :: xs) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.prime_three
      · exact valid5.1 x hx
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp valid.2).1 y hy, valid5.2⟩
  have nEq : n = 315 * number xs := by
    have h := primeCoordinates_prod (n := n) ha.pos.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, he3, number_cons, number_cons, number_cons] at h
    dsimp only at h
    linarith [show 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * number xs)) = 315 * number xs by ring]
  have sigmaEq : (∑ d ∈ n.divisors, d) = 624 * divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 2 * (powerSum 5 1 * (powerSum 7 1 * divisorSum xs)) =
      ∑ d ∈ (3^2 * (5^1 * (7^1 * number xs))).divisors, d at h
    have hn' : 3^2 * (5^1 * (7^1 * number xs)) = n := by rw [nEq]; ring
    rw [hn', show powerSum 3 2 = 13 by decide, show powerSum 5 1 = 6 by decide, show powerSum 7 1 = 8 by decide] at h
    linarith [show 13 * (6 * (8 * divisorSum xs)) = 624 * divisorSum xs by ring]
  let M := number ((5, 1) :: (7, 1) :: xs)
  let S := divisorSum ((5, 1) :: (7, 1) :: xs)
  have hM_eq : M = 35 * number xs := by dsimp [M, number_cons]; ring
  have hS_eq : S = 48 * divisorSum xs := by
    simp only [S, divisorSum, List.map_cons, List.prod_cons, show powerSum 5 1 = 6 by decide, show powerSum 7 1 = 8 by decide]; ring
  have hM_pos : 0 < M := number_pos valid5.1
  let d3 := number ((3, 1) :: (5, 1) :: (7, 1) :: xs)
  have hd3_eq : n = 3 * d3 := by rw [nEq]; dsimp [d3, number_cons]; ring
  have prop3 : d3 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hd3_eq]
    exact ⟨dvd_mul_left d3 3, by have : 0 < d3 := number_pos validPrev3.1; omega⟩
  have def3 := (deficient_iff_divisorSum_lt validPrev3).mp (hprim d3 prop3)
  change powerSum 3 1 * S < 2 * (3^1 * M) at def3
  rw [show powerSum 3 1 = 4 by decide, pow_one] at def3
  have hM_n : n = 9 * M := by rw [nEq, hM_eq]; ring
  have hsig_S : (∑ d ∈ n.divisors, d) = 13 * S := by rw [sigmaEq, hS_eq]; ring
  refine ⟨nEq, sigmaEq, ?_⟩
  rw [hsig_S, hM_n]; omega


def okTR (t r z : ℕ) : Bool :=
  [0, 1, 3, 4, 5, 6, 7, 8, 9].any fun d =>
    decide (d * r ≤ z) &&
      let y := z - d * r
      let q := y / t
      let rem := y % t
      (ok315 q && ok315 rem) || (decide (1 ≤ q) && ok315 (q - 1) && ok315 (rem + t))

def badTR (t r z : ℕ) : Bool :=
  decide (z < 3 * t + 9 * r) && !(okTR t r z)

def repTrp (z t r p : ℕ) : Bool :=
  [1, 3, 4, 5, 6, 7, 8, 9].any fun c =>
    decide (c * p ≤ z) &&
      let rem := z - c * p
      ok315 rem || (decide (t ≤ rem) && ok315 (rem - t)) ||
      (decide (r ≤ rem) && ok315 (rem - r)) || (decide (t + r ≤ rem) && ok315 (rem - t - r))

def walkGcdRep (z t0 r0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k + 1, minRem, q, m, s =>
    Nat.ble (10^21) m || Nat.ble (2 * m) s || !(Nat.beq (z % Nat.gcd s (2 * m)) 0) ||
    (let d := 2 * m - s
     let a := s / d + 1
     let lo := max q a
     let cand := (s - z) / d
     (Nat.blt 1 minRem || !(Nat.beq ((s - z) % d) 0) || Nat.blt cand q ||
      Nat.ble (10^21) (m * cand) || repTrp z t0 r0 cand ||
      !(Nat.beq (z % Nat.gcd (s * (cand + 1)) (2 * m * cand)) 0)) &&
     testRange lo (ceiling m (a + 1) (k + 1)) fun t =>
       !(rough t) || repTrp z t0 r0 t ||
       powers t ((10^21 - 1) / t + 1) m s (walkGcdRep z t0 r0 k (minRem - 1) (t + 2)))

def walkGcdStep (z t0 r0 k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || repTrp z t0 r0 t ||
  powers t ((10^21 - 1) / t + 1) m s (walkGcdRep z t0 r0 k (minRem - 1) (t + 2))

theorem walkGcd_from_testOdd {z t0 r0 k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s - z) % (2 * m - s)) 0) || Nat.blt ((s - z) / (2 * m - s)) q ||
      Nat.ble (10^21) (m * ((s - z) / (2 * m - s))) || repTrp z t0 r0 ((s - z) / (2 * m - s)) ||
      !(Nat.beq (z % Nat.gcd (s * ((s - z) / (2 * m - s) + 1)) (2 * m * ((s - z) / (2 * m - s)))) 0)) = true)
    (hst : (if Nat.beq ((max q (s / (2 * m - s) + 1)) % 2) 1 then max q (s / (2 * m - s) + 1) else max q (s / (2 * m - s) + 1) + 1) = start)
    (hcnt : ((ceiling m (s / (2 * m - s) + 1 + 1) (k + 1) - start + 1) / 2) = count)
    (hodd : testOdd (walkGcdStep z t0 r0 k minRem m s) count start = true) :
    walkGcdRep z t0 r0 (k + 1) minRem q m s = true := by
  have hr : testRange (max q (s / (2 * m - s) + 1)) (ceiling m (s / (2 * m - s) + 1 + 1) (k + 1))
      (fun t => !(rough t) || repTrp z t0 r0 t ||
        powers t ((10^21 - 1) / t + 1) m s (walkGcdRep z t0 r0 k (minRem - 1) (t + 2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold walkGcdRep; dsimp only; rw [hhead, hr]; simp

def testStep12 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, z => f z && testStep12 f k (z + 12)

theorem testStep12_split {f : ℕ → Bool} {a b s : ℕ}
    (h1 : testStep12 f a s = true) (h2 : testStep12 f b (s + 12 * a) = true) :
    testStep12 f (a + b) s = true := by
  induction a generalizing s with
  | zero => simpa [testStep12] using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, testStep12]
    rw [testStep12, Bool.and_eq_true] at h1
    rw [Bool.and_eq_true]
    exact ⟨h1.1, ih h1.2 (by simpa [show s + 12 + 12 * a = s + 12 * (a + 1) by omega] using h2)⟩

theorem testStep12_split_eq {f : ℕ → Bool} {a b c s s2 : ℕ}
    (hc : a + b = c) (hs : s + 12 * a = s2)
    (h1 : testStep12 f a s = true) (h2 : testStep12 f b s2 = true) :
    testStep12 f c s = true := by
  subst hc; subst hs; exact testStep12_split h1 h2

theorem testStep12_one {f : ℕ → Bool} {s : ℕ} (h : f s = true) :
    testStep12 f 1 s = true := by
  simp [testStep12, h]

theorem testStep12_sound {f : ℕ → Bool} {k s z : ℕ} (ok : testStep12 f k s = true)
    (hs : s % 12 = 6) (hz : z % 12 = 6) (lb : s ≤ z) (ub : z < s + 12 * k) : f z = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testStep12, Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le lb with rfl | hgt
    · exact ok.1
    · exact ih ok.2 (by omega) (by omega) (by omega)

def checkBadZ (t r z : ℕ) : Bool :=
  okTR t r z || powers t 1000000000000000000000 315 624 (fun m s => powers r 1000000000000000000000 m s (walkGcdRep z t r 5 2 (r + 2)))

def checkHiR (t r : ℕ) : Bool :=
  !(rough r) || testStep12 (checkBadZ t r) ((3 * t + 9 * r + 5) / 12) 6

def checkHiT (t hiR : ℕ) : Bool :=
  testRange (t + 2) hiR (checkHiR t)

theorem checkHiT_from_testOdd {t hiR count start : ℕ}
    (hst : (if Nat.beq ((t + 2) % 2) 1 then t + 2 else t + 2 + 1) = start)
    (hcnt : ((hiR - start + 1) / 2) = count)
    (hodd : testOdd (checkHiR t) count start = true) :
    checkHiT t hiR = true := by
  unfold checkHiT testRange; dsimp only; rw [hst, hcnt]; exact hodd

def testRangeAll (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => f x && testRangeAll f k (x + 1)

theorem testRangeAll_sound {f : ℕ → Bool} {k s x : ℕ} (ok : testRangeAll f k s = true)
    (lb : s ≤ x) (ub : x < s + k) : f x = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [testRangeAll, Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le lb with rfl | hgt
    · exact ok.1
    · exact ih ok.2 (by omega) (by omega)

def scanW_t373_r379_z690 (m s : ℕ) : Bool := powers 379 1000000000000000000000 m s (walkGcdRep 690 373 379 5 2 381)

theorem powerSum_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powerSum]; omega
  | succ e ih =>
    rw [powerSum_succ_mul, add_mul, one_mul, pow_succ]
    have h1 : p * powerSum p e * (p - 1) = p * (powerSum p e * (p - 1)) := by ring
    have h2 : p * (powerSum p e * (p - 1)) + p ≤ p * (p * p ^ e) := by
      have : powerSum p e * (p - 1) + 1 ≤ p * p ^ e := ih
      nlinarith
    have h3 : p * (p * p ^ e) = p * (p ^ e * p) := by ring
    omega

theorem powerSum_ratio_le {p k B : ℕ} (hB : 2 ≤ B) (hBp : B ≤ p) (hp : p.Prime) :
    powerSum p k * (B - 1) ≤ p ^ k * B := by
  have hlt := powerSum_mul_pred_lt hp.two_le k
  have hcross : (B - 1) * p ≤ B * (p - 1) := by
    have h1 : B * (p - 1) + B = B * p := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right B (by omega))
    have h2 : (B - 1) * p + p = B * p := by
      rw [Nat.mul_sub_right_distrib, one_mul]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left p (by omega))
    omega
  have hmul4 : powerSum p k * (B - 1) * p ≤ p ^ k * B * p :=
    calc powerSum p k * (B - 1) * p
        = powerSum p k * ((B - 1) * p) := by ring
      _ ≤ powerSum p k * (B * (p - 1)) := Nat.mul_le_mul_left _ hcross
      _ = B * (powerSum p k * (p - 1)) := by ring
      _ ≤ B * (p * p ^ k) := Nat.mul_le_mul_left B hlt.le
      _ = p ^ k * B * p := by ring
  exact Nat.le_of_mul_le_mul_right hmul4 hp.pos

theorem tailFits_mono {a b : ℕ} {xs : Coordinates} (hab : a ≤ b) (h : TailFits b xs) : TailFits a xs := by
  cases xs with
  | nil => trivial
  | cons x rest => exact ⟨hab.trans h.1, h.2⟩

theorem tail_ratio_bound {B : ℕ} (hB : 2 ≤ B) {xs : Coordinates} (fit : TailFits B xs) :
    divisorSum xs * (B - 1) ^ xs.length ≤ number xs * B ^ xs.length := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨hBq, _, hqp, _, _, tl⟩ := fit
    have hq2 : 2 ≤ q := hqp.two_le
    have hstep : powerSum q e * (B - 1) ≤ q ^ e * B := by
      have hlt := powerSum_mul_pred_lt hq2 e
      have hcross : (B - 1) * q ≤ B * (q - 1) := by
        have h1 : B * (q - 1) + B = B * q := by
          rw [Nat.mul_sub_left_distrib, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right B (by omega))
        have h2 : (B - 1) * q + q = B * q := by
          rw [Nat.mul_sub_right_distrib, one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left q (by omega))
        omega
      have hmul : powerSum q e * ((B - 1) * q) ≤ powerSum q e * (B * (q - 1)) := Nat.mul_le_mul_left _ hcross
      have hmul2 : powerSum q e * (B * (q - 1)) = B * (powerSum q e * (q - 1)) := by ring
      have hmul3 : B * (powerSum q e * (q - 1)) ≤ B * (q * q ^ e) := Nat.mul_le_mul_left B hlt.le
      have hmul4 : powerSum q e * (B - 1) * q ≤ q ^ e * B * q := by nlinarith
      exact Nat.le_of_mul_le_mul_right hmul4 (by omega)
    have htl := ih (tailFits_mono (by omega : B ≤ q + 2) tl)
    have hds : divisorSum ((q, e) :: xs) = powerSum q e * divisorSum xs := rfl
    rw [hds, number_cons, List.length_cons, pow_succ, pow_succ]
    calc powerSum q e * divisorSum xs * ((B - 1) ^ xs.length * (B - 1))
        = (powerSum q e * (B - 1)) * (divisorSum xs * (B - 1) ^ xs.length) := by ring
      _ ≤ (q ^ e * B) * (number xs * B ^ xs.length) := Nat.mul_le_mul hstep htl
      _ = q ^ e * number xs * (B ^ xs.length * B) := by ring

def CoversP (bad : ℕ → Bool) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → bad z = false → ∃ T ⊆ A, ∑ x ∈ T, x = z

def ScaledP (bad : ℕ → Bool) (m : ℕ) : Prop :=
  ∃ n : ℕ, 2 * m ≤ 3 * n ∧ CoversP bad m.properDivisors n

def ReserveP (bad : ℕ → Bool) (B p : ℕ) : Prop :=
  ∀ z : ℕ, 2 * B < 3 * z →
    ∃ v : ℕ, v ≤ z / p ∧ bad (z / p - v) = false ∧
      ∃ T ⊆ B.properDivisors, (∀ d ∈ T, ¬ p ∣ d) ∧ ∑ x ∈ T, x = z % p + v * p

private theorem liftP {bad : ℕ → Bool} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : ScaledP bad A) (hp : p.Prime) (reserve : ReserveP bad B p) : ScaledP bad (A * p) := by
  obtain ⟨n, le, hc⟩ := sc
  have pp := hp.pos
  refine ⟨n * p, by rw [← mul_assoc 2, ← mul_assoc 3]; exact Nat.mul_le_mul_right _ le, ?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A * p).properDivisors := by
    intro d hd
    obtain ⟨a, b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..), b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T, hT, eT⟩ := hc z hz ok
    exact ⟨T, hT.trans sub, eT⟩
  have lb := Nat.le_of_dvd np dv
  obtain ⟨v, vb, out, T, hT, rsv, eT⟩ := reserve z (by omega)
  have yu : z / p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z / p - v
  obtain ⟨U, hU, eU⟩ := hc y (by unfold y; omega) out
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p), union_subset ?_ ?_, ?_⟩
  · intro d hd
    obtain ⟨dd, dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv, dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dve, lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p, Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul, eU, add_assoc, ← add_mul, show v + y = z / p by unfold y; omega, mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem lift_powersP {bad : ℕ → Bool} {A B p : ℕ} (dv : B ∣ A) (np : 0 < A)
    (sc : ScaledP bad A) (hp : p.Prime) (reserve : ReserveP bad B p) (e : ℕ) : ScaledP bad (A * p ^ e) := by
  induction e with
  | zero => simpa using sc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact liftP (dvd_mul_of_dvd_left dv _) (Nat.mul_pos np (pow_pos hp.pos _)) ih hp reserve

private theorem large_reserveP {bad : ℕ → Bool} {g v_lo r_len mult p B : ℕ}
    (sc : ScaledP bad B) (hgb : ∀ z, bad z = true → z ≤ g)
    (hnr : ∀ y, r_len ≤ y → ∃ j ≤ r_len, bad (y - j) = false)
    (hp : p.Prime) (hvlo : g < v_lo * p) (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * mult)
    (size : mult * p ≤ B) (nd : ¬ p ∣ B) : ReserveP bad B p := by
  intro z hz
  obtain ⟨n, hi, cov⟩ := sc
  have hnp : (v_lo + r_len + 1) * p ≤ n := by nlinarith
  have hzp : (v_lo + r_len + 1) * p < z := by nlinarith
  have hdiv : v_lo + r_len + 1 ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr hzp.le
  have hrm : z % p < p := Nat.mod_lt z hp.pos
  have hnd : ∀ T ⊆ B.properDivisors, ∀ d ∈ T, ¬ p ∣ d := fun T hT d hd dv =>
    nd (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1)
  let y := z / p - v_lo
  have hy_ge : r_len ≤ y := by dsimp only [y]; omega
  obtain ⟨j, hj_le, hyj_ng⟩ := hnr y hy_ge
  have hv_le : v_lo + j ≤ z / p := by omega
  have hsub_eq : z / p - (v_lo + j) = y - j := by dsimp only [y]; omega
  have hs_ng : bad (z % p + (v_lo + j) * p) = false := by
    cases hb : bad (z % p + (v_lo + j) * p)
    · rfl
    · have := hgb _ hb
      have : v_lo * p ≤ (v_lo + j) * p := Nat.mul_le_mul_right p (Nat.le_add_right v_lo j)
      omega
  have hs_le : z % p + (v_lo + j) * p ≤ n := by
    have : (v_lo + j) * p + p ≤ (v_lo + r_len + 1) * p := by
      have h1 : v_lo + j + 1 ≤ v_lo + r_len + 1 := by omega
      calc (v_lo + j) * p + p = (v_lo + j + 1) * p := by ring
        _ ≤ (v_lo + r_len + 1) * p := Nat.mul_le_mul_right p h1
    omega
  obtain ⟨T, hT, eT⟩ := cov (z % p + (v_lo + j) * p) hs_le hs_ng
  exact ⟨v_lo + j, hv_le, hsub_eq ▸ hyj_ng, T, hT, hnd T hT, eT⟩

private theorem not_dvd_315 {p : ℕ} (hp : p.Prime) (hlo : 311 ≤ p) : ¬ p ∣ 315 := by
  intro h
  have hle : p ≤ 315 := Nat.le_of_dvd (by decide) h
  have hchk : ∀ x ≤ 315, 311 ≤ x → x.Prime → ¬ x ∣ 315 := by decide +kernel
  exact hchk p hle hlo hp h

private theorem rep_315tr {t r a c d w : ℕ}
    (ht_lo : 311 ≤ t) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (ha : ok315 a = true) (hc : ok315 c = true) (hd : ok315 d = true) (hw : ok315p w = true) :
    ∃ T ⊆ (315 * t * r).properDivisors, ∑ x ∈ T, x = a + c * t + d * r + w * (t * r) := by
  obtain ⟨A, hA, eA⟩ := ok315_sound ha
  obtain ⟨C, hC, eC⟩ := ok315_sound hc
  obtain ⟨D, hD, eD⟩ := ok315_sound hd
  obtain ⟨W, hW, eW⟩ := ok315p_sound hw
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have htr_pos : 0 < t * r := Nat.mul_pos ht_pos hr_pos
  have ht_nd315 : ¬ t ∣ 315 := not_dvd_315 ht_pr ht_lo
  have hr_nd315 : ¬ r ∣ 315 := not_dvd_315 hr_pr (by omega)
  have ht_ndr : ¬ t ∣ r := fun h => by have := (Nat.prime_dvd_prime_iff_eq ht_pr hr_pr).mp h; omega
  have hr_ndt : ¬ r ∣ t := fun h => by have := (Nat.prime_dvd_prime_iff_eq hr_pr ht_pr).mp h; omega
  let S1 := A
  let S2 := C.image (· * t)
  let S3 := D.image (· * r)
  let S4 := W.image (· * (t * r))
  have hS1_nt : ∀ x ∈ S1, ¬ t ∣ x := fun x hx h => ht_nd315 (h.trans (Nat.mem_divisors.mp (hA hx)).1)
  have hS1_nr : ∀ x ∈ S1, ¬ r ∣ x := fun x hx h => hr_nd315 (h.trans (Nat.mem_divisors.mp (hA hx)).1)
  have hS2_t : ∀ x ∈ S2, t ∣ x := fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact dvd_mul_left t u
  have hS2_nr : ∀ x ∈ S2, ¬ r ∣ x := fun x hx h => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    rcases hr_pr.dvd_mul.mp h with hu' | ht'
    · exact hr_nd315 (hu'.trans (Nat.mem_divisors.mp (hC hu)).1)
    · exact hr_ndt ht'
  have hS3_nt : ∀ x ∈ S3, ¬ t ∣ x := fun x hx h => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    rcases ht_pr.dvd_mul.mp h with hu' | hr'
    · exact ht_nd315 (hu'.trans (Nat.mem_divisors.mp (hD hu)).1)
    · exact ht_ndr hr'
  have hS3_r : ∀ x ∈ S3, r ∣ x := fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact dvd_mul_left r u
  have hS4_t : ∀ x ∈ S4, t ∣ x := fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact dvd_mul_of_dvd_right (dvd_mul_right t r) u
  have hS4_r : ∀ x ∈ S4, r ∣ x := fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact dvd_mul_of_dvd_right (dvd_mul_left r t) u
  have d12 : Disjoint S1 S2 := disjoint_left.mpr fun x h1 h2 => hS1_nt x h1 (hS2_t x h2)
  have d12_3 : Disjoint (S1 ∪ S2) S3 := disjoint_left.mpr fun x h12 h3 => by
    rcases mem_union.mp h12 with h1 | h2
    · exact hS1_nr x h1 (hS3_r x h3)
    · exact hS2_nr x h2 (hS3_r x h3)
  have d123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := disjoint_left.mpr fun x h123 h4 => by
    rcases mem_union.mp h123 with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact hS1_nt x h1 (hS4_t x h4)
      · exact hS2_nr x h2 (hS4_r x h4)
    · exact hS3_nt x h3 (hS4_t x h4)
  refine ⟨S1 ∪ S2 ∪ S3 ∪ S4, union_subset (union_subset (union_subset ?_ ?_) ?_) ?_, ?_⟩
  · intro x hx
    have hx315 := (Nat.mem_divisors.mp (hA hx)).1
    have hle := Nat.le_of_dvd (by decide) hx315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx315 t) r, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hC hu)).1
    have hle := Nat.le_of_dvd (by decide) hu315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (mul_dvd_mul_right hu315 t) r, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hD hu)).1
    have hle := Nat.le_of_dvd (by decide) hu315
    have hdvd : u * r ∣ 315 * t * r := by
      have : 315 * t * r = (315 * r) * t := by ring
      rw [this]; exact dvd_mul_of_dvd_left (mul_dvd_mul_right hu315 r) t
    exact Nat.mem_properDivisors.mpr ⟨hdvd, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨hu315, hult⟩ := Nat.mem_properDivisors.mp (hW hu)
    have hdvd : u * (t * r) ∣ 315 * t * r := by rw [mul_assoc 315]; exact mul_dvd_mul_right hu315 (t * r)
    exact Nat.mem_properDivisors.mpr ⟨hdvd, by rw [mul_assoc 315]; exact Nat.mul_lt_mul_of_pos_right hult htr_pos⟩
  · rw [sum_union d123_4, sum_union d12_3, sum_union d12,
      sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right ht_pos e),
      sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hr_pos e),
      sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right htr_pos e),
      ← sum_mul, ← sum_mul, ← sum_mul, eA, eC, eD, eW]

private theorem pigeonhole_mod_t {t r y : ℕ} {S : Finset ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hcard : 9 ≤ S.card) (hspan : ∀ d1 ∈ S, ∀ d2 ∈ S, d1 ≤ d2 → d2 - d1 < t)
    (hle : ∀ d ∈ S, d * r ≤ y) :
    ∃ d ∈ S, ok315 ((y - d * r) % t) = true := by
  have ht_pos : 0 < t := ht_pr.pos
  have ht_ndr : ¬ t ∣ r := fun h => by have := (Nat.prime_dvd_prime_iff_eq ht_pr hr_pr).mp h; omega
  let f : ℕ → ℕ := fun d => (y - d * r) % t
  have hinj : Set.InjOn f S := by
    intro d1 hd1 d2 hd2 heq
    have hsub : ∀ a b, a ∈ S → b ∈ S → a ≤ b → f a = f b → a = b := by
      intro a b ha hb hab hfeq
      have h1 : b * r ≤ y := hle b hb
      have h2 : a * r ≤ b * r := Nat.mul_le_mul_right r hab
      have hdiff : (y - a * r) - (y - b * r) = (b - a) * r := by
        rw [Nat.sub_mul]; omega
      have htdvd : t ∣ (b - a) * r := by
        have hm1 := Nat.mod_add_div (y - a * r) t
        have hm2 := Nat.mod_add_div (y - b * r) t
        have hfeq' : (y - a * r) % t = (y - b * r) % t := hfeq
        refine ⟨(y - a * r) / t - (y - b * r) / t, ?_⟩
        have hqle : (y - b * r) / t ≤ (y - a * r) / t := Nat.div_le_div_right (by omega)
        rw [Nat.mul_sub_left_distrib]; omega
      rcases ht_pr.dvd_mul.mp htdvd with hba | hr'
      · by_cases h0 : b - a = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hba
          have := hspan a ha b hb hab; omega
      · exact absurd hr' ht_ndr
    rcases le_total d1 d2 with h | h
    · exact hsub d1 d2 hd1 hd2 h heq
    · exact (hsub d2 d1 hd2 hd1 h heq.symm).symm
  let bad8 : Finset ℕ := {2, 307, 310, 311, 312, 313, 314, 317}
  have hbad8_card : bad8.card ≤ 8 := by decide
  by_contra! hall
  have hsub : S.image f ⊆ bad8 := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    have hlt : f d < t := Nat.mod_lt _ ht_pos
    have hfalse : ok315 (f d) = false := by
      cases h : ok315 (f d)
      · rfl
      · exact absurd h (hall d hd)
    unfold ok315 at hfalse
    simp only [decide_eq_false_iff_not] at hfalse
    simp only [bad8, mem_insert, mem_singleton]; omega
  have hc1 : (S.image f).card = S.card := card_image_of_injOn hinj
  have hc2 : (S.image f).card ≤ bad8.card := card_le_card hsub
  omega

private theorem pigeonhole_mod_r {t r y : ℕ}
    (ht_lo : 311 ≤ t) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hle : 190 * t ≤ y) :
    ∃ c ∈ Icc 3 190, ok315 ((y - c * t) % r) = true := by
  have hr_pos : 0 < r := hr_pr.pos
  have hr_ndt : ¬ r ∣ t := fun h => by have := (Nat.prime_dvd_prime_iff_eq hr_pr ht_pr).mp h; omega
  let S : Finset ℕ := Icc 3 190
  let f : ℕ → ℕ := fun c => (y - c * t) % r
  have hinj : Set.InjOn f S := by
    intro c1 hc1 c2 hc2 heq
    have hsub : ∀ a b, a ∈ S → b ∈ S → a ≤ b → f a = f b → a = b := by
      intro a b ha hb hab hfeq
      have ha' := mem_Icc.mp ha
      have hb' := mem_Icc.mp hb
      have h1 : b * t ≤ y := (Nat.mul_le_mul_right t hb'.2).trans hle
      have h2 : a * t ≤ b * t := Nat.mul_le_mul_right t hab
      have hdiff : (y - a * t) - (y - b * t) = (b - a) * t := by rw [Nat.sub_mul]; omega
      have hrdvd : r ∣ (b - a) * t := by
        have hm1 := Nat.mod_add_div (y - a * t) r
        have hm2 := Nat.mod_add_div (y - b * t) r
        have hfeq' : (y - a * t) % r = (y - b * t) % r := hfeq
        refine ⟨(y - a * t) / r - (y - b * t) / r, ?_⟩
        have hqle : (y - b * t) / r ≤ (y - a * t) / r := Nat.div_le_div_right (by omega)
        rw [Nat.mul_sub_left_distrib]; omega
      rcases hr_pr.dvd_mul.mp hrdvd with hba | ht'
      · by_cases h0 : b - a = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hba; omega
      · exact absurd ht' hr_ndt
    rcases le_total c1 c2 with h | h
    · exact hsub c1 c2 hc1 hc2 h heq
    · exact (hsub c2 c1 hc2 hc1 h heq.symm).symm
  let bad9 : Finset ℕ := {2, 307, 310, 311, 312, 313, 314, 317, 622}
  let badTop : Finset ℕ := Icc 625 794
  have hcard_bad : (bad9 ∪ badTop).card ≤ 179 := by
    have h1 : (bad9 ∪ badTop).card ≤ bad9.card + badTop.card := card_union_le bad9 badTop
    have h2 : bad9.card ≤ 9 := by decide
    have h3 : badTop.card = 170 := by simp [badTop]
    omega
  by_contra! hall
  have hsub : S.image f ⊆ bad9 ∪ badTop := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    have hlt : f c < r := Nat.mod_lt _ hr_pos
    have hfalse : ok315 (f c) = false := by
      cases h : ok315 (f c)
      · rfl
      · exact absurd h (hall c hc)
    unfold ok315 at hfalse
    simp only [decide_eq_false_iff_not] at hfalse
    rw [mem_union]
    by_cases hle624 : f c ≤ 624
    · left; simp only [bad9, mem_insert, mem_singleton]; omega
    · right; rw [mem_Icc]; omega
  have hc1 : (S.image f).card = 188 := by rw [card_image_of_injOn hinj]; simp [S]
  have hc2 : (S.image f).card ≤ (bad9 ∪ badTop).card := card_le_card hsub
  omega

private theorem rep3_range {t r y : ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hlo : 3 * t + 9 * r ≤ y) (hhi : y ≤ 615 * r + 621 * t) :
    ∃ a c d, ok315 a = true ∧ ok315 c = true ∧ ok315 d = true ∧ a + c * t + d * r = y := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have go_Icc : ∀ d0 : ℕ, 3 ≤ d0 → d0 + 8 ≤ 621 → (d0 + 8 < 307 ∨ 318 ≤ d0) →
      (d0 + 8) * r + 3 * t ≤ y →
      ((y ≤ d0 * r + 306 * t) ∨ (d0 * r + 318 * t + 8 * r ≤ y ∧ y ≤ d0 * r + 621 * t)) →
      ∃ a c d, ok315 a = true ∧ ok315 c = true ∧ ok315 d = true ∧ a + c * t + d * r = y := by
    intro d0 hd0_lo hd0_hi hd0_gap hylo hyhi
    have hcard : 9 ≤ (Icc d0 (d0 + 8)).card := by simp; omega
    obtain ⟨d, hd_mem, ha⟩ := pigeonhole_mod_t (y := y) ht_lo ht_hi ht_pr hr_pr htr hcard
      (fun d1 h1 d2 h2 h12 => by rw [mem_Icc] at h1 h2; omega)
      (fun d hd => by rw [mem_Icc] at hd; have : d * r ≤ (d0 + 8) * r := Nat.mul_le_mul_right r hd.2; omega)
    rw [mem_Icc] at hd_mem
    have hdr_le : d * r ≤ y := by have : d * r ≤ (d0 + 8) * r := Nat.mul_le_mul_right r hd_mem.2; omega
    have hdr_ge : d0 * r ≤ d * r := Nat.mul_le_mul_right r hd_mem.1
    have hd_ok : ok315 d = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
    let q := (y - d * r) / t
    let a := (y - d * r) % t
    have hdiv : a + q * t = y - d * r := by dsimp only [a, q]; rw [mul_comm ((y - d * r) / t) t]; exact Nat.mod_add_div _ t
    have hq_ok : ok315 q = true := by
      rcases hyhi with hlow | ⟨hmid_lo, hmid_hi⟩
      · have hq_lo : 3 ≤ q := (Nat.le_div_iff_mul_le ht_pos).mpr (by
          have : d * r ≤ (d0 + 8) * r := Nat.mul_le_mul_right r hd_mem.2; omega)
        have hq_hi : q ≤ 306 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by omega)
        unfold ok315; simp only [decide_eq_true_eq]; omega
      · have hq_lo : 318 ≤ q := (Nat.le_div_iff_mul_le ht_pos).mpr (by
          have : d * r ≤ (d0 + 8) * r := Nat.mul_le_mul_right r hd_mem.2
          have : (d0 + 8) * r = d0 * r + 8 * r := by ring
          omega)
        have hq_hi : q ≤ 621 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by omega)
        unfold ok315; simp only [decide_eq_true_eq]; omega
    exact ⟨a, q, d, ha, hq_ok, hd_ok, by omega⟩
  by_cases h1 : y ≤ 306 * t
  · let S0 : Finset ℕ := {0, 1, 3, 4, 5, 6, 7, 8, 9}
    obtain ⟨d, hd_mem, ha⟩ := pigeonhole_mod_t (y := y) ht_lo ht_hi ht_pr hr_pr htr (by decide : 9 ≤ S0.card)
      (fun d1 h1 d2 h2 h12 => by simp only [S0, mem_insert, mem_singleton] at h1 h2; omega)
      (fun d hd => by
        have hd9 : d ≤ 9 := by simp only [S0, mem_insert, mem_singleton] at hd; omega
        have : d * r ≤ 9 * r := Nat.mul_le_mul_right r hd9; omega)
    have hd9 : d ≤ 9 := by simp only [S0, mem_insert, mem_singleton] at hd_mem; omega
    have hd_ok : ok315 d = true := by simp only [S0, mem_insert, mem_singleton] at hd_mem; unfold ok315; simp only [decide_eq_true_eq]; omega
    have hdr_le : d * r ≤ 9 * r := Nat.mul_le_mul_right r hd9
    let q := (y - d * r) / t
    let a := (y - d * r) % t
    have hdiv : a + q * t = y - d * r := by dsimp only [a, q]; rw [mul_comm ((y - d * r) / t) t]; exact Nat.mod_add_div _ t
    have hq_lo : 3 ≤ q := (Nat.le_div_iff_mul_le ht_pos).mpr (by omega)
    have hq_hi : q ≤ 306 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by omega)
    have hq_ok : ok315 q = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
    exact ⟨a, q, d, ha, hq_ok, hd_ok, by omega⟩
  · by_cases h2 : y ≤ 298 * r + 306 * t
    · let d0 := max 3 ((y - 306 * t + r - 1) / r)
      have hd0_lo : 3 ≤ d0 := le_max_left _ _
      have hd0_hi : d0 ≤ 298 := by
        dsimp only [d0]; apply max_le (by decide)
        exact (Nat.div_le_iff_le_mul_add_pred hr_pos).mpr (by omega)
      have hceil : y ≤ d0 * r + 306 * t := by
        have hd_ge : (y - 306 * t + r - 1) / r ≤ d0 := le_max_right _ _
        have hdm := Nat.mod_add_div (y - 306 * t + r - 1) r
        rw [mul_comm r] at hdm
        have hrm := Nat.mod_lt (y - 306 * t + r - 1) hr_pos
        have : y - 306 * t ≤ ((y - 306 * t + r - 1) / r) * r := by omega
        have : ((y - 306 * t + r - 1) / r) * r ≤ d0 * r := Nat.mul_le_mul_right r hd_ge
        omega
      have hylo : (d0 + 8) * r + 3 * t ≤ y := by
        dsimp only [d0]
        by_cases hm : (y - 306 * t + r - 1) / r ≤ 3
        · rw [max_eq_left hm]; omega
        · rw [max_eq_right (by omega : 3 ≤ (y - 306 * t + r - 1) / r), add_mul]
          have hmul : ((y - 306 * t + r - 1) / r) * r ≤ y - 306 * t + r - 1 := Nat.div_mul_le_self _ r
          omega
      exact go_Icc d0 hd0_lo (by omega) (Or.inl (by omega)) hylo (Or.inl hceil)
    · by_cases h3 : y ≤ 610 * r + 306 * t
      · let d0 := max 318 ((y - 306 * t + r - 1) / r)
        have hd0_lo : 318 ≤ d0 := le_max_left _ _
        have hd0_hi : d0 ≤ 610 := by
          dsimp only [d0]; apply max_le (by decide)
          exact (Nat.div_le_iff_le_mul_add_pred hr_pos).mpr (by omega)
        have hceil : y ≤ d0 * r + 306 * t := by
          have hd_ge : (y - 306 * t + r - 1) / r ≤ d0 := le_max_right _ _
          have hdm := Nat.mod_add_div (y - 306 * t + r - 1) r
          rw [mul_comm r] at hdm
          have hrm := Nat.mod_lt (y - 306 * t + r - 1) hr_pos
          have : y - 306 * t ≤ ((y - 306 * t + r - 1) / r) * r := by omega
          have : ((y - 306 * t + r - 1) / r) * r ≤ d0 * r := Nat.mul_le_mul_right r hd_ge
          omega
        have hylo : (d0 + 8) * r + 3 * t ≤ y := by
          dsimp only [d0]
          by_cases hm : (y - 306 * t + r - 1) / r ≤ 318
          · rw [max_eq_left hm]; omega
          · rw [max_eq_right (by omega : 318 ≤ (y - 306 * t + r - 1) / r), add_mul]
            have hmul : ((y - 306 * t + r - 1) / r) * r ≤ y - 306 * t + r - 1 := Nat.div_mul_le_self _ r
            omega
        exact go_Icc d0 (by omega) (by omega) (Or.inr hd0_lo) hylo (Or.inl hceil)
      · by_cases h4 : y ≤ 580 * r + 621 * t
        · exact go_Icc 580 (by decide) (by decide) (Or.inr (by decide)) (by omega) (Or.inr ⟨by omega, h4⟩)
        · let S1 : Finset ℕ := {615, 616, 617, 618, 619, 620, 621, 623, 624}
          obtain ⟨d, hd_mem, ha⟩ := pigeonhole_mod_t (y := y) ht_lo ht_hi ht_pr hr_pr htr (by decide : 9 ≤ S1.card)
            (fun d1 h1 d2 h2 h12 => by simp only [S1, mem_insert, mem_singleton] at h1 h2; omega)
            (fun d hd => by
              have hd624 : d ≤ 624 := by simp only [S1, mem_insert, mem_singleton] at hd; omega
              have : d * r ≤ 624 * r := Nat.mul_le_mul_right r hd624; omega)
          have hd_lo : 615 ≤ d := by simp only [S1, mem_insert, mem_singleton] at hd_mem; omega
          have hd_hi : d ≤ 624 := by simp only [S1, mem_insert, mem_singleton] at hd_mem; omega
          have hd_ok : ok315 d = true := by simp only [S1, mem_insert, mem_singleton] at hd_mem; unfold ok315; simp only [decide_eq_true_eq]; omega
          have hdr_le : d * r ≤ 624 * r := Nat.mul_le_mul_right r hd_hi
          have hdr_ge : 615 * r ≤ d * r := Nat.mul_le_mul_right r hd_lo
          let q := (y - d * r) / t
          let a := (y - d * r) % t
          have hdiv : a + q * t = y - d * r := by dsimp only [a, q]; rw [mul_comm ((y - d * r) / t) t]; exact Nat.mod_add_div _ t
          have hq_lo : 318 ≤ q := (Nat.le_div_iff_mul_le ht_pos).mpr (by omega)
          have hq_hi : q ≤ 621 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by omega)
          have hq_ok : ok315 q = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
          exact ⟨a, q, d, ha, hq_ok, hd_ok, by omega⟩

private theorem okTR_sound {t r z : ℕ}
    (ht_lo : 311 ≤ t) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hok : okTR t r z = true) :
    ∃ T ⊆ (315 * t * r).properDivisors, ∑ x ∈ T, x = z := by
  unfold okTR at hok
  obtain ⟨d, hd_mem, hd_ok⟩ := List.any_eq_true.mp hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd_ok
  obtain ⟨hdr, hbr⟩ := hd_ok
  have hd315 : ok315 d = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    unfold ok315; simp only [decide_eq_true_eq]; omega
  let y := z - d * r
  have hdiv : y % t + (y / t) * t = y := by rw [mul_comm]; exact Nat.mod_add_div y t
  rcases hbr with ⟨hq, hrem⟩ | ⟨⟨hq1, hqm⟩, hrem⟩
  · obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr hrem hq hd315 (by decide : ok315p 0 = true)
    exact ⟨T, hT, by dsimp only [y] at hdiv; omega⟩
  · obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr hrem hqm hd315 (by decide : ok315p 0 = true)
    have h1 : (y / t - 1) * t + t = (y / t) * t := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t hq1)]
    exact ⟨T, hT, by dsimp only [y] at hdiv h1; omega⟩

private theorem scaledP_315tr {t r : ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r)
    (hcut : ∀ u < 3 * t + 9 * r, okTR t r u = false → 2 * (t * r) + u ≤ 615 * r + 621 * t) :
    ScaledP (badTR t r) (315 * t * r) := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have htr_pos : 0 < t * r := Nat.mul_pos ht_pos hr_pos
  have h2tr_le : 2 * (t * r) ≤ 615 * r + 621 * t := by
    have h2f : okTR t r 2 = false := by
      unfold okTR; rw [List.any_eq_false]
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_and]
      intro hdr
      have hd0 : d = 0 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      subst hd0
      simp only [zero_mul, Nat.sub_zero, Nat.div_eq_of_lt (by omega : 2 < t), Nat.mod_eq_of_lt (by omega : 2 < t)]
      intro h; rcases h with ⟨_, h2⟩ | ⟨⟨h1, _⟩, _⟩
      · exact absurd h2 (by decide)
      · omega
    have := hcut 2 (by omega) h2f; omega
  refine ⟨210 * (t * r), le_of_eq (by ring), ?_⟩
  intro z hz hbad
  let w := z / (t * r)
  let u := z % (t * r)
  have hdiv : u + w * (t * r) = z := by dsimp only [w, u]; rw [mul_comm (z / (t * r)) (t * r)]; exact Nat.mod_add_div z (t * r)
  have hu_lt : u < t * r := Nat.mod_lt z htr_pos
  have hw_le : w ≤ 210 := (Nat.div_le_iff_le_mul_add_pred htr_pos).mpr (by omega)
  have finish : ∀ w' y, ok315p w' = true → 3 * t + 9 * r ≤ y → y ≤ 615 * r + 621 * t → y + w' * (t * r) = z →
      ∃ T ⊆ (315 * t * r).properDivisors, ∑ x ∈ T, x = z := by
    intro w' y hw' hylo hyhi heq
    obtain ⟨a, c, d, ha, hc, hd, hsum⟩ := rep3_range ht_lo ht_hi hr_hi ht_pr hr_pr htr hylo hyhi
    obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr ha hc hd hw'
    exact ⟨T, hT, by omega⟩
  by_cases hw0 : w = 0
  · have hzu : z = u := by rw [hw0, zero_mul, add_zero] at hdiv; exact hdiv.symm
    by_cases hlt : z < 3 * t + 9 * r
    · unfold badTR at hbad
      simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_false'] at hbad
      exact okTR_sound ht_lo ht_pr hr_pr htr hbad
    · exact finish 0 z (by decide) (by omega) (by nlinarith) (by omega)
  · by_cases hw2 : w = 2
    · exact finish 1 (u + t * r) (by decide) (by nlinarith) (by omega) (by rw [hw2] at hdiv; linarith)
    · by_cases hu_big : 3 * t + 9 * r ≤ u
      · have hw_ok : ok315p w = true := by unfold ok315p; simp only [decide_eq_true_eq]; omega
        exact finish w u hw_ok hu_big (by nlinarith) hdiv
      · by_cases hw3 : w = 3
        · have hz3 : u + 3 * (t * r) = z := by rw [hw3] at hdiv; exact hdiv
          by_cases huk : okTR t r u = true
          · unfold okTR at huk
            obtain ⟨d, hd_mem, hd_ok⟩ := List.any_eq_true.mp huk
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd_ok
            obtain ⟨hdr, hbr⟩ := hd_ok
            have hd315 : ok315 d = true := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
              unfold ok315; simp only [decide_eq_true_eq]; omega
            let yy := u - d * r
            have hdy : yy % t + (yy / t) * t = yy := by rw [mul_comm]; exact Nat.mod_add_div yy t
            rcases hbr with ⟨hq, hrem⟩ | ⟨⟨hq1, hqm⟩, hrem⟩
            · obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr hrem hq hd315 (by decide : ok315p 3 = true)
              exact ⟨T, hT, by dsimp only [yy] at hdy; omega⟩
            · obtain ⟨T, hT, eT⟩ := rep_315tr ht_lo ht_pr hr_pr htr hrem hqm hd315 (by decide : ok315p 3 = true)
              have h1 : (yy / t - 1) * t + t = (yy / t) * t := by
                rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t hq1)]
              exact ⟨T, hT, by dsimp only [yy] at hdy h1; omega⟩
          · have huf : okTR t r u = false := by cases h : okTR t r u; rfl; exact absurd h huk
            have hbound := hcut u (by omega) huf
            exact finish 1 (u + 2 * (t * r)) (by decide) (by nlinarith) (by nlinarith) (by linarith)
        · have hw1_ok : ok315p (w - 1) = true := by unfold ok315p; simp only [decide_eq_true_eq]; omega
          have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
          have heq : u + t * r + (w - 1) * (t * r) = z := by
            have h1 : (w - 1) * (t * r) + t * r = w * (t * r) := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (t * r) hw_pos)]
            omega
          exact finish (w - 1) (u + t * r) hw1_ok (by nlinarith) (by omega) heq

private theorem noRun_badTR {t r : ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (hr_hi : r < 795) (htr : t < r) :
    ∀ y, 5 ≤ y → ∃ j ≤ 5, badTR t r (y - j) = false := by
  have hstep315 : ∀ x ≤ 613, ∃ j ≤ 5, j ≤ x ∧ ok315 (x - j) = true := by
    intro x hx
    by_cases h1 : ok315 x = true
    · exact ⟨0, by decide, by omega, by simpa using h1⟩
    · by_cases h2 : x = 2
      · exact ⟨1, by decide, by omega, by subst h2; decide⟩
      · by_cases h3 : x = 307
        · exact ⟨1, by decide, by omega, by subst h3; decide⟩
        · by_cases h4 : x = 317
          · exact ⟨1, by decide, by omega, by subst h4; decide⟩
          · have h310 : 310 ≤ x ∧ x ≤ 314 := by unfold ok315 at h1; simp only [decide_eq_true_eq] at h1; omega
            refine ⟨x - 309, by omega, by omega, ?_⟩
            rw [show x - (x - 309) = 309 by omega]; decide
  intro y hy5
  by_cases hbig : 3 * t + 9 * r ≤ y - 5
  · refine ⟨5, le_rfl, ?_⟩
    unfold badTR; simp only [show ¬ (y - 5 < 3 * t + 9 * r) by omega, decide_false, Bool.false_and]
  · have hylt : y < 3 * t + 9 * r + 5 := by omega
    have hmk : ∀ z, okTR t r z = true → badTR t r z = false := fun z hz => by unfold badTR; simp [hz]
    have hq_lt : y / t < 307 := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr (by omega)
    by_cases hq2 : y / t = 2
    · by_cases hyr : r + 5 ≤ y
      · let y1 := y - r
        have hy1_lt : y1 < 2 * t := by
          have hdm := Nat.mod_add_div y t; have hrm := Nat.mod_lt y (by omega : 0 < t); rw [hq2] at hdm; omega
        let rem1 := y1 % t
        obtain ⟨j, hj5, hjr, hok_rem⟩ := hstep315 rem1 (by have := Nat.mod_lt y1 (by omega : 0 < t); omega)
        refine ⟨j, hj5, hmk (y - j) ?_⟩
        unfold okTR; rw [List.any_eq_true]
        refine ⟨1, by decide, ?_⟩
        simp only [one_mul, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨by omega, Or.inl ⟨?_, ?_⟩⟩
        · have hsub : y - j - r = y1 - j := by omega
          rw [hsub]
          have hqeq : (y1 - j) / t = y1 / t := by
            have hdm := Nat.mod_add_div y1 t
            have : y1 - j = (rem1 - j) + t * (y1 / t) := by dsimp only [rem1] at *; omega
            rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < t), Nat.div_eq_of_lt (by have := Nat.mod_lt y1 (by omega : 0 < t); omega), zero_add]
          rw [hqeq]
          have hq1_le : y1 / t ≤ 1 := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < t)).mpr (by omega)
          unfold ok315; simp only [decide_eq_true_eq]; omega
        · have hsub : y - j - r = y1 - j := by omega
          rw [hsub]
          have hmeq : (y1 - j) % t = rem1 - j := by
            have hdm := Nat.mod_add_div y1 t
            have : y1 - j = (rem1 - j) + t * (y1 / t) := by dsimp only [rem1] at *; omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt y1 (by omega : 0 < t); omega)]
          rwa [hmeq]
      · have hy_ge2t : 2 * t ≤ y := by
          have hdm := Nat.mod_add_div y t; rw [hq2] at hdm; omega
        have hy_lt : y - t ≤ 613 := by omega
        obtain ⟨j, hj5, hjx, hok_x⟩ := hstep315 (y - t) hy_lt
        refine ⟨j, hj5, hmk (y - j) ?_⟩
        unfold okTR; rw [List.any_eq_true]
        refine ⟨0, by decide, ?_⟩
        simp only [zero_mul, Nat.zero_le, Nat.sub_zero, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hge2t : 2 * t ≤ y - j
        · right
          have hqeq : (y - j) / t = 2 := by
            have h1 : 2 ≤ (y - j) / t := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by omega)
            have h2 : (y - j) / t ≤ 2 := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < t)).mpr (by
              have hdm := Nat.mod_add_div y t; have hrm := Nat.mod_lt y (by omega : 0 < t); rw [hq2] at hdm; omega)
            omega
          have hmeq : (y - j) % t + t = y - t - j := by
            have hdm := Nat.mod_add_div (y - j) t; rw [hqeq] at hdm; omega
          rw [hqeq, hmeq]
          exact ⟨⟨by decide, by decide⟩, hok_x⟩
        · left
          have hqeq : (y - j) / t = 1 := by
            have h1 : 1 ≤ (y - j) / t := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by omega)
            have h2 : (y - j) / t < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr (by omega)
            omega
          have hmeq : (y - j) % t = y - t - j := by
            have hdm := Nat.mod_add_div (y - j) t; rw [hqeq] at hdm; omega
          rw [hqeq, hmeq]
          exact ⟨by decide, hok_x⟩
    · let rem0 := y % t
      obtain ⟨j, hj5, hjr, hok_rem⟩ := hstep315 rem0 (by have := Nat.mod_lt y (by omega : 0 < t); omega)
      refine ⟨j, hj5, hmk (y - j) ?_⟩
      unfold okTR; rw [List.any_eq_true]
      refine ⟨0, by decide, ?_⟩
      simp only [zero_mul, Nat.zero_le, Nat.sub_zero, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left
      have hdm := Nat.mod_add_div y t
      have hrem_lt : rem0 < t := Nat.mod_lt y (by omega : 0 < t)
      have hdecomp : y - j = (rem0 - j) + t * (y / t) := by dsimp only [rem0] at *; omega
      have hqeq : (y - j) / t = y / t := by
        rw [hdecomp, Nat.add_mul_div_left _ _ (by omega : 0 < t), Nat.div_eq_of_lt (by omega), zero_add]
      have hmeq : (y - j) % t = rem0 - j := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hqeq, hmeq]
      exact ⟨by unfold ok315; simp only [decide_eq_true_eq]; omega, hok_rem⟩

private theorem reserveP_t {t r : ℕ}
    (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r) :
    ReserveP (badTR t r) (315 * t * r) t := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have ht_nd315 : ¬ t ∣ 315 := not_dvd_315 ht_pr ht_lo
  have hr_nd315 : ¬ r ∣ 315 := not_dvd_315 hr_pr (by omega)
  have ht_ndr : ¬ t ∣ r := fun h => by have := (Nat.prime_dvd_prime_iff_eq ht_pr hr_pr).mp h; omega
  intro z hz
  let S0 : Finset ℕ := {0, 1, 3, 4, 5, 6, 7, 8, 9}
  let Y := z % t + 10 * t * r
  have h9r_Y : 9 * r ≤ Y := by
    dsimp only [Y]
    have h1 : 9 * r ≤ (10 * t) * r := Nat.mul_le_mul_right r (by omega)
    have h2 : (10 * t) * r = 10 * t * r := by ring
    omega
  obtain ⟨d, hd_mem, ha⟩ := pigeonhole_mod_t (y := Y) ht_lo ht_hi ht_pr hr_pr htr (by decide : 9 ≤ S0.card)
    (fun d1 h1 d2 h2 h12 => by simp only [S0, mem_insert, mem_singleton] at h1 h2; omega)
    (fun d hd => by
      have hd9 : d ≤ 9 := by simp only [S0, mem_insert, mem_singleton] at hd; omega
      have : d * r ≤ 9 * r := Nat.mul_le_mul_right r hd9
      omega)
  have hd9 : d ≤ 9 := by simp only [S0, mem_insert, mem_singleton] at hd_mem; omega
  have hd_ok : ok315 d = true := by simp only [S0, mem_insert, mem_singleton] at hd_mem; unfold ok315; simp only [decide_eq_true_eq]; omega
  let a := (Y - d * r) % t
  have hmod_eq : (a + d * r) % t = z % t := by
    have h1 : d * r ≤ Y := (Nat.mul_le_mul_right r hd9).trans h9r_Y
    have h2 : (a + d * r) % t = (Y - d * r + d * r) % t := by
      dsimp only [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2, Nat.sub_add_cancel h1]
    dsimp only [Y]
    rw [show 10 * t * r = t * (10 * r) by ring, Nat.add_mul_mod_self_left, Nat.mod_mod]
  let v := (a + d * r) / t
  have hv_eq : z % t + v * t = a + d * r := by
    dsimp only [v]; rw [← hmod_eq, mul_comm ((a + d * r) / t) t]; exact Nat.mod_add_div (a + d * r) t
  have ha_lt : a < t := Nat.mod_lt _ ht_pos
  have hv_le26 : v ≤ 26 := (Nat.div_le_iff_le_mul_add_pred ht_pos).mpr (by nlinarith)
  have hzp_ge : 210 * r ≤ z / t := (Nat.le_div_iff_mul_le ht_pos).mpr (by nlinarith)
  have hbad_f : badTR t r (z / t - v) = false := by
    unfold badTR; simp only [show ¬ (z / t - v < 3 * t + 9 * r) by omega, decide_false, Bool.false_and]
  obtain ⟨A, hA, eA⟩ := ok315_sound ha
  obtain ⟨D, hD, eD⟩ := ok315_sound hd_ok
  have dis : Disjoint A (D.image (· * r)) := disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp h2
    have h1d := (Nat.mem_divisors.mp (hA h1)).1
    exact hr_nd315 ((dvd_mul_left r u).trans h1d)
  refine ⟨v, by omega, hbad_f, A ∪ D.image (· * r), union_subset ?_ ?_, ?_, ?_⟩
  · intro x hx
    have hx315 := (Nat.mem_divisors.mp (hA hx)).1
    have hle := Nat.le_of_dvd (by decide) hx315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx315 t) r, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hD hu)).1
    have hle := Nat.le_of_dvd (by decide) hu315
    have hdvd : u * r ∣ 315 * t * r := by rw [show 315 * t * r = 315 * r * t by ring]; exact dvd_mul_of_dvd_left (mul_dvd_mul_right hu315 r) t
    exact Nat.mem_properDivisors.mpr ⟨hdvd, by nlinarith⟩
  · intro x hx htx
    rcases mem_union.mp hx with h1 | h2
    · exact ht_nd315 (htx.trans (Nat.mem_divisors.mp (hA h1)).1)
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
      rcases ht_pr.dvd_mul.mp htx with htu | htr'
      · exact ht_nd315 (htu.trans (Nat.mem_divisors.mp (hD hu)).1)
      · exact ht_ndr htr'
  · rw [sum_union dis, sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hr_pos e), ← sum_mul, eA, eD, hv_eq]

private theorem reserveP_r {t r : ℕ}
    (ht_lo : 311 ≤ t) (hr_hi : r < 795) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r) :
    ReserveP (badTR t r) (315 * t * r) r := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have ht_nd315 : ¬ t ∣ 315 := not_dvd_315 ht_pr ht_lo
  have hr_nd315 : ¬ r ∣ 315 := not_dvd_315 hr_pr (by omega)
  have hr_ndt : ¬ r ∣ t := fun h => by have := (Nat.prime_dvd_prime_iff_eq hr_pr ht_pr).mp h; omega
  intro z hz
  let Y := z % r + 200 * r * t
  have h190t_Y : 190 * t ≤ Y := by
    dsimp only [Y]
    have h1 : 190 * t ≤ (200 * r) * t := Nat.mul_le_mul_right t (by omega)
    have h2 : (200 * r) * t = 200 * r * t := by ring
    omega
  obtain ⟨c, hc_mem, ha⟩ := pigeonhole_mod_r (y := Y) ht_lo hr_hi ht_pr hr_pr htr h190t_Y
  rw [mem_Icc] at hc_mem
  have hc_ok : ok315 c = true := by unfold ok315; simp only [decide_eq_true_eq]; omega
  let a := (Y - c * t) % r
  have hmod_eq : (a + c * t) % r = z % r := by
    have h1 : c * t ≤ Y := (Nat.mul_le_mul_right t hc_mem.2).trans h190t_Y
    have h2 : (a + c * t) % r = (Y - c * t + c * t) % r := by
      dsimp only [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2, Nat.sub_add_cancel h1]
    dsimp only [Y]
    rw [show 200 * r * t = r * (200 * t) by ring, Nat.add_mul_mod_self_left, Nat.mod_mod]
  let v := (a + c * t) / r
  have hv_eq : z % r + v * r = a + c * t := by
    dsimp only [v]; rw [← hmod_eq, mul_comm ((a + c * t) / r) r]; exact Nat.mod_add_div (a + c * t) r
  have ha_lt : a < r := Nat.mod_lt _ hr_pos
  have hv_le191 : v ≤ 191 := (Nat.div_le_iff_le_mul_add_pred hr_pos).mpr (by nlinarith)
  have hzp_ge : 210 * t ≤ z / r := (Nat.le_div_iff_mul_le hr_pos).mpr (by nlinarith)
  have hbad_f : badTR t r (z / r - v) = false := by
    unfold badTR; simp only [show ¬ (z / r - v < 3 * t + 9 * r) by omega, decide_false, Bool.false_and]
  obtain ⟨A, hA, eA⟩ := ok315_sound ha
  obtain ⟨C, hC, eC⟩ := ok315_sound hc_ok
  have dis : Disjoint A (C.image (· * t)) := disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp h2
    have h1d := (Nat.mem_divisors.mp (hA h1)).1
    exact ht_nd315 ((dvd_mul_left t u).trans h1d)
  refine ⟨v, by omega, hbad_f, A ∪ C.image (· * t), union_subset ?_ ?_, ?_, ?_⟩
  · intro x hx
    have hx315 := (Nat.mem_divisors.mp (hA hx)).1
    have hle := Nat.le_of_dvd (by decide) hx315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx315 t) r, by nlinarith⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hC hu)).1
    have hle := Nat.le_of_dvd (by decide) hu315
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (mul_dvd_mul_right hu315 t) r, by nlinarith⟩
  · intro x hx hrx
    rcases mem_union.mp hx with h1 | h2
    · exact hr_nd315 (hrx.trans (Nat.mem_divisors.mp (hA h1)).1)
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
      rcases hr_pr.dvd_mul.mp hrx with hru | hrt'
      · exact hr_nd315 (hru.trans (Nat.mem_divisors.mp (hC hu)).1)
      · exact hr_ndt hrt'
  · rw [sum_union dis, sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right ht_pos e), ← sum_mul, eA, eC, hv_eq]

private theorem repTrp_sound {n z t r p : ℕ}
    (hn_pos : 0 < n) (ht_lo : 311 ≤ t) (ht_pr : t.Prime) (hr_pr : r.Prime) (htr : t < r) (hrp : r < p) (hp_pr : p.Prime)
    (hdvd : 315 * t * r * p ∣ n) (hrep : repTrp z t r p = true) :
    ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  have hp_pos : 0 < p := hp_pr.pos
  have ht_nd315 : ¬ t ∣ 315 := not_dvd_315 ht_pr ht_lo
  have hr_nd315 : ¬ r ∣ 315 := not_dvd_315 hr_pr (by omega)
  have hp_gt315 : 315 < p := by
    obtain ⟨kt, _⟩ := ht_pr.odd_of_ne_two (by omega)
    obtain ⟨kr, _⟩ := hr_pr.odd_of_ne_two (by omega)
    obtain ⟨kp, _⟩ := hp_pr.odd_of_ne_two (by omega)
    have : p ≠ 315 := fun h => by subst h; exact absurd hp_pr (by norm_num)
    omega
  have hn_ge : 315 * t * r * p ≤ n := Nat.le_of_dvd hn_pos hdvd
  have h315_dvd : 315 ∣ n := (dvd_mul_right 315 t).trans ((dvd_mul_right (315 * t) r).trans ((dvd_mul_right (315 * t * r) p).trans hdvd))
  have ht_dvd : t ∣ n := (dvd_mul_left t 315).trans ((dvd_mul_right (315 * t) r).trans ((dvd_mul_right (315 * t * r) p).trans hdvd))
  have hr_dvd : r ∣ n := (dvd_mul_left r (315 * t)).trans ((dvd_mul_right (315 * t * r) p).trans hdvd)
  have h315p_dvd : 315 * p ∣ n := by
    have : 315 * t * r * p = (315 * p) * (t * r) := by ring
    rw [this] at hdvd; exact (dvd_mul_right (315 * p) (t * r)).trans hdvd
  unfold repTrp at hrep
  obtain ⟨c, hc_mem, hc_ok⟩ := List.any_eq_true.mp hrep
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc_ok
  obtain ⟨hcp, hbr⟩ := hc_ok
  have hc315 : ok315 c = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_mem
    unfold ok315; simp only [decide_eq_true_eq]; omega
  obtain ⟨C, hC, eC⟩ := ok315_sound hc315
  let Cp := C.image (· * p)
  have h315p_lt_n : 315 * p < n := by
    have htr1 : 1 < t * r := by nlinarith
    have h1 : 315 * p < 315 * t * r * p := by
      calc 315 * p = (315 * p) * 1 := by ring
        _ < (315 * p) * (t * r) := Nat.mul_lt_mul_of_pos_left htr1 (by positivity)
        _ = 315 * t * r * p := by ring
    exact h1.trans_le hn_ge
  have hCp_sub : Cp ⊆ n.properDivisors := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hu315 := (Nat.mem_divisors.mp (hC hu)).1
    have hule := Nat.le_of_dvd (by decide) hu315
    exact Nat.mem_properDivisors.mpr ⟨(mul_dvd_mul_right hu315 p).trans h315p_dvd, (Nat.mul_le_mul_right p hule).trans_lt h315p_lt_n⟩
  have hCp_gt : ∀ x ∈ Cp, r < x ∧ 315 < x := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have hupos : 1 ≤ u := Nat.pos_of_mem_divisors (hC hu)
    exact ⟨by nlinarith, by nlinarith⟩
  have hCp_sum : ∑ x ∈ Cp, x = c * p := by
    rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp_pos e), ← sum_mul, eC]
  have mkA : ∀ a, ok315 a = true → ∃ A ⊆ n.properDivisors, (∀ x ∈ A, x ∣ 315 ∧ x ≤ 315) ∧ ∑ x ∈ A, x = a := fun a ha => by
    obtain ⟨A, hA, eA⟩ := ok315_sound ha
    refine ⟨A, fun x hx => ?_, fun x hx => ⟨(Nat.mem_divisors.mp (hA hx)).1, Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp (hA hx)).1⟩, eA⟩
    have hx315 := (Nat.mem_divisors.mp (hA hx)).1
    have hle := Nat.le_of_dvd (by decide) hx315
    exact Nat.mem_properDivisors.mpr ⟨hx315.trans h315_dvd, lt_of_le_of_lt (by omega : x ≤ 315 * p) h315p_lt_n⟩
  have ht_in : t ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨ht_dvd, lt_of_lt_of_le (by omega : t < 315 * p) h315p_lt_n.le⟩
  have hr_in : r ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hr_dvd, lt_of_lt_of_le (by omega : r < 315 * p) h315p_lt_n.le⟩
  let rem := z - c * p
  rcases hbr with ((ha | ⟨hle_t, ha⟩) | ⟨hle_r, ha⟩) | ⟨hle_tr, ha⟩
  · obtain ⟨A, hA, hAle, eA⟩ := mkA rem ha
    have dis : Disjoint A Cp := disjoint_left.mpr fun x h1 h2 => by have := (hAle x h1).2; have := (hCp_gt x h2).2; omega
    exact ⟨A ∪ Cp, union_subset hA hCp_sub, by rw [sum_union dis, eA, hCp_sum]; dsimp only [rem]; omega⟩
  · obtain ⟨A, hA, hAle, eA⟩ := mkA (rem - t) ha
    have ht_nA : t ∉ A := fun h => ht_nd315 (hAle t h).1
    have ht_nCp : t ∉ Cp := fun h => by have := (hCp_gt t h).1; omega
    have dis : Disjoint A Cp := disjoint_left.mpr fun x h1 h2 => by have := (hAle x h1).2; have := (hCp_gt x h2).2; omega
    refine ⟨insert t (A ∪ Cp), insert_subset ht_in (union_subset hA hCp_sub), ?_⟩
    rw [sum_insert (fun h => by rcases mem_union.mp h with h | h; exact ht_nA h; exact ht_nCp h),
      sum_union dis, eA, hCp_sum]; dsimp only [rem]; omega
  · obtain ⟨A, hA, hAle, eA⟩ := mkA (rem - r) ha
    have hr_nA : r ∉ A := fun h => hr_nd315 (hAle r h).1
    have hr_nCp : r ∉ Cp := fun h => by have := (hCp_gt r h).1; omega
    have dis : Disjoint A Cp := disjoint_left.mpr fun x h1 h2 => by have := (hAle x h1).2; have := (hCp_gt x h2).2; omega
    refine ⟨insert r (A ∪ Cp), insert_subset hr_in (union_subset hA hCp_sub), ?_⟩
    rw [sum_insert (fun h => by rcases mem_union.mp h with h | h; exact hr_nA h; exact hr_nCp h),
      sum_union dis, eA, hCp_sum]; dsimp only [rem]; omega
  · obtain ⟨A, hA, hAle, eA⟩ := mkA (rem - t - r) ha
    have ht_nA : t ∉ A := fun h => ht_nd315 (hAle t h).1
    have hr_nA : r ∉ A := fun h => hr_nd315 (hAle r h).1
    have ht_nCp : t ∉ Cp := fun h => by have := (hCp_gt t h).1; omega
    have hr_nCp : r ∉ Cp := fun h => by have := (hCp_gt r h).1; omega
    have dis : Disjoint A Cp := disjoint_left.mpr fun x h1 h2 => by have := (hAle x h1).2; have := (hCp_gt x h2).2; omega
    refine ⟨insert t (insert r (A ∪ Cp)), insert_subset ht_in (insert_subset hr_in (union_subset hA hCp_sub)), ?_⟩
    rw [sum_insert (fun h => by
      rcases mem_insert.mp h with h | h
      · omega
      · rcases mem_union.mp h with h | h; exact ht_nA h; exact ht_nCp h),
      sum_insert (fun h => by rcases mem_union.mp h with h | h; exact hr_nA h; exact hr_nCp h),
      sum_union dis, eA, hCp_sum]; dsimp only [rem]; omega

theorem walkGcdRep_sound {z t0 r0 k minRem b m s t e : ℕ} {xs : Coordinates}
    (ht0_lo : 311 ≤ t0) (ht0_pr : t0.Prime) (hr0_pr : r0.Prime) (ht0r0 : t0 < r0) (hr0_b : r0 < b)
    (h315tr_m : 315 * t0 * r0 ∣ m)
    (hnot : ¬ ∃ T ⊆ (m * number ((t, e) :: xs)).properDivisors, ∑ x ∈ T, x = z)
    (ok : walkGcdRep z t0 r0 k minRem b m s = true) (hmin : minRem ≤ xs.length + 1) (lb : 7 < b) (mp : 0 < m)
    (sz : z < s) (zp : 0 < z) (fit : TailFits b ((t, e) :: xs)) (rep : LastSingle ((t, e) :: xs))
    (fuel : xs.length + 1 ≤ k) (lt : m * number ((t, e) :: xs) < 10^21)
    (eq : s * divisorSum ((t, e) :: xs) = 2 * (m * number ((t, e) :: xs)) + z) : False := by
  induction k generalizing minRem b m s t e xs with
  | zero => omega
  | succ k ih =>
    have ep := fit.2.2.2.2.1
    have tp := fit.2.2.1.pos
    have bt := fit.1
    have tl := fit.2.2.2.2.2
    have minpow := power_min fit
    have ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs) := by omega
    have hn_pos : 0 < m * number ((t, e) :: xs) := Nat.mul_pos mp (tail_pos fit)
    have hgcd_z : Nat.gcd s (2 * m) ∣ z := by
      have hg1 : Nat.gcd s (2 * m) ∣ s * divisorSum ((t, e) :: xs) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left s (2 * m)) _
      have hg2 : Nat.gcd s (2 * m) ∣ 2 * (m * number ((t, e) :: xs)) := by
        rw [← mul_assoc]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * m)) _
      rw [eq] at hg1
      exact (Nat.dvd_add_right hg2).mp hg1
    have hgcd_mod : z % Nat.gcd s (2 * m) = 0 := Nat.mod_eq_zero_of_dvd hgcd_z
    have hm_lt : m < 10^21 := (Nat.le_mul_of_pos_right m (tail_pos fit)).trans_lt lt
    have h315tr_t_dvd : 315 * t0 * r0 * t ∣ m * number ((t, e) :: xs) := by
      rw [number_cons, ← mul_assoc]
      have hte : t ∣ t ^ e := dvd_pow_self t (by omega)
      exact dvd_mul_of_dvd_left (mul_dvd_mul h315tr_m hte) _
    simp only [walkGcdRep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq,
      Bool.eq_false_iff, ne_eq, Nat.beq_eq] at ok
    cases xs with
    | nil =>
      have ep1 : e = 1 := rep
      subst e
      simp only [divisorSum, number, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, pow_one, powerSum, zero_add] at eq lt hnot hn_pos h315tr_t_dvd
      have df : s < 2 * m := by
        by_contra! bad
        nlinarith only [eq, sz, Nat.mul_le_mul_right t bad]
      have hok2 := (ok.resolve_left (by omega)).1
      have prod : s - z = t * (2 * m - s) := by
        have h := congrArg (fun x => t * x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s - z) / (2 * m - s) = t := by rw [prod, Nat.mul_div_cancel _ (by omega : 0 < 2 * m - s)]
      have rem : (s - z) % (2 * m - s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod, mul_comm]⟩
      have hgcd_fin : z % Nat.gcd (s * (t + 1)) (2 * m * t) = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        have hg1 : Nat.gcd (s * (t + 1)) (2 * m * t) ∣ 2 * (m * t) + z := by
          have : s * (1 + t) = s * (t + 1) := by ring
          rw [← eq, this]; exact Nat.gcd_dvd_left _ _
        have hg2 : Nat.gcd (s * (t + 1)) (2 * m * t) ∣ 2 * (m * t) := by
          rw [← mul_assoc]; exact Nat.gcd_dvd_right _ _
        exact (Nat.dvd_add_right hg2).mp hg1
      simp only [List.length_nil] at hmin
      rw [div] at hok2
      rcases hok2 with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · omega
      · omega
      · omega
      · omega
      · exact hnot (repTrp_sound hn_pos ht0_lo ht0_pr hr0_pr ht0r0 (by omega) fit.2.2.1 h315tr_t_dvd h5)
      · omega
    | cons x xs =>
      obtain ⟨p, j⟩ := x
      obtain ⟨df, low⟩ : s < 2 * m ∧ s / (2 * m - s) + 1 ≤ t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r := ((p, j) :: xs).length + 1) rfl
      have hok_r := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow fuel us
      have ll : max b (s / (2 * m - s) + 1) ≤ t := max_le bt low
      have powlim : m * t ^ (xs.length + 1 + 1) < 10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have cup := ceiling_bound fuel tp powlim us.1
      have step_t := range_sound hok_r fit.2.2.2.1 ll cup
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at step_t
      have nt : ¬ rough t = false := by rw [rough_sound fit.2.2.1 (by omega)]; decide
      rcases step_t with (hbad_r | hrep_t) | hpow_t
      · exact nt hbad_r
      · exact hnot (repTrp_sound hn_pos ht0_lo ht0_pr hr0_pr ht0r0 (by omega) fit.2.2.1 h315tr_t_dvd hrep_t)
      · have hprod_lt : m * t ^ e * t < 10^21 := by
          have hpx : t ≤ number ((p, j) :: xs) := by
            rw [number_cons]
            have h1 : t ≤ p ^ j := (by have := tl.1; omega : t ≤ p).trans (Nat.le_self_pow (by have := tl.2.2.2.2.1; omega) p)
            exact h1.trans (Nat.le_mul_of_pos_right _ (tail_pos tl.2.2.2.2.2))
          have h1 : m * t ^ e * t ≤ m * number ((t, e) :: (p, j) :: xs) := by
            rw [number_cons, ← mul_assoc]; exact Nat.mul_le_mul_left _ hpx
          exact h1.trans_lt lt
        have hcap_t : m * t ^ e < (10^21 - 1) / t + 1 := by
          have h1 : m * t ^ e ≤ (10^21 - 1) / t := (Nat.le_div_iff_mul_le tp).mpr (by omega)
          omega
        have hsub_ok := powers_sound (by omega) ep mp (by
          have : (10^21 - 1) / t ≤ 10^21 - 1 := Nat.div_le_self _ _
          omega) hcap_t hpow_t
        have hne_sub : m * number ((t, e) :: (p, j) :: xs) = (m * t ^ e) * number ((p, j) :: xs) := by
          rw [number_cons, ← mul_assoc]
        have hps1 : 1 ≤ powerSum t e := by
          cases e with
          | zero => simp [powerSum]
          | succ e' => rw [powerSum]; have := Nat.one_le_pow (e' + 1) t tp; omega
        have hsz_sub : z < s * powerSum t e := lt_of_lt_of_le sz (Nat.le_mul_of_pos_right s hps1)
        have heq_sub : (s * powerSum t e) * divisorSum ((p, j) :: xs) =
            2 * ((m * t ^ e) * number ((p, j) :: xs)) + z := by
          have hds : divisorSum ((t, e) :: (p, j) :: xs) = powerSum t e * divisorSum ((p, j) :: xs) := rfl
          rw [hds, number_cons] at eq; linarith
        exact ih (by omega) (dvd_mul_of_dvd_left h315tr_m _) (by rwa [← hne_sub]) hsub_ok
          (by simp only [List.length_cons] at hmin ⊢; omega) (by omega)
          (Nat.mul_pos mp (pow_pos tp e)) hsz_sub tl rep (by omega) (by rwa [← hne_sub]) heq_sub

theorem scale_tailP {bad : ℕ → Bool} {g v_lo r_len : ℕ} {xs : Coordinates} {b m s i : ℕ}
    (hgb : ∀ z, bad z = true → z ≤ g)
    (hnr : ∀ y, r_len ≤ y → ∃ j ≤ r_len, bad (y - j) = false)
    (hvlo : g < v_lo * b) (hmult : 3 * (v_lo + r_len + 1) ≤ 2 * 48)
    (sc : ScaledP bad m) (mp : 0 < m) (pp : Prefix b m s) (bl : 13 ≤ b)
    (fit : TailFits b xs) (len : xs.length ≤ 6)
    (fuel : 220000000000 ≤ m * 13 ^ i) (ok : m < 220000000000 → bootFrac 48 1 220000000000 6 i b m s = true)
    (nlt : m * number xs < 10^21) (ab : 2 * (m * number xs) < s * divisorSum xs)
    (prim : ∀ d ∈ (m * number xs).properDivisors, d.Deficient) : ScaledP bad (m * number xs) := by
  induction xs generalizing b m s i with
  | nil => simpa [number] using sc
  | cons x xs ih =>
    obtain ⟨t, e⟩ := x
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have powL : 13 ≤ t ^ e := (show 13 ≤ t by omega).trans (Nat.le_self_pow ep.ne' _)
    have df := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: xs) from (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have w := widthFrac (by decide : 0 < 48) (by decide : 0 < 1) (by norm_num : 48 * 10^21 ≤ 1 * 220000000000 * 220000000000)
      ok df fit len nlt ab
    have hvlo_t : g < v_lo * t := lt_of_lt_of_le hvlo (Nat.mul_le_mul_left v_lo bt)
    have bank := large_reserveP sc hgb hnr tp hvlo_t hmult (by omega) (fun dv => (pp.lt _ tp dv).not_ge bt)
    have st := lift_powersP (dvd_refl _) mp sc tp bank e
    have rp := Nat.mul_pos mp (pow_pos tp.pos e)
    have more : 220000000000 ≤ m * t ^ e * 13 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using fuel.trans (Nat.mul_le_mul_right (13^0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (13^j) powL)
        have h2 : m * (13 * 13^j) = m * 13^(j+1) := by rw [pow_succ']
        have h3 : m * (t^e * 13^j) = m * t^e * 13^j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < 220000000000 → bootFrac 48 1 220000000000 6 (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have powLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have ceilingLim := ceiling_bound len tp.pos powLim (single_upper fit ab df rfl).1
      exact bootFrac_extend (ok h) df h mp bt tp ep (by omega) (by norm_num) ceilingLim sm
    have hvlo_next : g < v_lo * (t + 2) := lt_of_lt_of_le hvlo_t (Nat.mul_le_mul_left v_lo (by omega))
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih hvlo_next st rp (pp.extend bt tp) (by omega) tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

theorem solve_Hi_prime {t e r f hiR : ℕ} {ys : Coordinates}
    (ht_pr : t.Prime) (hr_pr : r.Prime) (ht_lo : 311 ≤ t) (ht_hi : t ≤ 613)
    (htr : t < r) (hr_lt : r < hiR) (hhiR_le : hiR ≤ 795)
    (he : 1 ≤ e) (hf : 1 ≤ f)
    (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * t ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * t ^ e * r ^ f * number ys) < 624 * powerSum t e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * t ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)) ≤ 315 * t ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)) % 12 = 6)
    (hcut : ∀ u < 3 * t + 9 * r, okTR t r u = false → 2 * (t * r) + u ≤ 615 * r + 621 * t)
    (hboot : powers t 220000000000 315 624 (bootFrac 48 1 220000000000 6 5 (t + 2)) = true)
    (hwalk : checkHiT t hiR = true) :
    ∃ T ⊆ (315 * t ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys) := by
  have ht_pos : 0 < t := ht_pr.pos
  have hr_pos : 0 < r := hr_pr.pos
  have htr2 : t + 2 ≤ r := by
    obtain ⟨kt, hkt⟩ := ht_pr.odd_of_ne_two (by omega)
    obtain ⟨kr, hkr⟩ := hr_pr.odd_of_ne_two (by omega)
    omega
  have hr_hi : r < 795 := by omega
  have hbase : ScaledP (badTR t r) (315 * t * r) := scaledP_315tr ht_lo ht_hi hr_hi ht_pr hr_pr htr hcut
  have st := lift_powersP (dvd_refl _) (by positivity) hbase ht_pr (reserveP_t ht_lo ht_hi hr_hi ht_pr hr_pr htr) (e - 1)
  have sr := lift_powersP (dvd_mul_right (315 * t * r) (t ^ (e - 1))) (by positivity) st hr_pr
    (reserveP_r ht_lo hr_hi ht_pr hr_pr htr) (f - 1)
  have hsc0 : ScaledP (badTR t r) (315 * t ^ e * r ^ f) := by
    have et' : t ^ e = t * t ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
    have fr' : r ^ f = r * r ^ (f - 1) := by rw [← pow_succ', show f - 1 + 1 = f by omega]
    rw [et', fr']; convert sr using 1; ring
  have hmp : 0 < 315 * t ^ e * r ^ f := by positivity
  have hpref : Prefix (r + 2) (315 * t ^ e * r ^ f) (624 * powerSum t e * powerSum r f) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun u _ ud => by have := Nat.eq_one_of_dvd_one ud; omega⟩
    have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
    have h5 := h3.extend (j := 1) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have h7 := h5.extend (j := 1) (by decide : 5 + 2 ≤ 7) (by decide : Nat.Prime 7)
    have ht' := h7.extend (j := e) (by omega : 7 + 2 ≤ t) ht_pr
    have hr' := ht'.extend (j := f) htr2 hr_pr
    simpa only [one_mul, show (3^2 * 5^1 * 7^1 : ℕ) = 315 by decide,
      show powerSum 3 2 * powerSum 5 1 * powerSum 7 1 = 624 by decide] using hr'
  have hfuel : 220000000000 ≤ 315 * t ^ e * r ^ f * 13 ^ 4 := by
    have hte : 311 ≤ t ^ e := ht_lo.trans (Nat.le_self_pow (by omega) t)
    have hrf : 313 ≤ r ^ f := (by omega : 313 ≤ r).trans (Nat.le_self_pow (by omega) r)
    have h1 : 315 * 311 * 313 * 13 ^ 4 ≤ 315 * t ^ e * r ^ f * 13 ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 315 hte) hrf)
    have h2 : 220000000000 ≤ 315 * 311 * 313 * 13 ^ 4 := by norm_num
    exact h2.trans h1
  have hok : 315 * t ^ e * r ^ f < 220000000000 →
      bootFrac 48 1 220000000000 6 4 (r + 2) (315 * t ^ e * r ^ f) (624 * powerSum t e * powerSum r f) = true := by
    intro hlt
    have hlt_t : 315 * t ^ e < 220000000000 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt
    have hb_t := powers_sound (by omega) he (by decide) (by norm_num) hlt_t hboot
    have hmp_t : 0 < 315 * t ^ e := by positivity
    have hpref_t : Prefix (t + 2) (315 * t ^ e) (624 * powerSum t e) := by
      have h0 : Prefix 3 1 1 := ⟨by decide, fun u _ ud => by have := Nat.eq_one_of_dvd_one ud; omega⟩
      have h3 := h0.extend (j := 2) le_rfl Nat.prime_three
      have h5 := h3.extend (j := 1) (by decide : 3 + 2 ≤ 5) Nat.prime_five
      have h7 := h5.extend (j := 1) (by decide : 5 + 2 ≤ 7) (by decide : Nat.Prime 7)
      have ht' := h7.extend (j := e) (by omega : 7 + 2 ≤ t) ht_pr
      simpa only [one_mul, show (3^2 * 5^1 * 7^1 : ℕ) = 315 by decide,
        show powerSum 3 2 * powerSum 5 1 * powerSum 7 1 = 624 by decide] using ht'
    have htail_r : TailFits (t + 2) ((r, f) :: ys) := ⟨htr2, by omega, hr_pr, hr_pr.odd_of_ne_two (by omega), hf, fit⟩
    have hnlt_t : (315 * t ^ e) * number ((r, f) :: ys) < 10^21 := by rw [number_cons, ← mul_assoc]; exact hnlt
    have hab_t : 2 * ((315 * t ^ e) * number ((r, f) :: ys)) < (624 * powerSum t e) * divisorSum ((r, f) :: ys) := by
      have hds : divisorSum ((r, f) :: ys) = powerSum r f * divisorSum ys := rfl
      rw [hds, number_cons]; linarith
    have hprim_t : ∀ d ∈ ((315 * t ^ e) * number ((r, f) :: ys)).properDivisors, d.Deficient := by
      rw [number_cons, ← mul_assoc]; exact hprim
    have hrf_gt1 : 1 < r ^ f := lt_of_lt_of_le (by omega : 1 < r) (Nat.le_self_pow (by omega) r)
    have hdf_t := hpref_t.small hprim_t (dvd_mul_right ..) (lt_mul_of_one_lt_right hmp_t
      (show 1 < number ((r, f) :: ys) from hrf_gt1.trans_le (Nat.le_mul_of_pos_right _ (tail_pos fit))))
    have hpowLim := (Nat.mul_le_mul_left _ (power_min htail_r)).trans_lt hnlt_t
    have hcup := ceiling_bound (by omega : ys.length + 1 ≤ 6) hr_pos hpowLim (single_upper htail_r hab_t hdf_t rfl).1
    exact bootFrac_extend hb_t hdf_t hlt_t hmp_t htr2 hr_pr hf (by omega) (by norm_num) hcup hlt
  have hgb : ∀ z, badTR t r z = true → z ≤ 3 * t + 9 * r := fun z hz => by
    unfold badTR at hz; simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; omega
  have hnr := noRun_badTR ht_lo ht_hi hr_hi htr
  obtain ⟨u, hu, hcov_n⟩ := scale_tailP hgb hnr (v_lo := 12) (by omega) (by decide) hsc0 hmp hpref (by omega) fit (by omega) hfuel hok hnlt hab hprim
  let z := 624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)
  by_cases hbad : badTR t r z = false
  · exact hcov_n z (by dsimp only [z]; omega) hbad
  · have hbad_t : badTR t r z = true := by cases h : badTR t r z; exact absurd h hbad; rfl
    have hz_lt : z < 3 * t + 9 * r := by unfold badTR at hbad_t; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad_t; exact hbad_t.1
    have hok_f : okTR t r z = false := by unfold badTR at hbad_t; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad_t; exact hbad_t.2
    by_contra! hnot
    obtain _ | ⟨⟨p, ep⟩, ys'⟩ := ys
    · exact absurd rfl hne
    unfold checkHiT at hwalk
    have hchr := range_sound hwalk (hr_pr.odd_of_ne_two (by omega)) htr2 hr_lt
    unfold checkHiR at hchr
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchr
    have hrough_r : rough r = true := rough_sound hr_pr (by omega)
    have hstep12 := hchr.resolve_left (by simp [hrough_r])
    have hz12 : z % 12 = 6 := hE12
    have hcbz := testStep12_sound hstep12 (by decide) hz12 (by omega) (by omega)
    unfold checkBadZ at hcbz
    rw [hok_f, Bool.false_or] at hcbz
    have hlt_tr : 315 * t ^ e * r ^ f < 1000000000000000000000 := (Nat.le_mul_of_pos_right _ (tail_pos fit)).trans_lt hnlt
    have hlt_t : 315 * t ^ e < 1000000000000000000000 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlt_tr
    have hw_t := powers_sound (by omega) he (by decide) (by norm_num) hlt_t hcbz
    have hw := powers_sound (by omega) hf (by positivity) (by norm_num) hlt_tr hw_t
    have hz_pos : 0 < z := by dsimp only [z]; omega
    have hs_gt : z < 624 * powerSum t e * powerSum r f := by
      have ht_s : t + 1 ≤ powerSum t e := by
        have go : ∀ a, 1 ≤ a → powerSum t 1 ≤ powerSum t a := by
          intro a ha; induction a with
          | zero => omega
          | succ a ih =>
            rcases eq_or_lt_of_le ha with heq | hlt'
            · rw [← heq]
            · rw [powerSum]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
        simpa [powerSum, Nat.zero_add, pow_one, add_comm] using go e he
      have hr_s : r + 1 ≤ powerSum r f := by
        have go : ∀ a, 1 ≤ a → powerSum r 1 ≤ powerSum r a := by
          intro a ha; induction a with
          | zero => omega
          | succ a ih =>
            rcases eq_or_lt_of_le ha with heq | hlt'
            · rw [← heq]
            · rw [powerSum]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
        simpa [powerSum, Nat.zero_add, pow_one, add_comm] using go f hf
      have h1 : 624 * (t + 1) * (r + 1) ≤ 624 * powerSum t e * powerSum r f :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 624 ht_s) hr_s
      nlinarith
    have h315tr_m : 315 * t * r ∣ 315 * t ^ e * r ^ f := by
      have hte : t ∣ t ^ e := dvd_pow_self t (by omega)
      have hrf : r ∣ r ^ f := dvd_pow_self r (by omega)
      exact mul_dvd_mul (mul_dvd_mul_left 315 hte) hrf
    have heq : 624 * powerSum t e * powerSum r f * divisorSum ((p, ep) :: ys') =
        2 * (315 * t ^ e * r ^ f * number ((p, ep) :: ys')) + z := by dsimp only [z]; omega
    exact walkGcdRep_sound ht_lo ht_pr hr_pr htr (by omega) h315tr_m (fun ⟨T, hT, eT⟩ => hnot T hT eT)
      hw (by simp only [List.length_cons] at hmin ⊢; omega) (by omega) hmp hs_gt hz_pos fit rep
      (by simp only [List.length_cons] at lu ⊢; omega) hnlt heq


set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_3_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 115605 229632) 44 369 = true) := ⟨by decide +kernel⟩
theorem bf_bo_3 : testOdd (bootFracStep 48 1 220000000000 6 4 115605 229632) 44 369 = true := bf_bo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_4_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 115605 229632) 80 457 = true) := ⟨by decide +kernel⟩
theorem bf_bo_4 : testOdd (bootFracStep 48 1 220000000000 6 4 115605 229632) 80 457 = true := bf_bo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_5_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 115605 229632) 59 617 = true) := ⟨by decide +kernel⟩
theorem bf_bo_5 : testOdd (bootFracStep 48 1 220000000000 6 4 115605 229632) 59 617 = true := bf_bo_5_pl.down
theorem bf_bc_6 : testOdd (bootFracStep 48 1 220000000000 6 4 115605 229632) 124 369 = true := testOdd_split_eq (by decide) (by decide) bf_bo_3 bf_bo_4
theorem bf_bc_7 : testOdd (bootFracStep 48 1 220000000000 6 4 115605 229632) 183 369 = true := testOdd_split_eq (by decide) (by decide) bf_bc_6 bf_bo_5
theorem pl_eb_2 : bootFrac 48 1 220000000000 6 5 369 115605 229632 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_7
theorem pl_h1_1 : (Nat.ble 220000000000 115605 || (bootFrac 48 1 220000000000 6 5 (367+2)) 115605 229632) = true := or_right_true pl_eb_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_8_pl : PLift (powLoop 367 220000000000 (bootFrac 48 1 220000000000 6 5 (367+2)) 29 115605 229632 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_8 : powLoop 367 220000000000 (bootFrac 48 1 220000000000 6 5 (367+2)) 29 115605 229632 624 = true := pl_h2_8_pl.down
theorem cert_boot_t367 : powLoop 367 220000000000 (bootFrac 48 1 220000000000 6 5 (367+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_1 pl_h2_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_9_pl : PLift (testOdd (checkHiR 367) 16 369 = true) := ⟨by decide +kernel⟩
theorem ch_r367_9 : testOdd (checkHiR 367) 16 369 = true := ch_r367_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_10_pl : PLift (testOdd (checkHiR 367) 16 401 = true) := ⟨by decide +kernel⟩
theorem ch_r367_10 : testOdd (checkHiR 367) 16 401 = true := ch_r367_10_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_11_pl : PLift (testOdd (checkHiR 367) 14 433 = true) := ⟨by decide +kernel⟩
theorem ch_r367_11 : testOdd (checkHiR 367) 14 433 = true := ch_r367_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_12_pl : PLift (testOdd (checkHiR 367) 13 461 = true) := ⟨by decide +kernel⟩
theorem ch_r367_12 : testOdd (checkHiR 367) 13 461 = true := ch_r367_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_13_pl : PLift (testOdd (checkHiR 367) 11 487 = true) := ⟨by decide +kernel⟩
theorem ch_r367_13 : testOdd (checkHiR 367) 11 487 = true := ch_r367_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_14_pl : PLift (testOdd (checkHiR 367) 19 509 = true) := ⟨by decide +kernel⟩
theorem ch_r367_14 : testOdd (checkHiR 367) 19 509 = true := ch_r367_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_15_pl : PLift (testOdd (checkHiR 367) 12 547 = true) := ⟨by decide +kernel⟩
theorem ch_r367_15 : testOdd (checkHiR 367) 12 547 = true := ch_r367_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_16_pl : PLift (testOdd (checkHiR 367) 14 571 = true) := ⟨by decide +kernel⟩
theorem ch_r367_16 : testOdd (checkHiR 367) 14 571 = true := ch_r367_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_17_pl : PLift (testOdd (checkHiR 367) 9 599 = true) := ⟨by decide +kernel⟩
theorem ch_r367_17 : testOdd (checkHiR 367) 9 599 = true := ch_r367_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_18_pl : PLift (testOdd (checkHiR 367) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r367_18 : testOdd (checkHiR 367) 12 617 = true := ch_r367_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_19_pl : PLift (testOdd (checkHiR 367) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r367_19 : testOdd (checkHiR 367) 6 641 = true := ch_r367_19_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_20_pl : PLift (testOdd (checkHiR 367) 10 653 = true) := ⟨by decide +kernel⟩
theorem ch_r367_20 : testOdd (checkHiR 367) 10 653 = true := ch_r367_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_21_pl : PLift (testOdd (checkHiR 367) 9 673 = true) := ⟨by decide +kernel⟩
theorem ch_r367_21 : testOdd (checkHiR 367) 9 673 = true := ch_r367_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_22_pl : PLift (testOdd (checkHiR 367) 14 691 = true) := ⟨by decide +kernel⟩
theorem ch_r367_22 : testOdd (checkHiR 367) 14 691 = true := ch_r367_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r367_23_pl : PLift (testOdd (checkHiR 367) 8 719 = true) := ⟨by decide +kernel⟩
theorem ch_r367_23 : testOdd (checkHiR 367) 8 719 = true := ch_r367_23_pl.down
theorem ch_rc_24 : testOdd (checkHiR 367) 32 369 = true := testOdd_split_eq (by decide) (by decide) ch_r367_9 ch_r367_10
theorem ch_rc_25 : testOdd (checkHiR 367) 46 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_24 ch_r367_11
theorem ch_rc_26 : testOdd (checkHiR 367) 59 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_25 ch_r367_12
theorem ch_rc_27 : testOdd (checkHiR 367) 70 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_26 ch_r367_13
theorem ch_rc_28 : testOdd (checkHiR 367) 89 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_27 ch_r367_14
theorem ch_rc_29 : testOdd (checkHiR 367) 101 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_28 ch_r367_15
theorem ch_rc_30 : testOdd (checkHiR 367) 115 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_29 ch_r367_16
theorem ch_rc_31 : testOdd (checkHiR 367) 124 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_30 ch_r367_17
theorem ch_rc_32 : testOdd (checkHiR 367) 136 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_31 ch_r367_18
theorem ch_rc_33 : testOdd (checkHiR 367) 142 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_32 ch_r367_19
theorem ch_rc_34 : testOdd (checkHiR 367) 152 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_33 ch_r367_20
theorem ch_rc_35 : testOdd (checkHiR 367) 161 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_34 ch_r367_21
theorem ch_rc_36 : testOdd (checkHiR 367) 175 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_35 ch_r367_22
theorem ch_rc_37 : testOdd (checkHiR 367) 183 369 = true := testOdd_split_eq (by decide) (by decide) ch_rc_36 ch_r367_23
theorem cert_walk_t367 : checkHiT 367 735 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_37
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_40_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 117495 233376) 44 375 = true) := ⟨by decide +kernel⟩
theorem bf_bo_40 : testOdd (bootFracStep 48 1 220000000000 6 4 117495 233376) 44 375 = true := bf_bo_40_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_41_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 117495 233376) 105 463 = true) := ⟨by decide +kernel⟩
theorem bf_bo_41 : testOdd (bootFracStep 48 1 220000000000 6 4 117495 233376) 105 463 = true := bf_bo_41_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_42_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 117495 233376) 29 673 = true) := ⟨by decide +kernel⟩
theorem bf_bo_42 : testOdd (bootFracStep 48 1 220000000000 6 4 117495 233376) 29 673 = true := bf_bo_42_pl.down
theorem bf_bc_43 : testOdd (bootFracStep 48 1 220000000000 6 4 117495 233376) 149 375 = true := testOdd_split_eq (by decide) (by decide) bf_bo_40 bf_bo_41
theorem bf_bc_44 : testOdd (bootFracStep 48 1 220000000000 6 4 117495 233376) 178 375 = true := testOdd_split_eq (by decide) (by decide) bf_bc_43 bf_bo_42
theorem pl_eb_39 : bootFrac 48 1 220000000000 6 5 375 117495 233376 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_44
theorem pl_h1_38 : (Nat.ble 220000000000 117495 || (bootFrac 48 1 220000000000 6 5 (373+2)) 117495 233376) = true := or_right_true pl_eb_39
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_45_pl : PLift (powLoop 373 220000000000 (bootFrac 48 1 220000000000 6 5 (373+2)) 29 117495 233376 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_45 : powLoop 373 220000000000 (bootFrac 48 1 220000000000 6 5 (373+2)) 29 117495 233376 624 = true := pl_h2_45_pl.down
theorem cert_boot_t373 : powLoop 373 220000000000 (bootFrac 48 1 220000000000 6 5 (373+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_38 pl_h2_45
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_46_pl : PLift (testOdd (checkHiR 373) 2 375 = true) := ⟨by decide +kernel⟩
theorem ch_r373_46 : testOdd (checkHiR 373) 2 375 = true := ch_r373_46_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z373_379_49_pl : PLift (testStep12 (checkBadZ 373 379) 57 6 = true) := ⟨by decide +kernel⟩
theorem ch_z373_379_49 : testStep12 (checkBadZ 373 379) 57 6 = true := ch_z373_379_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_56_pl : PLift (testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 155 381 = true) := ⟨by decide +kernel⟩
theorem wg_wo_56 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 155 381 = true := wg_wo_56_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_57_pl : PLift (testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 9 691 = true) := ⟨by decide +kernel⟩
theorem wg_wo_57 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 9 691 = true := wg_wo_57_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_58_pl : PLift (testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 12 709 = true) := ⟨by decide +kernel⟩
theorem wg_wo_58 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 12 709 = true := wg_wo_58_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_59_pl : PLift (testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 3 733 = true) := ⟨by decide +kernel⟩
theorem wg_wo_59 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 3 733 = true := wg_wo_59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_60_pl : PLift (testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 24 739 = true) := ⟨by decide +kernel⟩
theorem wg_wo_60 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 24 739 = true := wg_wo_60_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def wg_wo_61_pl : PLift (testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 79 787 = true) := ⟨by decide +kernel⟩
theorem wg_wo_61 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 79 787 = true := wg_wo_61_pl.down
theorem wg_wc_62 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 164 381 = true := testOdd_split_eq (by decide) (by decide) wg_wo_56 wg_wo_57
theorem wg_wc_63 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 176 381 = true := testOdd_split_eq (by decide) (by decide) wg_wc_62 wg_wo_58
theorem wg_wc_64 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 179 381 = true := testOdd_split_eq (by decide) (by decide) wg_wc_63 wg_wo_59
theorem wg_wc_65 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 203 381 = true := testOdd_split_eq (by decide) (by decide) wg_wc_64 wg_wo_60
theorem wg_wc_66 : testOdd (walkGcdStep 690 373 379 4 2 44530605 88682880) 282 381 = true := testOdd_split_eq (by decide) (by decide) wg_wc_65 wg_wo_61
theorem pl_eb_55 : walkGcdRep 690 373 379 5 2 381 44530605 88682880 = true := walkGcd_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) wg_wc_66
theorem pl_h1_54 : (Nat.ble 1000000000000000000000 44530605 || (walkGcdRep 690 373 379 5 2 381) 44530605 88682880) = true := or_right_true pl_eb_55
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_67_pl : PLift (powLoop 379 1000000000000000000000 (walkGcdRep 690 373 379 5 2 381) 29 44530605 88682880 233376 = true) := ⟨by decide +kernel⟩
theorem pl_h2_67 : powLoop 379 1000000000000000000000 (walkGcdRep 690 373 379 5 2 381) 29 44530605 88682880 233376 = true := pl_h2_67_pl.down
theorem pl_eb_53 : powLoop 379 1000000000000000000000 (walkGcdRep 690 373 379 5 2 381) 30 117495 233376 233376 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_54 pl_h2_67
theorem pl_h1_52 : (Nat.ble 1000000000000000000000 117495 || scanW_t373_r379_z690 117495 233376) = true := or_right_true pl_eb_53
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_68_pl : PLift (powLoop 373 1000000000000000000000 scanW_t373_r379_z690 29 117495 233376 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_68 : powLoop 373 1000000000000000000000 scanW_t373_r379_z690 29 117495 233376 624 = true := pl_h2_68_pl.down
theorem ch_w373_379_690_51 : powLoop 373 1000000000000000000000 scanW_t373_r379_z690 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_52 pl_h2_68
theorem ch_z373_379_50 : testStep12 (checkBadZ 373 379) 1 690 = true := testStep12_one (or_right_true ch_w373_379_690_51)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_z373_379_69_pl : PLift (testStep12 (checkBadZ 373 379) 319 702 = true) := ⟨by decide +kernel⟩
theorem ch_z373_379_69 : testStep12 (checkBadZ 373 379) 319 702 = true := ch_z373_379_69_pl.down
theorem ch_zc_70 : testStep12 (checkBadZ 373 379) 58 6 = true := testStep12_split_eq (by decide) (by decide) ch_z373_379_49 ch_z373_379_50
theorem ch_zc_71 : testStep12 (checkBadZ 373 379) 377 6 = true := testStep12_split_eq (by decide) (by decide) ch_zc_70 ch_z373_379_69
theorem ch_rh373_379_48 : checkHiR 373 379 = true := or_right_true ch_zc_71
theorem ch_r373_47 : testOdd (checkHiR 373) 1 379 = true := testOdd_one ch_rh373_379_48
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_72_pl : PLift (testOdd (checkHiR 373) 19 381 = true) := ⟨by decide +kernel⟩
theorem ch_r373_72 : testOdd (checkHiR 373) 19 381 = true := ch_r373_72_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_73_pl : PLift (testOdd (checkHiR 373) 12 419 = true) := ⟨by decide +kernel⟩
theorem ch_r373_73 : testOdd (checkHiR 373) 12 419 = true := ch_r373_73_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_74_pl : PLift (testOdd (checkHiR 373) 12 443 = true) := ⟨by decide +kernel⟩
theorem ch_r373_74 : testOdd (checkHiR 373) 12 443 = true := ch_r373_74_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_75_pl : PLift (testOdd (checkHiR 373) 16 467 = true) := ⟨by decide +kernel⟩
theorem ch_r373_75 : testOdd (checkHiR 373) 16 467 = true := ch_r373_75_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_76_pl : PLift (testOdd (checkHiR 373) 12 499 = true) := ⟨by decide +kernel⟩
theorem ch_r373_76 : testOdd (checkHiR 373) 12 499 = true := ch_r373_76_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_77_pl : PLift (testOdd (checkHiR 373) 20 523 = true) := ⟨by decide +kernel⟩
theorem ch_r373_77 : testOdd (checkHiR 373) 20 523 = true := ch_r373_77_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_78_pl : PLift (testOdd (checkHiR 373) 12 563 = true) := ⟨by decide +kernel⟩
theorem ch_r373_78 : testOdd (checkHiR 373) 12 563 = true := ch_r373_78_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_79_pl : PLift (testOdd (checkHiR 373) 10 587 = true) := ⟨by decide +kernel⟩
theorem ch_r373_79 : testOdd (checkHiR 373) 10 587 = true := ch_r373_79_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_80_pl : PLift (testOdd (checkHiR 373) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r373_80 : testOdd (checkHiR 373) 6 607 = true := ch_r373_80_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_81_pl : PLift (testOdd (checkHiR 373) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r373_81 : testOdd (checkHiR 373) 12 619 = true := ch_r373_81_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_82_pl : PLift (testOdd (checkHiR 373) 8 643 = true) := ⟨by decide +kernel⟩
theorem ch_r373_82 : testOdd (checkHiR 373) 8 643 = true := ch_r373_82_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_83_pl : PLift (testOdd (checkHiR 373) 9 659 = true) := ⟨by decide +kernel⟩
theorem ch_r373_83 : testOdd (checkHiR 373) 9 659 = true := ch_r373_83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_84_pl : PLift (testOdd (checkHiR 373) 12 677 = true) := ⟨by decide +kernel⟩
theorem ch_r373_84 : testOdd (checkHiR 373) 12 677 = true := ch_r373_84_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_85_pl : PLift (testOdd (checkHiR 373) 13 701 = true) := ⟨by decide +kernel⟩
theorem ch_r373_85 : testOdd (checkHiR 373) 13 701 = true := ch_r373_85_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r373_86_pl : PLift (testOdd (checkHiR 373) 2 727 = true) := ⟨by decide +kernel⟩
theorem ch_r373_86 : testOdd (checkHiR 373) 2 727 = true := ch_r373_86_pl.down
theorem ch_rc_87 : testOdd (checkHiR 373) 3 375 = true := testOdd_split_eq (by decide) (by decide) ch_r373_46 ch_r373_47
theorem ch_rc_88 : testOdd (checkHiR 373) 22 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_87 ch_r373_72
theorem ch_rc_89 : testOdd (checkHiR 373) 34 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_88 ch_r373_73
theorem ch_rc_90 : testOdd (checkHiR 373) 46 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_89 ch_r373_74
theorem ch_rc_91 : testOdd (checkHiR 373) 62 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_90 ch_r373_75
theorem ch_rc_92 : testOdd (checkHiR 373) 74 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_91 ch_r373_76
theorem ch_rc_93 : testOdd (checkHiR 373) 94 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_92 ch_r373_77
theorem ch_rc_94 : testOdd (checkHiR 373) 106 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_93 ch_r373_78
theorem ch_rc_95 : testOdd (checkHiR 373) 116 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_94 ch_r373_79
theorem ch_rc_96 : testOdd (checkHiR 373) 122 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_95 ch_r373_80
theorem ch_rc_97 : testOdd (checkHiR 373) 134 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_96 ch_r373_81
theorem ch_rc_98 : testOdd (checkHiR 373) 142 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_97 ch_r373_82
theorem ch_rc_99 : testOdd (checkHiR 373) 151 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_98 ch_r373_83
theorem ch_rc_100 : testOdd (checkHiR 373) 163 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_99 ch_r373_84
theorem ch_rc_101 : testOdd (checkHiR 373) 176 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_100 ch_r373_85
theorem ch_rc_102 : testOdd (checkHiR 373) 178 375 = true := testOdd_split_eq (by decide) (by decide) ch_rc_101 ch_r373_86
theorem cert_walk_t373 : checkHiT 373 730 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_102
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_105_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 119385 237120) 43 381 = true) := ⟨by decide +kernel⟩
theorem bf_bo_105 : testOdd (bootFracStep 48 1 220000000000 6 4 119385 237120) 43 381 = true := bf_bo_105_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_106_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 119385 237120) 129 467 = true) := ⟨by decide +kernel⟩
theorem bf_bo_106 : testOdd (bootFracStep 48 1 220000000000 6 4 119385 237120) 129 467 = true := bf_bo_106_pl.down
theorem bf_bc_107 : testOdd (bootFracStep 48 1 220000000000 6 4 119385 237120) 172 381 = true := testOdd_split_eq (by decide) (by decide) bf_bo_105 bf_bo_106
theorem pl_eb_104 : bootFrac 48 1 220000000000 6 5 381 119385 237120 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_107
theorem pl_h1_103 : (Nat.ble 220000000000 119385 || (bootFrac 48 1 220000000000 6 5 (379+2)) 119385 237120) = true := or_right_true pl_eb_104
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_108_pl : PLift (powLoop 379 220000000000 (bootFrac 48 1 220000000000 6 5 (379+2)) 29 119385 237120 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_108 : powLoop 379 220000000000 (bootFrac 48 1 220000000000 6 5 (379+2)) 29 119385 237120 624 = true := pl_h2_108_pl.down
theorem cert_boot_t379 : powLoop 379 220000000000 (bootFrac 48 1 220000000000 6 5 (379+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_103 pl_h2_108
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_109_pl : PLift (testOdd (checkHiR 379) 19 381 = true) := ⟨by decide +kernel⟩
theorem ch_r379_109 : testOdd (checkHiR 379) 19 381 = true := ch_r379_109_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_110_pl : PLift (testOdd (checkHiR 379) 12 419 = true) := ⟨by decide +kernel⟩
theorem ch_r379_110 : testOdd (checkHiR 379) 12 419 = true := ch_r379_110_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_111_pl : PLift (testOdd (checkHiR 379) 10 443 = true) := ⟨by decide +kernel⟩
theorem ch_r379_111 : testOdd (checkHiR 379) 10 443 = true := ch_r379_111_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_112_pl : PLift (testOdd (checkHiR 379) 14 463 = true) := ⟨by decide +kernel⟩
theorem ch_r379_112 : testOdd (checkHiR 379) 14 463 = true := ch_r379_112_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_113_pl : PLift (testOdd (checkHiR 379) 15 491 = true) := ⟨by decide +kernel⟩
theorem ch_r379_113 : testOdd (checkHiR 379) 15 491 = true := ch_r379_113_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_114_pl : PLift (testOdd (checkHiR 379) 18 521 = true) := ⟨by decide +kernel⟩
theorem ch_r379_114 : testOdd (checkHiR 379) 18 521 = true := ch_r379_114_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_115_pl : PLift (testOdd (checkHiR 379) 10 557 = true) := ⟨by decide +kernel⟩
theorem ch_r379_115 : testOdd (checkHiR 379) 10 557 = true := ch_r379_115_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_116_pl : PLift (testOdd (checkHiR 379) 12 577 = true) := ⟨by decide +kernel⟩
theorem ch_r379_116 : testOdd (checkHiR 379) 12 577 = true := ch_r379_116_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_117_pl : PLift (testOdd (checkHiR 379) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r379_117 : testOdd (checkHiR 379) 8 601 = true := ch_r379_117_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_118_pl : PLift (testOdd (checkHiR 379) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r379_118 : testOdd (checkHiR 379) 12 617 = true := ch_r379_118_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_119_pl : PLift (testOdd (checkHiR 379) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r379_119 : testOdd (checkHiR 379) 6 641 = true := ch_r379_119_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_120_pl : PLift (testOdd (checkHiR 379) 10 653 = true) := ⟨by decide +kernel⟩
theorem ch_r379_120 : testOdd (checkHiR 379) 10 653 = true := ch_r379_120_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_121_pl : PLift (testOdd (checkHiR 379) 9 673 = true) := ⟨by decide +kernel⟩
theorem ch_r379_121 : testOdd (checkHiR 379) 9 673 = true := ch_r379_121_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_122_pl : PLift (testOdd (checkHiR 379) 14 691 = true) := ⟨by decide +kernel⟩
theorem ch_r379_122 : testOdd (checkHiR 379) 14 691 = true := ch_r379_122_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r379_123_pl : PLift (testOdd (checkHiR 379) 3 719 = true) := ⟨by decide +kernel⟩
theorem ch_r379_123 : testOdd (checkHiR 379) 3 719 = true := ch_r379_123_pl.down
theorem ch_rc_124 : testOdd (checkHiR 379) 31 381 = true := testOdd_split_eq (by decide) (by decide) ch_r379_109 ch_r379_110
theorem ch_rc_125 : testOdd (checkHiR 379) 41 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_124 ch_r379_111
theorem ch_rc_126 : testOdd (checkHiR 379) 55 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_125 ch_r379_112
theorem ch_rc_127 : testOdd (checkHiR 379) 70 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_126 ch_r379_113
theorem ch_rc_128 : testOdd (checkHiR 379) 88 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_127 ch_r379_114
theorem ch_rc_129 : testOdd (checkHiR 379) 98 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_128 ch_r379_115
theorem ch_rc_130 : testOdd (checkHiR 379) 110 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_129 ch_r379_116
theorem ch_rc_131 : testOdd (checkHiR 379) 118 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_130 ch_r379_117
theorem ch_rc_132 : testOdd (checkHiR 379) 130 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_131 ch_r379_118
theorem ch_rc_133 : testOdd (checkHiR 379) 136 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_132 ch_r379_119
theorem ch_rc_134 : testOdd (checkHiR 379) 146 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_133 ch_r379_120
theorem ch_rc_135 : testOdd (checkHiR 379) 155 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_134 ch_r379_121
theorem ch_rc_136 : testOdd (checkHiR 379) 169 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_135 ch_r379_122
theorem ch_rc_137 : testOdd (checkHiR 379) 172 381 = true := testOdd_split_eq (by decide) (by decide) ch_rc_136 ch_r379_123
theorem cert_walk_t379 : checkHiT 379 725 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_137
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_140_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 120645 239616) 51 385 = true) := ⟨by decide +kernel⟩
theorem bf_bo_140 : testOdd (bootFracStep 48 1 220000000000 6 4 120645 239616) 51 385 = true := bf_bo_140_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_141_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 120645 239616) 119 487 = true) := ⟨by decide +kernel⟩
theorem bf_bo_141 : testOdd (bootFracStep 48 1 220000000000 6 4 120645 239616) 119 487 = true := bf_bo_141_pl.down
theorem bf_bc_142 : testOdd (bootFracStep 48 1 220000000000 6 4 120645 239616) 170 385 = true := testOdd_split_eq (by decide) (by decide) bf_bo_140 bf_bo_141
theorem pl_eb_139 : bootFrac 48 1 220000000000 6 5 385 120645 239616 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_142
theorem pl_h1_138 : (Nat.ble 220000000000 120645 || (bootFrac 48 1 220000000000 6 5 (383+2)) 120645 239616) = true := or_right_true pl_eb_139
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_143_pl : PLift (powLoop 383 220000000000 (bootFrac 48 1 220000000000 6 5 (383+2)) 29 120645 239616 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_143 : powLoop 383 220000000000 (bootFrac 48 1 220000000000 6 5 (383+2)) 29 120645 239616 624 = true := pl_h2_143_pl.down
theorem cert_boot_t383 : powLoop 383 220000000000 (bootFrac 48 1 220000000000 6 5 (383+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_138 pl_h2_143
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_144_pl : PLift (testOdd (checkHiR 383) 18 385 = true) := ⟨by decide +kernel⟩
theorem ch_r383_144 : testOdd (checkHiR 383) 18 385 = true := ch_r383_144_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_145_pl : PLift (testOdd (checkHiR 383) 14 421 = true) := ⟨by decide +kernel⟩
theorem ch_r383_145 : testOdd (checkHiR 383) 14 421 = true := ch_r383_145_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_146_pl : PLift (testOdd (checkHiR 383) 9 449 = true) := ⟨by decide +kernel⟩
theorem ch_r383_146 : testOdd (checkHiR 383) 9 449 = true := ch_r383_146_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_147_pl : PLift (testOdd (checkHiR 383) 16 467 = true) := ⟨by decide +kernel⟩
theorem ch_r383_147 : testOdd (checkHiR 383) 16 467 = true := ch_r383_147_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_148_pl : PLift (testOdd (checkHiR 383) 12 499 = true) := ⟨by decide +kernel⟩
theorem ch_r383_148 : testOdd (checkHiR 383) 12 499 = true := ch_r383_148_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_149_pl : PLift (testOdd (checkHiR 383) 20 523 = true) := ⟨by decide +kernel⟩
theorem ch_r383_149 : testOdd (checkHiR 383) 20 523 = true := ch_r383_149_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_150_pl : PLift (testOdd (checkHiR 383) 12 563 = true) := ⟨by decide +kernel⟩
theorem ch_r383_150 : testOdd (checkHiR 383) 12 563 = true := ch_r383_150_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_151_pl : PLift (testOdd (checkHiR 383) 10 587 = true) := ⟨by decide +kernel⟩
theorem ch_r383_151 : testOdd (checkHiR 383) 10 587 = true := ch_r383_151_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_152_pl : PLift (testOdd (checkHiR 383) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r383_152 : testOdd (checkHiR 383) 6 607 = true := ch_r383_152_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_153_pl : PLift (testOdd (checkHiR 383) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r383_153 : testOdd (checkHiR 383) 12 619 = true := ch_r383_153_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_154_pl : PLift (testOdd (checkHiR 383) 8 643 = true) := ⟨by decide +kernel⟩
theorem ch_r383_154 : testOdd (checkHiR 383) 8 643 = true := ch_r383_154_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_155_pl : PLift (testOdd (checkHiR 383) 9 659 = true) := ⟨by decide +kernel⟩
theorem ch_r383_155 : testOdd (checkHiR 383) 9 659 = true := ch_r383_155_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_156_pl : PLift (testOdd (checkHiR 383) 12 677 = true) := ⟨by decide +kernel⟩
theorem ch_r383_156 : testOdd (checkHiR 383) 12 677 = true := ch_r383_156_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r383_157_pl : PLift (testOdd (checkHiR 383) 12 701 = true) := ⟨by decide +kernel⟩
theorem ch_r383_157 : testOdd (checkHiR 383) 12 701 = true := ch_r383_157_pl.down
theorem ch_rc_158 : testOdd (checkHiR 383) 32 385 = true := testOdd_split_eq (by decide) (by decide) ch_r383_144 ch_r383_145
theorem ch_rc_159 : testOdd (checkHiR 383) 41 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_158 ch_r383_146
theorem ch_rc_160 : testOdd (checkHiR 383) 57 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_159 ch_r383_147
theorem ch_rc_161 : testOdd (checkHiR 383) 69 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_160 ch_r383_148
theorem ch_rc_162 : testOdd (checkHiR 383) 89 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_161 ch_r383_149
theorem ch_rc_163 : testOdd (checkHiR 383) 101 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_162 ch_r383_150
theorem ch_rc_164 : testOdd (checkHiR 383) 111 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_163 ch_r383_151
theorem ch_rc_165 : testOdd (checkHiR 383) 117 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_164 ch_r383_152
theorem ch_rc_166 : testOdd (checkHiR 383) 129 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_165 ch_r383_153
theorem ch_rc_167 : testOdd (checkHiR 383) 137 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_166 ch_r383_154
theorem ch_rc_168 : testOdd (checkHiR 383) 146 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_167 ch_r383_155
theorem ch_rc_169 : testOdd (checkHiR 383) 158 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_168 ch_r383_156
theorem ch_rc_170 : testOdd (checkHiR 383) 170 385 = true := testOdd_split_eq (by decide) (by decide) ch_rc_169 ch_r383_157
theorem cert_walk_t383 : checkHiT 383 725 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_170
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_173_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 122535 243360) 54 391 = true) := ⟨by decide +kernel⟩
theorem bf_bo_173 : testOdd (bootFracStep 48 1 220000000000 6 4 122535 243360) 54 391 = true := bf_bo_173_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_174_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 122535 243360) 111 499 = true) := ⟨by decide +kernel⟩
theorem bf_bo_174 : testOdd (bootFracStep 48 1 220000000000 6 4 122535 243360) 111 499 = true := bf_bo_174_pl.down
theorem bf_bc_175 : testOdd (bootFracStep 48 1 220000000000 6 4 122535 243360) 165 391 = true := testOdd_split_eq (by decide) (by decide) bf_bo_173 bf_bo_174
theorem pl_eb_172 : bootFrac 48 1 220000000000 6 5 391 122535 243360 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_175
theorem pl_h1_171 : (Nat.ble 220000000000 122535 || (bootFrac 48 1 220000000000 6 5 (389+2)) 122535 243360) = true := or_right_true pl_eb_172
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_176_pl : PLift (powLoop 389 220000000000 (bootFrac 48 1 220000000000 6 5 (389+2)) 29 122535 243360 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_176 : powLoop 389 220000000000 (bootFrac 48 1 220000000000 6 5 (389+2)) 29 122535 243360 624 = true := pl_h2_176_pl.down
theorem cert_boot_t389 : powLoop 389 220000000000 (bootFrac 48 1 220000000000 6 5 (389+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_171 pl_h2_176
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_177_pl : PLift (testOdd (checkHiR 389) 20 391 = true) := ⟨by decide +kernel⟩
theorem ch_r389_177 : testOdd (checkHiR 389) 20 391 = true := ch_r389_177_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_178_pl : PLift (testOdd (checkHiR 389) 9 431 = true) := ⟨by decide +kernel⟩
theorem ch_r389_178 : testOdd (checkHiR 389) 9 431 = true := ch_r389_178_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_179_pl : PLift (testOdd (checkHiR 389) 9 449 = true) := ⟨by decide +kernel⟩
theorem ch_r389_179 : testOdd (checkHiR 389) 9 449 = true := ch_r389_179_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_180_pl : PLift (testOdd (checkHiR 389) 16 467 = true) := ⟨by decide +kernel⟩
theorem ch_r389_180 : testOdd (checkHiR 389) 16 467 = true := ch_r389_180_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_181_pl : PLift (testOdd (checkHiR 389) 12 499 = true) := ⟨by decide +kernel⟩
theorem ch_r389_181 : testOdd (checkHiR 389) 12 499 = true := ch_r389_181_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_182_pl : PLift (testOdd (checkHiR 389) 20 523 = true) := ⟨by decide +kernel⟩
theorem ch_r389_182 : testOdd (checkHiR 389) 20 523 = true := ch_r389_182_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_183_pl : PLift (testOdd (checkHiR 389) 12 563 = true) := ⟨by decide +kernel⟩
theorem ch_r389_183 : testOdd (checkHiR 389) 12 563 = true := ch_r389_183_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_184_pl : PLift (testOdd (checkHiR 389) 10 587 = true) := ⟨by decide +kernel⟩
theorem ch_r389_184 : testOdd (checkHiR 389) 10 587 = true := ch_r389_184_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_185_pl : PLift (testOdd (checkHiR 389) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r389_185 : testOdd (checkHiR 389) 6 607 = true := ch_r389_185_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_186_pl : PLift (testOdd (checkHiR 389) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r389_186 : testOdd (checkHiR 389) 12 619 = true := ch_r389_186_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_187_pl : PLift (testOdd (checkHiR 389) 8 643 = true) := ⟨by decide +kernel⟩
theorem ch_r389_187 : testOdd (checkHiR 389) 8 643 = true := ch_r389_187_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_188_pl : PLift (testOdd (checkHiR 389) 9 659 = true) := ⟨by decide +kernel⟩
theorem ch_r389_188 : testOdd (checkHiR 389) 9 659 = true := ch_r389_188_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_189_pl : PLift (testOdd (checkHiR 389) 12 677 = true) := ⟨by decide +kernel⟩
theorem ch_r389_189 : testOdd (checkHiR 389) 12 677 = true := ch_r389_189_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r389_190_pl : PLift (testOdd (checkHiR 389) 10 701 = true) := ⟨by decide +kernel⟩
theorem ch_r389_190 : testOdd (checkHiR 389) 10 701 = true := ch_r389_190_pl.down
theorem ch_rc_191 : testOdd (checkHiR 389) 29 391 = true := testOdd_split_eq (by decide) (by decide) ch_r389_177 ch_r389_178
theorem ch_rc_192 : testOdd (checkHiR 389) 38 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_191 ch_r389_179
theorem ch_rc_193 : testOdd (checkHiR 389) 54 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_192 ch_r389_180
theorem ch_rc_194 : testOdd (checkHiR 389) 66 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_193 ch_r389_181
theorem ch_rc_195 : testOdd (checkHiR 389) 86 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_194 ch_r389_182
theorem ch_rc_196 : testOdd (checkHiR 389) 98 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_195 ch_r389_183
theorem ch_rc_197 : testOdd (checkHiR 389) 108 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_196 ch_r389_184
theorem ch_rc_198 : testOdd (checkHiR 389) 114 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_197 ch_r389_185
theorem ch_rc_199 : testOdd (checkHiR 389) 126 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_198 ch_r389_186
theorem ch_rc_200 : testOdd (checkHiR 389) 134 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_199 ch_r389_187
theorem ch_rc_201 : testOdd (checkHiR 389) 143 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_200 ch_r389_188
theorem ch_rc_202 : testOdd (checkHiR 389) 155 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_201 ch_r389_189
theorem ch_rc_203 : testOdd (checkHiR 389) 165 391 = true := testOdd_split_eq (by decide) (by decide) ch_rc_202 ch_r389_190
theorem cert_walk_t389 : checkHiT 389 720 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_203
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_206_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 125055 248352) 61 399 = true) := ⟨by decide +kernel⟩
theorem bf_bo_206 : testOdd (bootFracStep 48 1 220000000000 6 4 125055 248352) 61 399 = true := bf_bo_206_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_207_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 125055 248352) 97 521 = true) := ⟨by decide +kernel⟩
theorem bf_bo_207 : testOdd (bootFracStep 48 1 220000000000 6 4 125055 248352) 97 521 = true := bf_bo_207_pl.down
theorem bf_bc_208 : testOdd (bootFracStep 48 1 220000000000 6 4 125055 248352) 158 399 = true := testOdd_split_eq (by decide) (by decide) bf_bo_206 bf_bo_207
theorem pl_eb_205 : bootFrac 48 1 220000000000 6 5 399 125055 248352 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_208
theorem pl_h1_204 : (Nat.ble 220000000000 125055 || (bootFrac 48 1 220000000000 6 5 (397+2)) 125055 248352) = true := or_right_true pl_eb_205
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_209_pl : PLift (powLoop 397 220000000000 (bootFrac 48 1 220000000000 6 5 (397+2)) 29 125055 248352 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_209 : powLoop 397 220000000000 (bootFrac 48 1 220000000000 6 5 (397+2)) 29 125055 248352 624 = true := pl_h2_209_pl.down
theorem cert_boot_t397 : powLoop 397 220000000000 (bootFrac 48 1 220000000000 6 5 (397+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_204 pl_h2_209
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_210_pl : PLift (testOdd (checkHiR 397) 17 399 = true) := ⟨by decide +kernel⟩
theorem ch_r397_210 : testOdd (checkHiR 397) 17 399 = true := ch_r397_210_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_211_pl : PLift (testOdd (checkHiR 397) 12 433 = true) := ⟨by decide +kernel⟩
theorem ch_r397_211 : testOdd (checkHiR 397) 12 433 = true := ch_r397_211_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_212_pl : PLift (testOdd (checkHiR 397) 11 457 = true) := ⟨by decide +kernel⟩
theorem ch_r397_212 : testOdd (checkHiR 397) 11 457 = true := ch_r397_212_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_213_pl : PLift (testOdd (checkHiR 397) 12 479 = true) := ⟨by decide +kernel⟩
theorem ch_r397_213 : testOdd (checkHiR 397) 12 479 = true := ch_r397_213_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_214_pl : PLift (testOdd (checkHiR 397) 19 503 = true) := ⟨by decide +kernel⟩
theorem ch_r397_214 : testOdd (checkHiR 397) 19 503 = true := ch_r397_214_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_215_pl : PLift (testOdd (checkHiR 397) 14 541 = true) := ⟨by decide +kernel⟩
theorem ch_r397_215 : testOdd (checkHiR 397) 14 541 = true := ch_r397_215_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_216_pl : PLift (testOdd (checkHiR 397) 12 569 = true) := ⟨by decide +kernel⟩
theorem ch_r397_216 : testOdd (checkHiR 397) 12 569 = true := ch_r397_216_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_217_pl : PLift (testOdd (checkHiR 397) 7 593 = true) := ⟨by decide +kernel⟩
theorem ch_r397_217 : testOdd (checkHiR 397) 7 593 = true := ch_r397_217_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_218_pl : PLift (testOdd (checkHiR 397) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r397_218 : testOdd (checkHiR 397) 6 607 = true := ch_r397_218_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_219_pl : PLift (testOdd (checkHiR 397) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r397_219 : testOdd (checkHiR 397) 12 619 = true := ch_r397_219_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_220_pl : PLift (testOdd (checkHiR 397) 8 643 = true) := ⟨by decide +kernel⟩
theorem ch_r397_220 : testOdd (checkHiR 397) 8 643 = true := ch_r397_220_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_221_pl : PLift (testOdd (checkHiR 397) 9 659 = true) := ⟨by decide +kernel⟩
theorem ch_r397_221 : testOdd (checkHiR 397) 9 659 = true := ch_r397_221_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_222_pl : PLift (testOdd (checkHiR 397) 12 677 = true) := ⟨by decide +kernel⟩
theorem ch_r397_222 : testOdd (checkHiR 397) 12 677 = true := ch_r397_222_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r397_223_pl : PLift (testOdd (checkHiR 397) 7 701 = true) := ⟨by decide +kernel⟩
theorem ch_r397_223 : testOdd (checkHiR 397) 7 701 = true := ch_r397_223_pl.down
theorem ch_rc_224 : testOdd (checkHiR 397) 29 399 = true := testOdd_split_eq (by decide) (by decide) ch_r397_210 ch_r397_211
theorem ch_rc_225 : testOdd (checkHiR 397) 40 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_224 ch_r397_212
theorem ch_rc_226 : testOdd (checkHiR 397) 52 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_225 ch_r397_213
theorem ch_rc_227 : testOdd (checkHiR 397) 71 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_226 ch_r397_214
theorem ch_rc_228 : testOdd (checkHiR 397) 85 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_227 ch_r397_215
theorem ch_rc_229 : testOdd (checkHiR 397) 97 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_228 ch_r397_216
theorem ch_rc_230 : testOdd (checkHiR 397) 104 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_229 ch_r397_217
theorem ch_rc_231 : testOdd (checkHiR 397) 110 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_230 ch_r397_218
theorem ch_rc_232 : testOdd (checkHiR 397) 122 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_231 ch_r397_219
theorem ch_rc_233 : testOdd (checkHiR 397) 130 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_232 ch_r397_220
theorem ch_rc_234 : testOdd (checkHiR 397) 139 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_233 ch_r397_221
theorem ch_rc_235 : testOdd (checkHiR 397) 151 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_234 ch_r397_222
theorem ch_rc_236 : testOdd (checkHiR 397) 158 399 = true := testOdd_split_eq (by decide) (by decide) ch_rc_235 ch_r397_223
theorem cert_walk_t397 : checkHiT 397 715 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_236
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_239_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 126315 250848) 69 403 = true) := ⟨by decide +kernel⟩
theorem bf_bo_239 : testOdd (bootFracStep 48 1 220000000000 6 4 126315 250848) 69 403 = true := bf_bo_239_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_240_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 126315 250848) 85 541 = true) := ⟨by decide +kernel⟩
theorem bf_bo_240 : testOdd (bootFracStep 48 1 220000000000 6 4 126315 250848) 85 541 = true := bf_bo_240_pl.down
theorem bf_bc_241 : testOdd (bootFracStep 48 1 220000000000 6 4 126315 250848) 154 403 = true := testOdd_split_eq (by decide) (by decide) bf_bo_239 bf_bo_240
theorem pl_eb_238 : bootFrac 48 1 220000000000 6 5 403 126315 250848 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_241
theorem pl_h1_237 : (Nat.ble 220000000000 126315 || (bootFrac 48 1 220000000000 6 5 (401+2)) 126315 250848) = true := or_right_true pl_eb_238
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_242_pl : PLift (powLoop 401 220000000000 (bootFrac 48 1 220000000000 6 5 (401+2)) 29 126315 250848 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_242 : powLoop 401 220000000000 (bootFrac 48 1 220000000000 6 5 (401+2)) 29 126315 250848 624 = true := pl_h2_242_pl.down
theorem cert_boot_t401 : powLoop 401 220000000000 (bootFrac 48 1 220000000000 6 5 (401+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_237 pl_h2_242
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_243_pl : PLift (testOdd (checkHiR 401) 15 403 = true) := ⟨by decide +kernel⟩
theorem ch_r401_243 : testOdd (checkHiR 401) 15 403 = true := ch_r401_243_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_244_pl : PLift (testOdd (checkHiR 401) 12 433 = true) := ⟨by decide +kernel⟩
theorem ch_r401_244 : testOdd (checkHiR 401) 12 433 = true := ch_r401_244_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_245_pl : PLift (testOdd (checkHiR 401) 11 457 = true) := ⟨by decide +kernel⟩
theorem ch_r401_245 : testOdd (checkHiR 401) 11 457 = true := ch_r401_245_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_246_pl : PLift (testOdd (checkHiR 401) 12 479 = true) := ⟨by decide +kernel⟩
theorem ch_r401_246 : testOdd (checkHiR 401) 12 479 = true := ch_r401_246_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_247_pl : PLift (testOdd (checkHiR 401) 19 503 = true) := ⟨by decide +kernel⟩
theorem ch_r401_247 : testOdd (checkHiR 401) 19 503 = true := ch_r401_247_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_248_pl : PLift (testOdd (checkHiR 401) 14 541 = true) := ⟨by decide +kernel⟩
theorem ch_r401_248 : testOdd (checkHiR 401) 14 541 = true := ch_r401_248_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_249_pl : PLift (testOdd (checkHiR 401) 12 569 = true) := ⟨by decide +kernel⟩
theorem ch_r401_249 : testOdd (checkHiR 401) 12 569 = true := ch_r401_249_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_250_pl : PLift (testOdd (checkHiR 401) 7 593 = true) := ⟨by decide +kernel⟩
theorem ch_r401_250 : testOdd (checkHiR 401) 7 593 = true := ch_r401_250_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_251_pl : PLift (testOdd (checkHiR 401) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r401_251 : testOdd (checkHiR 401) 6 607 = true := ch_r401_251_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_252_pl : PLift (testOdd (checkHiR 401) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r401_252 : testOdd (checkHiR 401) 12 619 = true := ch_r401_252_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_253_pl : PLift (testOdd (checkHiR 401) 8 643 = true) := ⟨by decide +kernel⟩
theorem ch_r401_253 : testOdd (checkHiR 401) 8 643 = true := ch_r401_253_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_254_pl : PLift (testOdd (checkHiR 401) 9 659 = true) := ⟨by decide +kernel⟩
theorem ch_r401_254 : testOdd (checkHiR 401) 9 659 = true := ch_r401_254_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_255_pl : PLift (testOdd (checkHiR 401) 12 677 = true) := ⟨by decide +kernel⟩
theorem ch_r401_255 : testOdd (checkHiR 401) 12 677 = true := ch_r401_255_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r401_256_pl : PLift (testOdd (checkHiR 401) 5 701 = true) := ⟨by decide +kernel⟩
theorem ch_r401_256 : testOdd (checkHiR 401) 5 701 = true := ch_r401_256_pl.down
theorem ch_rc_257 : testOdd (checkHiR 401) 27 403 = true := testOdd_split_eq (by decide) (by decide) ch_r401_243 ch_r401_244
theorem ch_rc_258 : testOdd (checkHiR 401) 38 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_257 ch_r401_245
theorem ch_rc_259 : testOdd (checkHiR 401) 50 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_258 ch_r401_246
theorem ch_rc_260 : testOdd (checkHiR 401) 69 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_259 ch_r401_247
theorem ch_rc_261 : testOdd (checkHiR 401) 83 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_260 ch_r401_248
theorem ch_rc_262 : testOdd (checkHiR 401) 95 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_261 ch_r401_249
theorem ch_rc_263 : testOdd (checkHiR 401) 102 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_262 ch_r401_250
theorem ch_rc_264 : testOdd (checkHiR 401) 108 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_263 ch_r401_251
theorem ch_rc_265 : testOdd (checkHiR 401) 120 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_264 ch_r401_252
theorem ch_rc_266 : testOdd (checkHiR 401) 128 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_265 ch_r401_253
theorem ch_rc_267 : testOdd (checkHiR 401) 137 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_266 ch_r401_254
theorem ch_rc_268 : testOdd (checkHiR 401) 149 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_267 ch_r401_255
theorem ch_rc_269 : testOdd (checkHiR 401) 154 403 = true := testOdd_split_eq (by decide) (by decide) ch_rc_268 ch_r401_256
theorem cert_walk_t401 : checkHiT 401 710 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_269
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_272_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 128835 255840) 73 411 = true) := ⟨by decide +kernel⟩
theorem bf_bo_272 : testOdd (bootFracStep 48 1 220000000000 6 4 128835 255840) 73 411 = true := bf_bo_272_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_273_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 128835 255840) 74 557 = true) := ⟨by decide +kernel⟩
theorem bf_bo_273 : testOdd (bootFracStep 48 1 220000000000 6 4 128835 255840) 74 557 = true := bf_bo_273_pl.down
theorem bf_bc_274 : testOdd (bootFracStep 48 1 220000000000 6 4 128835 255840) 147 411 = true := testOdd_split_eq (by decide) (by decide) bf_bo_272 bf_bo_273
theorem pl_eb_271 : bootFrac 48 1 220000000000 6 5 411 128835 255840 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_274
theorem pl_h1_270 : (Nat.ble 220000000000 128835 || (bootFrac 48 1 220000000000 6 5 (409+2)) 128835 255840) = true := or_right_true pl_eb_271
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_275_pl : PLift (powLoop 409 220000000000 (bootFrac 48 1 220000000000 6 5 (409+2)) 29 128835 255840 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_275 : powLoop 409 220000000000 (bootFrac 48 1 220000000000 6 5 (409+2)) 29 128835 255840 624 = true := pl_h2_275_pl.down
theorem cert_boot_t409 : powLoop 409 220000000000 (bootFrac 48 1 220000000000 6 5 (409+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_270 pl_h2_275
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_276_pl : PLift (testOdd (checkHiR 409) 16 411 = true) := ⟨by decide +kernel⟩
theorem ch_r409_276 : testOdd (checkHiR 409) 16 411 = true := ch_r409_276_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_277_pl : PLift (testOdd (checkHiR 409) 10 443 = true) := ⟨by decide +kernel⟩
theorem ch_r409_277 : testOdd (checkHiR 409) 10 443 = true := ch_r409_277_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_278_pl : PLift (testOdd (checkHiR 409) 14 463 = true) := ⟨by decide +kernel⟩
theorem ch_r409_278 : testOdd (checkHiR 409) 14 463 = true := ch_r409_278_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_279_pl : PLift (testOdd (checkHiR 409) 15 491 = true) := ⟨by decide +kernel⟩
theorem ch_r409_279 : testOdd (checkHiR 409) 15 491 = true := ch_r409_279_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_280_pl : PLift (testOdd (checkHiR 409) 18 521 = true) := ⟨by decide +kernel⟩
theorem ch_r409_280 : testOdd (checkHiR 409) 18 521 = true := ch_r409_280_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_281_pl : PLift (testOdd (checkHiR 409) 10 557 = true) := ⟨by decide +kernel⟩
theorem ch_r409_281 : testOdd (checkHiR 409) 10 557 = true := ch_r409_281_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_282_pl : PLift (testOdd (checkHiR 409) 12 577 = true) := ⟨by decide +kernel⟩
theorem ch_r409_282 : testOdd (checkHiR 409) 12 577 = true := ch_r409_282_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_283_pl : PLift (testOdd (checkHiR 409) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r409_283 : testOdd (checkHiR 409) 8 601 = true := ch_r409_283_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_284_pl : PLift (testOdd (checkHiR 409) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r409_284 : testOdd (checkHiR 409) 12 617 = true := ch_r409_284_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_285_pl : PLift (testOdd (checkHiR 409) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r409_285 : testOdd (checkHiR 409) 6 641 = true := ch_r409_285_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_286_pl : PLift (testOdd (checkHiR 409) 10 653 = true) := ⟨by decide +kernel⟩
theorem ch_r409_286 : testOdd (checkHiR 409) 10 653 = true := ch_r409_286_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_287_pl : PLift (testOdd (checkHiR 409) 9 673 = true) := ⟨by decide +kernel⟩
theorem ch_r409_287 : testOdd (checkHiR 409) 9 673 = true := ch_r409_287_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r409_288_pl : PLift (testOdd (checkHiR 409) 7 691 = true) := ⟨by decide +kernel⟩
theorem ch_r409_288 : testOdd (checkHiR 409) 7 691 = true := ch_r409_288_pl.down
theorem ch_rc_289 : testOdd (checkHiR 409) 26 411 = true := testOdd_split_eq (by decide) (by decide) ch_r409_276 ch_r409_277
theorem ch_rc_290 : testOdd (checkHiR 409) 40 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_289 ch_r409_278
theorem ch_rc_291 : testOdd (checkHiR 409) 55 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_290 ch_r409_279
theorem ch_rc_292 : testOdd (checkHiR 409) 73 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_291 ch_r409_280
theorem ch_rc_293 : testOdd (checkHiR 409) 83 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_292 ch_r409_281
theorem ch_rc_294 : testOdd (checkHiR 409) 95 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_293 ch_r409_282
theorem ch_rc_295 : testOdd (checkHiR 409) 103 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_294 ch_r409_283
theorem ch_rc_296 : testOdd (checkHiR 409) 115 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_295 ch_r409_284
theorem ch_rc_297 : testOdd (checkHiR 409) 121 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_296 ch_r409_285
theorem ch_rc_298 : testOdd (checkHiR 409) 131 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_297 ch_r409_286
theorem ch_rc_299 : testOdd (checkHiR 409) 140 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_298 ch_r409_287
theorem ch_rc_300 : testOdd (checkHiR 409) 147 411 = true := testOdd_split_eq (by decide) (by decide) ch_rc_299 ch_r409_288
theorem cert_walk_t409 : checkHiT 409 705 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_300
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_303_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 131985 262080) 78 421 = true) := ⟨by decide +kernel⟩
theorem bf_bo_303 : testOdd (bootFracStep 48 1 220000000000 6 4 131985 262080) 78 421 = true := bf_bo_303_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_304_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 131985 262080) 62 577 = true) := ⟨by decide +kernel⟩
theorem bf_bo_304 : testOdd (bootFracStep 48 1 220000000000 6 4 131985 262080) 62 577 = true := bf_bo_304_pl.down
theorem bf_bc_305 : testOdd (bootFracStep 48 1 220000000000 6 4 131985 262080) 140 421 = true := testOdd_split_eq (by decide) (by decide) bf_bo_303 bf_bo_304
theorem pl_eb_302 : bootFrac 48 1 220000000000 6 5 421 131985 262080 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_305
theorem pl_h1_301 : (Nat.ble 220000000000 131985 || (bootFrac 48 1 220000000000 6 5 (419+2)) 131985 262080) = true := or_right_true pl_eb_302
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_306_pl : PLift (powLoop 419 220000000000 (bootFrac 48 1 220000000000 6 5 (419+2)) 29 131985 262080 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_306 : powLoop 419 220000000000 (bootFrac 48 1 220000000000 6 5 (419+2)) 29 131985 262080 624 = true := pl_h2_306_pl.down
theorem cert_boot_t419 : powLoop 419 220000000000 (bootFrac 48 1 220000000000 6 5 (419+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_301 pl_h2_306
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_307_pl : PLift (testOdd (checkHiR 419) 14 421 = true) := ⟨by decide +kernel⟩
theorem ch_r419_307 : testOdd (checkHiR 419) 14 421 = true := ch_r419_307_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_308_pl : PLift (testOdd (checkHiR 419) 9 449 = true) := ⟨by decide +kernel⟩
theorem ch_r419_308 : testOdd (checkHiR 419) 9 449 = true := ch_r419_308_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_309_pl : PLift (testOdd (checkHiR 419) 16 467 = true) := ⟨by decide +kernel⟩
theorem ch_r419_309 : testOdd (checkHiR 419) 16 467 = true := ch_r419_309_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_310_pl : PLift (testOdd (checkHiR 419) 12 499 = true) := ⟨by decide +kernel⟩
theorem ch_r419_310 : testOdd (checkHiR 419) 12 499 = true := ch_r419_310_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_311_pl : PLift (testOdd (checkHiR 419) 20 523 = true) := ⟨by decide +kernel⟩
theorem ch_r419_311 : testOdd (checkHiR 419) 20 523 = true := ch_r419_311_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_312_pl : PLift (testOdd (checkHiR 419) 12 563 = true) := ⟨by decide +kernel⟩
theorem ch_r419_312 : testOdd (checkHiR 419) 12 563 = true := ch_r419_312_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_313_pl : PLift (testOdd (checkHiR 419) 7 587 = true) := ⟨by decide +kernel⟩
theorem ch_r419_313 : testOdd (checkHiR 419) 7 587 = true := ch_r419_313_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_314_pl : PLift (testOdd (checkHiR 419) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r419_314 : testOdd (checkHiR 419) 8 601 = true := ch_r419_314_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_315_pl : PLift (testOdd (checkHiR 419) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r419_315 : testOdd (checkHiR 419) 12 617 = true := ch_r419_315_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_316_pl : PLift (testOdd (checkHiR 419) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r419_316 : testOdd (checkHiR 419) 6 641 = true := ch_r419_316_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_317_pl : PLift (testOdd (checkHiR 419) 10 653 = true) := ⟨by decide +kernel⟩
theorem ch_r419_317 : testOdd (checkHiR 419) 10 653 = true := ch_r419_317_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_318_pl : PLift (testOdd (checkHiR 419) 9 673 = true) := ⟨by decide +kernel⟩
theorem ch_r419_318 : testOdd (checkHiR 419) 9 673 = true := ch_r419_318_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r419_319_pl : PLift (testOdd (checkHiR 419) 5 691 = true) := ⟨by decide +kernel⟩
theorem ch_r419_319 : testOdd (checkHiR 419) 5 691 = true := ch_r419_319_pl.down
theorem ch_rc_320 : testOdd (checkHiR 419) 23 421 = true := testOdd_split_eq (by decide) (by decide) ch_r419_307 ch_r419_308
theorem ch_rc_321 : testOdd (checkHiR 419) 39 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_320 ch_r419_309
theorem ch_rc_322 : testOdd (checkHiR 419) 51 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_321 ch_r419_310
theorem ch_rc_323 : testOdd (checkHiR 419) 71 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_322 ch_r419_311
theorem ch_rc_324 : testOdd (checkHiR 419) 83 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_323 ch_r419_312
theorem ch_rc_325 : testOdd (checkHiR 419) 90 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_324 ch_r419_313
theorem ch_rc_326 : testOdd (checkHiR 419) 98 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_325 ch_r419_314
theorem ch_rc_327 : testOdd (checkHiR 419) 110 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_326 ch_r419_315
theorem ch_rc_328 : testOdd (checkHiR 419) 116 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_327 ch_r419_316
theorem ch_rc_329 : testOdd (checkHiR 419) 126 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_328 ch_r419_317
theorem ch_rc_330 : testOdd (checkHiR 419) 135 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_329 ch_r419_318
theorem ch_rc_331 : testOdd (checkHiR 419) 140 421 = true := testOdd_split_eq (by decide) (by decide) ch_rc_330 ch_r419_319
theorem cert_walk_t419 : checkHiT 419 700 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_331
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_334_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 132615 263328) 88 423 = true) := ⟨by decide +kernel⟩
theorem bf_bo_334 : testOdd (bootFracStep 48 1 220000000000 6 4 132615 263328) 88 423 = true := bf_bo_334_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_335_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 132615 263328) 51 599 = true) := ⟨by decide +kernel⟩
theorem bf_bo_335 : testOdd (bootFracStep 48 1 220000000000 6 4 132615 263328) 51 599 = true := bf_bo_335_pl.down
theorem bf_bc_336 : testOdd (bootFracStep 48 1 220000000000 6 4 132615 263328) 139 423 = true := testOdd_split_eq (by decide) (by decide) bf_bo_334 bf_bo_335
theorem pl_eb_333 : bootFrac 48 1 220000000000 6 5 423 132615 263328 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_336
theorem pl_h1_332 : (Nat.ble 220000000000 132615 || (bootFrac 48 1 220000000000 6 5 (421+2)) 132615 263328) = true := or_right_true pl_eb_333
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_337_pl : PLift (powLoop 421 220000000000 (bootFrac 48 1 220000000000 6 5 (421+2)) 29 132615 263328 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_337 : powLoop 421 220000000000 (bootFrac 48 1 220000000000 6 5 (421+2)) 29 132615 263328 624 = true := pl_h2_337_pl.down
theorem cert_boot_t421 : powLoop 421 220000000000 (bootFrac 48 1 220000000000 6 5 (421+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_332 pl_h2_337
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_338_pl : PLift (testOdd (checkHiR 421) 8 423 = true) := ⟨by decide +kernel⟩
theorem ch_r421_338 : testOdd (checkHiR 421) 8 423 = true := ch_r421_338_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_339_pl : PLift (testOdd (checkHiR 421) 11 439 = true) := ⟨by decide +kernel⟩
theorem ch_r421_339 : testOdd (checkHiR 421) 11 439 = true := ch_r421_339_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_340_pl : PLift (testOdd (checkHiR 421) 13 461 = true) := ⟨by decide +kernel⟩
theorem ch_r421_340 : testOdd (checkHiR 421) 13 461 = true := ch_r421_340_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_341_pl : PLift (testOdd (checkHiR 421) 11 487 = true) := ⟨by decide +kernel⟩
theorem ch_r421_341 : testOdd (checkHiR 421) 11 487 = true := ch_r421_341_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_342_pl : PLift (testOdd (checkHiR 421) 19 509 = true) := ⟨by decide +kernel⟩
theorem ch_r421_342 : testOdd (checkHiR 421) 19 509 = true := ch_r421_342_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_343_pl : PLift (testOdd (checkHiR 421) 12 547 = true) := ⟨by decide +kernel⟩
theorem ch_r421_343 : testOdd (checkHiR 421) 12 547 = true := ch_r421_343_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_344_pl : PLift (testOdd (checkHiR 421) 14 571 = true) := ⟨by decide +kernel⟩
theorem ch_r421_344 : testOdd (checkHiR 421) 14 571 = true := ch_r421_344_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_345_pl : PLift (testOdd (checkHiR 421) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r421_345 : testOdd (checkHiR 421) 7 599 = true := ch_r421_345_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_346_pl : PLift (testOdd (checkHiR 421) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r421_346 : testOdd (checkHiR 421) 9 613 = true := ch_r421_346_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_347_pl : PLift (testOdd (checkHiR 421) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r421_347 : testOdd (checkHiR 421) 8 631 = true := ch_r421_347_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_348_pl : PLift (testOdd (checkHiR 421) 7 647 = true) := ⟨by decide +kernel⟩
theorem ch_r421_348 : testOdd (checkHiR 421) 7 647 = true := ch_r421_348_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_349_pl : PLift (testOdd (checkHiR 421) 11 661 = true) := ⟨by decide +kernel⟩
theorem ch_r421_349 : testOdd (checkHiR 421) 11 661 = true := ch_r421_349_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r421_350_pl : PLift (testOdd (checkHiR 421) 9 683 = true) := ⟨by decide +kernel⟩
theorem ch_r421_350 : testOdd (checkHiR 421) 9 683 = true := ch_r421_350_pl.down
theorem ch_rc_351 : testOdd (checkHiR 421) 19 423 = true := testOdd_split_eq (by decide) (by decide) ch_r421_338 ch_r421_339
theorem ch_rc_352 : testOdd (checkHiR 421) 32 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_351 ch_r421_340
theorem ch_rc_353 : testOdd (checkHiR 421) 43 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_352 ch_r421_341
theorem ch_rc_354 : testOdd (checkHiR 421) 62 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_353 ch_r421_342
theorem ch_rc_355 : testOdd (checkHiR 421) 74 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_354 ch_r421_343
theorem ch_rc_356 : testOdd (checkHiR 421) 88 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_355 ch_r421_344
theorem ch_rc_357 : testOdd (checkHiR 421) 95 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_356 ch_r421_345
theorem ch_rc_358 : testOdd (checkHiR 421) 104 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_357 ch_r421_346
theorem ch_rc_359 : testOdd (checkHiR 421) 112 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_358 ch_r421_347
theorem ch_rc_360 : testOdd (checkHiR 421) 119 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_359 ch_r421_348
theorem ch_rc_361 : testOdd (checkHiR 421) 130 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_360 ch_r421_349
theorem ch_rc_362 : testOdd (checkHiR 421) 139 423 = true := testOdd_split_eq (by decide) (by decide) ch_rc_361 ch_r421_350
theorem cert_walk_t421 : checkHiT 421 700 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_362
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_365_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 135765 269568) 93 433 = true) := ⟨by decide +kernel⟩
theorem bf_bo_365 : testOdd (bootFracStep 48 1 220000000000 6 4 135765 269568) 93 433 = true := bf_bo_365_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_366_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 135765 269568) 38 619 = true) := ⟨by decide +kernel⟩
theorem bf_bo_366 : testOdd (bootFracStep 48 1 220000000000 6 4 135765 269568) 38 619 = true := bf_bo_366_pl.down
theorem bf_bc_367 : testOdd (bootFracStep 48 1 220000000000 6 4 135765 269568) 131 433 = true := testOdd_split_eq (by decide) (by decide) bf_bo_365 bf_bo_366
theorem pl_eb_364 : bootFrac 48 1 220000000000 6 5 433 135765 269568 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_367
theorem pl_h1_363 : (Nat.ble 220000000000 135765 || (bootFrac 48 1 220000000000 6 5 (431+2)) 135765 269568) = true := or_right_true pl_eb_364
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_368_pl : PLift (powLoop 431 220000000000 (bootFrac 48 1 220000000000 6 5 (431+2)) 29 135765 269568 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_368 : powLoop 431 220000000000 (bootFrac 48 1 220000000000 6 5 (431+2)) 29 135765 269568 624 = true := pl_h2_368_pl.down
theorem cert_boot_t431 : powLoop 431 220000000000 (bootFrac 48 1 220000000000 6 5 (431+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_363 pl_h2_368
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_369_pl : PLift (testOdd (checkHiR 431) 12 433 = true) := ⟨by decide +kernel⟩
theorem ch_r431_369 : testOdd (checkHiR 431) 12 433 = true := ch_r431_369_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_370_pl : PLift (testOdd (checkHiR 431) 11 457 = true) := ⟨by decide +kernel⟩
theorem ch_r431_370 : testOdd (checkHiR 431) 11 457 = true := ch_r431_370_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_371_pl : PLift (testOdd (checkHiR 431) 12 479 = true) := ⟨by decide +kernel⟩
theorem ch_r431_371 : testOdd (checkHiR 431) 12 479 = true := ch_r431_371_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_372_pl : PLift (testOdd (checkHiR 431) 19 503 = true) := ⟨by decide +kernel⟩
theorem ch_r431_372 : testOdd (checkHiR 431) 19 503 = true := ch_r431_372_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_373_pl : PLift (testOdd (checkHiR 431) 14 541 = true) := ⟨by decide +kernel⟩
theorem ch_r431_373 : testOdd (checkHiR 431) 14 541 = true := ch_r431_373_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_374_pl : PLift (testOdd (checkHiR 431) 12 569 = true) := ⟨by decide +kernel⟩
theorem ch_r431_374 : testOdd (checkHiR 431) 12 569 = true := ch_r431_374_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_375_pl : PLift (testOdd (checkHiR 431) 7 593 = true) := ⟨by decide +kernel⟩
theorem ch_r431_375 : testOdd (checkHiR 431) 7 593 = true := ch_r431_375_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_376_pl : PLift (testOdd (checkHiR 431) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r431_376 : testOdd (checkHiR 431) 6 607 = true := ch_r431_376_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_377_pl : PLift (testOdd (checkHiR 431) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r431_377 : testOdd (checkHiR 431) 12 619 = true := ch_r431_377_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_378_pl : PLift (testOdd (checkHiR 431) 8 643 = true) := ⟨by decide +kernel⟩
theorem ch_r431_378 : testOdd (checkHiR 431) 8 643 = true := ch_r431_378_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_379_pl : PLift (testOdd (checkHiR 431) 9 659 = true) := ⟨by decide +kernel⟩
theorem ch_r431_379 : testOdd (checkHiR 431) 9 659 = true := ch_r431_379_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r431_380_pl : PLift (testOdd (checkHiR 431) 9 677 = true) := ⟨by decide +kernel⟩
theorem ch_r431_380 : testOdd (checkHiR 431) 9 677 = true := ch_r431_380_pl.down
theorem ch_rc_381 : testOdd (checkHiR 431) 23 433 = true := testOdd_split_eq (by decide) (by decide) ch_r431_369 ch_r431_370
theorem ch_rc_382 : testOdd (checkHiR 431) 35 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_381 ch_r431_371
theorem ch_rc_383 : testOdd (checkHiR 431) 54 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_382 ch_r431_372
theorem ch_rc_384 : testOdd (checkHiR 431) 68 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_383 ch_r431_373
theorem ch_rc_385 : testOdd (checkHiR 431) 80 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_384 ch_r431_374
theorem ch_rc_386 : testOdd (checkHiR 431) 87 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_385 ch_r431_375
theorem ch_rc_387 : testOdd (checkHiR 431) 93 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_386 ch_r431_376
theorem ch_rc_388 : testOdd (checkHiR 431) 105 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_387 ch_r431_377
theorem ch_rc_389 : testOdd (checkHiR 431) 113 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_388 ch_r431_378
theorem ch_rc_390 : testOdd (checkHiR 431) 122 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_389 ch_r431_379
theorem ch_rc_391 : testOdd (checkHiR 431) 131 433 = true := testOdd_split_eq (by decide) (by decide) ch_rc_390 ch_r431_380
theorem cert_walk_t431 : checkHiT 431 695 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_391
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_394_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 136395 270816) 109 435 = true) := ⟨by decide +kernel⟩
theorem bf_bo_394 : testOdd (bootFracStep 48 1 220000000000 6 4 136395 270816) 109 435 = true := bf_bo_394_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def bf_bo_395_pl : PLift (testOdd (bootFracStep 48 1 220000000000 6 4 136395 270816) 21 653 = true) := ⟨by decide +kernel⟩
theorem bf_bo_395 : testOdd (bootFracStep 48 1 220000000000 6 4 136395 270816) 21 653 = true := bf_bo_395_pl.down
theorem bf_bc_396 : testOdd (bootFracStep 48 1 220000000000 6 4 136395 270816) 130 435 = true := testOdd_split_eq (by decide) (by decide) bf_bo_394 bf_bo_395
theorem pl_eb_393 : bootFrac 48 1 220000000000 6 5 435 136395 270816 = true := bootFrac_from_testOdd (by decide +kernel) (by decide +kernel) (by decide +kernel) bf_bc_396
theorem pl_h1_392 : (Nat.ble 220000000000 136395 || (bootFrac 48 1 220000000000 6 5 (433+2)) 136395 270816) = true := or_right_true pl_eb_393
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pl_h2_397_pl : PLift (powLoop 433 220000000000 (bootFrac 48 1 220000000000 6 5 (433+2)) 29 136395 270816 624 = true) := ⟨by decide +kernel⟩
theorem pl_h2_397 : powLoop 433 220000000000 (bootFrac 48 1 220000000000 6 5 (433+2)) 29 136395 270816 624 = true := pl_h2_397_pl.down
theorem cert_boot_t433 : powLoop 433 220000000000 (bootFrac 48 1 220000000000 6 5 (433+2)) 30 315 624 624 = true := powLoop_split_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) pl_h1_392 pl_h2_397
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_398_pl : PLift (testOdd (checkHiR 433) 13 435 = true) := ⟨by decide +kernel⟩
theorem ch_r433_398 : testOdd (checkHiR 433) 13 435 = true := ch_r433_398_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_399_pl : PLift (testOdd (checkHiR 433) 13 461 = true) := ⟨by decide +kernel⟩
theorem ch_r433_399 : testOdd (checkHiR 433) 13 461 = true := ch_r433_399_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_400_pl : PLift (testOdd (checkHiR 433) 11 487 = true) := ⟨by decide +kernel⟩
theorem ch_r433_400 : testOdd (checkHiR 433) 11 487 = true := ch_r433_400_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_401_pl : PLift (testOdd (checkHiR 433) 19 509 = true) := ⟨by decide +kernel⟩
theorem ch_r433_401 : testOdd (checkHiR 433) 19 509 = true := ch_r433_401_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_402_pl : PLift (testOdd (checkHiR 433) 12 547 = true) := ⟨by decide +kernel⟩
theorem ch_r433_402 : testOdd (checkHiR 433) 12 547 = true := ch_r433_402_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_403_pl : PLift (testOdd (checkHiR 433) 14 571 = true) := ⟨by decide +kernel⟩
theorem ch_r433_403 : testOdd (checkHiR 433) 14 571 = true := ch_r433_403_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_404_pl : PLift (testOdd (checkHiR 433) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r433_404 : testOdd (checkHiR 433) 7 599 = true := ch_r433_404_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_405_pl : PLift (testOdd (checkHiR 433) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r433_405 : testOdd (checkHiR 433) 9 613 = true := ch_r433_405_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_406_pl : PLift (testOdd (checkHiR 433) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r433_406 : testOdd (checkHiR 433) 8 631 = true := ch_r433_406_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_407_pl : PLift (testOdd (checkHiR 433) 7 647 = true) := ⟨by decide +kernel⟩
theorem ch_r433_407 : testOdd (checkHiR 433) 7 647 = true := ch_r433_407_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_408_pl : PLift (testOdd (checkHiR 433) 11 661 = true) := ⟨by decide +kernel⟩
theorem ch_r433_408 : testOdd (checkHiR 433) 11 661 = true := ch_r433_408_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r433_409_pl : PLift (testOdd (checkHiR 433) 6 683 = true) := ⟨by decide +kernel⟩
theorem ch_r433_409 : testOdd (checkHiR 433) 6 683 = true := ch_r433_409_pl.down
theorem ch_rc_410 : testOdd (checkHiR 433) 26 435 = true := testOdd_split_eq (by decide) (by decide) ch_r433_398 ch_r433_399
theorem ch_rc_411 : testOdd (checkHiR 433) 37 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_410 ch_r433_400
theorem ch_rc_412 : testOdd (checkHiR 433) 56 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_411 ch_r433_401
theorem ch_rc_413 : testOdd (checkHiR 433) 68 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_412 ch_r433_402
theorem ch_rc_414 : testOdd (checkHiR 433) 82 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_413 ch_r433_403
theorem ch_rc_415 : testOdd (checkHiR 433) 89 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_414 ch_r433_404
theorem ch_rc_416 : testOdd (checkHiR 433) 98 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_415 ch_r433_405
theorem ch_rc_417 : testOdd (checkHiR 433) 106 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_416 ch_r433_406
theorem ch_rc_418 : testOdd (checkHiR 433) 113 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_417 ch_r433_407
theorem ch_rc_419 : testOdd (checkHiR 433) 124 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_418 ch_r433_408
theorem ch_rc_420 : testOdd (checkHiR 433) 130 435 = true := testOdd_split_eq (by decide) (by decide) ch_rc_419 ch_r433_409
theorem cert_walk_t433 : checkHiT 433 695 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_420
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t439_pl : PLift (powLoop 439 220000000000 (bootFrac 48 1 220000000000 6 5 (439+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t439 : powLoop 439 220000000000 (bootFrac 48 1 220000000000 6 5 (439+2)) 30 315 624 624 = true := cert_boot_t439_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_421_pl : PLift (testOdd (checkHiR 439) 11 441 = true) := ⟨by decide +kernel⟩
theorem ch_r439_421 : testOdd (checkHiR 439) 11 441 = true := ch_r439_421_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_422_pl : PLift (testOdd (checkHiR 439) 14 463 = true) := ⟨by decide +kernel⟩
theorem ch_r439_422 : testOdd (checkHiR 439) 14 463 = true := ch_r439_422_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_423_pl : PLift (testOdd (checkHiR 439) 15 491 = true) := ⟨by decide +kernel⟩
theorem ch_r439_423 : testOdd (checkHiR 439) 15 491 = true := ch_r439_423_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_424_pl : PLift (testOdd (checkHiR 439) 18 521 = true) := ⟨by decide +kernel⟩
theorem ch_r439_424 : testOdd (checkHiR 439) 18 521 = true := ch_r439_424_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_425_pl : PLift (testOdd (checkHiR 439) 10 557 = true) := ⟨by decide +kernel⟩
theorem ch_r439_425 : testOdd (checkHiR 439) 10 557 = true := ch_r439_425_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_426_pl : PLift (testOdd (checkHiR 439) 11 577 = true) := ⟨by decide +kernel⟩
theorem ch_r439_426 : testOdd (checkHiR 439) 11 577 = true := ch_r439_426_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_427_pl : PLift (testOdd (checkHiR 439) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r439_427 : testOdd (checkHiR 439) 7 599 = true := ch_r439_427_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_428_pl : PLift (testOdd (checkHiR 439) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r439_428 : testOdd (checkHiR 439) 9 613 = true := ch_r439_428_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_429_pl : PLift (testOdd (checkHiR 439) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r439_429 : testOdd (checkHiR 439) 8 631 = true := ch_r439_429_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_430_pl : PLift (testOdd (checkHiR 439) 7 647 = true) := ⟨by decide +kernel⟩
theorem ch_r439_430 : testOdd (checkHiR 439) 7 647 = true := ch_r439_430_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_431_pl : PLift (testOdd (checkHiR 439) 11 661 = true) := ⟨by decide +kernel⟩
theorem ch_r439_431 : testOdd (checkHiR 439) 11 661 = true := ch_r439_431_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r439_432_pl : PLift (testOdd (checkHiR 439) 4 683 = true) := ⟨by decide +kernel⟩
theorem ch_r439_432 : testOdd (checkHiR 439) 4 683 = true := ch_r439_432_pl.down
theorem ch_rc_433 : testOdd (checkHiR 439) 25 441 = true := testOdd_split_eq (by decide) (by decide) ch_r439_421 ch_r439_422
theorem ch_rc_434 : testOdd (checkHiR 439) 40 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_433 ch_r439_423
theorem ch_rc_435 : testOdd (checkHiR 439) 58 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_434 ch_r439_424
theorem ch_rc_436 : testOdd (checkHiR 439) 68 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_435 ch_r439_425
theorem ch_rc_437 : testOdd (checkHiR 439) 79 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_436 ch_r439_426
theorem ch_rc_438 : testOdd (checkHiR 439) 86 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_437 ch_r439_427
theorem ch_rc_439 : testOdd (checkHiR 439) 95 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_438 ch_r439_428
theorem ch_rc_440 : testOdd (checkHiR 439) 103 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_439 ch_r439_429
theorem ch_rc_441 : testOdd (checkHiR 439) 110 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_440 ch_r439_430
theorem ch_rc_442 : testOdd (checkHiR 439) 121 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_441 ch_r439_431
theorem ch_rc_443 : testOdd (checkHiR 439) 125 441 = true := testOdd_split_eq (by decide) (by decide) ch_rc_442 ch_r439_432
theorem cert_walk_t439 : checkHiT 439 690 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_443
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t443_pl : PLift (powLoop 443 220000000000 (bootFrac 48 1 220000000000 6 5 (443+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t443 : powLoop 443 220000000000 (bootFrac 48 1 220000000000 6 5 (443+2)) 30 315 624 624 = true := cert_boot_t443_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_444_pl : PLift (testOdd (checkHiR 443) 11 445 = true) := ⟨by decide +kernel⟩
theorem ch_r443_444 : testOdd (checkHiR 443) 11 445 = true := ch_r443_444_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_445_pl : PLift (testOdd (checkHiR 443) 16 467 = true) := ⟨by decide +kernel⟩
theorem ch_r443_445 : testOdd (checkHiR 443) 16 467 = true := ch_r443_445_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_446_pl : PLift (testOdd (checkHiR 443) 12 499 = true) := ⟨by decide +kernel⟩
theorem ch_r443_446 : testOdd (checkHiR 443) 12 499 = true := ch_r443_446_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_447_pl : PLift (testOdd (checkHiR 443) 20 523 = true) := ⟨by decide +kernel⟩
theorem ch_r443_447 : testOdd (checkHiR 443) 20 523 = true := ch_r443_447_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_448_pl : PLift (testOdd (checkHiR 443) 12 563 = true) := ⟨by decide +kernel⟩
theorem ch_r443_448 : testOdd (checkHiR 443) 12 563 = true := ch_r443_448_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_449_pl : PLift (testOdd (checkHiR 443) 7 587 = true) := ⟨by decide +kernel⟩
theorem ch_r443_449 : testOdd (checkHiR 443) 7 587 = true := ch_r443_449_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_450_pl : PLift (testOdd (checkHiR 443) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r443_450 : testOdd (checkHiR 443) 8 601 = true := ch_r443_450_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_451_pl : PLift (testOdd (checkHiR 443) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r443_451 : testOdd (checkHiR 443) 12 617 = true := ch_r443_451_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_452_pl : PLift (testOdd (checkHiR 443) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r443_452 : testOdd (checkHiR 443) 6 641 = true := ch_r443_452_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_453_pl : PLift (testOdd (checkHiR 443) 10 653 = true) := ⟨by decide +kernel⟩
theorem ch_r443_453 : testOdd (checkHiR 443) 10 653 = true := ch_r443_453_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r443_454_pl : PLift (testOdd (checkHiR 443) 9 673 = true) := ⟨by decide +kernel⟩
theorem ch_r443_454 : testOdd (checkHiR 443) 9 673 = true := ch_r443_454_pl.down
theorem ch_rc_455 : testOdd (checkHiR 443) 27 445 = true := testOdd_split_eq (by decide) (by decide) ch_r443_444 ch_r443_445
theorem ch_rc_456 : testOdd (checkHiR 443) 39 445 = true := testOdd_split_eq (by decide) (by decide) ch_rc_455 ch_r443_446
theorem ch_rc_457 : testOdd (checkHiR 443) 59 445 = true := testOdd_split_eq (by decide) (by decide) ch_rc_456 ch_r443_447
theorem ch_rc_458 : testOdd (checkHiR 443) 71 445 = true := testOdd_split_eq (by decide) (by decide) ch_rc_457 ch_r443_448
theorem ch_rc_459 : testOdd (checkHiR 443) 78 445 = true := testOdd_split_eq (by decide) (by decide) ch_rc_458 ch_r443_449
theorem ch_rc_460 : testOdd (checkHiR 443) 86 445 = true := testOdd_split_eq (by decide) (by decide) ch_rc_459 ch_r443_450
theorem ch_rc_461 : testOdd (checkHiR 443) 98 445 = true := testOdd_split_eq (by decide) (by decide) ch_rc_460 ch_r443_451
theorem ch_rc_462 : testOdd (checkHiR 443) 104 445 = true := testOdd_split_eq (by decide) (by decide) ch_rc_461 ch_r443_452
theorem ch_rc_463 : testOdd (checkHiR 443) 114 445 = true := testOdd_split_eq (by decide) (by decide) ch_rc_462 ch_r443_453
theorem ch_rc_464 : testOdd (checkHiR 443) 123 445 = true := testOdd_split_eq (by decide) (by decide) ch_rc_463 ch_r443_454
theorem cert_walk_t443 : checkHiT 443 690 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_464
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t449_pl : PLift (powLoop 449 220000000000 (bootFrac 48 1 220000000000 6 5 (449+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t449 : powLoop 449 220000000000 (bootFrac 48 1 220000000000 6 5 (449+2)) 30 315 624 624 = true := cert_boot_t449_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_465_pl : PLift (testOdd (checkHiR 449) 14 451 = true) := ⟨by decide +kernel⟩
theorem ch_r449_465 : testOdd (checkHiR 449) 14 451 = true := ch_r449_465_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_466_pl : PLift (testOdd (checkHiR 449) 12 479 = true) := ⟨by decide +kernel⟩
theorem ch_r449_466 : testOdd (checkHiR 449) 12 479 = true := ch_r449_466_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_467_pl : PLift (testOdd (checkHiR 449) 19 503 = true) := ⟨by decide +kernel⟩
theorem ch_r449_467 : testOdd (checkHiR 449) 19 503 = true := ch_r449_467_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_468_pl : PLift (testOdd (checkHiR 449) 14 541 = true) := ⟨by decide +kernel⟩
theorem ch_r449_468 : testOdd (checkHiR 449) 14 541 = true := ch_r449_468_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_469_pl : PLift (testOdd (checkHiR 449) 10 569 = true) := ⟨by decide +kernel⟩
theorem ch_r449_469 : testOdd (checkHiR 449) 10 569 = true := ch_r449_469_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_470_pl : PLift (testOdd (checkHiR 449) 9 589 = true) := ⟨by decide +kernel⟩
theorem ch_r449_470 : testOdd (checkHiR 449) 9 589 = true := ch_r449_470_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_471_pl : PLift (testOdd (checkHiR 449) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r449_471 : testOdd (checkHiR 449) 6 607 = true := ch_r449_471_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_472_pl : PLift (testOdd (checkHiR 449) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r449_472 : testOdd (checkHiR 449) 12 619 = true := ch_r449_472_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_473_pl : PLift (testOdd (checkHiR 449) 8 643 = true) := ⟨by decide +kernel⟩
theorem ch_r449_473 : testOdd (checkHiR 449) 8 643 = true := ch_r449_473_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_474_pl : PLift (testOdd (checkHiR 449) 9 659 = true) := ⟨by decide +kernel⟩
theorem ch_r449_474 : testOdd (checkHiR 449) 9 659 = true := ch_r449_474_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r449_475_pl : PLift (testOdd (checkHiR 449) 4 677 = true) := ⟨by decide +kernel⟩
theorem ch_r449_475 : testOdd (checkHiR 449) 4 677 = true := ch_r449_475_pl.down
theorem ch_rc_476 : testOdd (checkHiR 449) 26 451 = true := testOdd_split_eq (by decide) (by decide) ch_r449_465 ch_r449_466
theorem ch_rc_477 : testOdd (checkHiR 449) 45 451 = true := testOdd_split_eq (by decide) (by decide) ch_rc_476 ch_r449_467
theorem ch_rc_478 : testOdd (checkHiR 449) 59 451 = true := testOdd_split_eq (by decide) (by decide) ch_rc_477 ch_r449_468
theorem ch_rc_479 : testOdd (checkHiR 449) 69 451 = true := testOdd_split_eq (by decide) (by decide) ch_rc_478 ch_r449_469
theorem ch_rc_480 : testOdd (checkHiR 449) 78 451 = true := testOdd_split_eq (by decide) (by decide) ch_rc_479 ch_r449_470
theorem ch_rc_481 : testOdd (checkHiR 449) 84 451 = true := testOdd_split_eq (by decide) (by decide) ch_rc_480 ch_r449_471
theorem ch_rc_482 : testOdd (checkHiR 449) 96 451 = true := testOdd_split_eq (by decide) (by decide) ch_rc_481 ch_r449_472
theorem ch_rc_483 : testOdd (checkHiR 449) 104 451 = true := testOdd_split_eq (by decide) (by decide) ch_rc_482 ch_r449_473
theorem ch_rc_484 : testOdd (checkHiR 449) 113 451 = true := testOdd_split_eq (by decide) (by decide) ch_rc_483 ch_r449_474
theorem ch_rc_485 : testOdd (checkHiR 449) 117 451 = true := testOdd_split_eq (by decide) (by decide) ch_rc_484 ch_r449_475
theorem cert_walk_t449 : checkHiT 449 685 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_485
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t457_pl : PLift (powLoop 457 220000000000 (bootFrac 48 1 220000000000 6 5 (457+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t457 : powLoop 457 220000000000 (bootFrac 48 1 220000000000 6 5 (457+2)) 30 315 624 624 = true := cert_boot_t457_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_486_pl : PLift (testOdd (checkHiR 457) 4 459 = true) := ⟨by decide +kernel⟩
theorem ch_r457_486 : testOdd (checkHiR 457) 4 459 = true := ch_r457_486_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_487_pl : PLift (testOdd (checkHiR 457) 16 467 = true) := ⟨by decide +kernel⟩
theorem ch_r457_487 : testOdd (checkHiR 457) 16 467 = true := ch_r457_487_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_488_pl : PLift (testOdd (checkHiR 457) 12 499 = true) := ⟨by decide +kernel⟩
theorem ch_r457_488 : testOdd (checkHiR 457) 12 499 = true := ch_r457_488_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_489_pl : PLift (testOdd (checkHiR 457) 20 523 = true) := ⟨by decide +kernel⟩
theorem ch_r457_489 : testOdd (checkHiR 457) 20 523 = true := ch_r457_489_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_490_pl : PLift (testOdd (checkHiR 457) 7 563 = true) := ⟨by decide +kernel⟩
theorem ch_r457_490 : testOdd (checkHiR 457) 7 563 = true := ch_r457_490_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_491_pl : PLift (testOdd (checkHiR 457) 11 577 = true) := ⟨by decide +kernel⟩
theorem ch_r457_491 : testOdd (checkHiR 457) 11 577 = true := ch_r457_491_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_492_pl : PLift (testOdd (checkHiR 457) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r457_492 : testOdd (checkHiR 457) 7 599 = true := ch_r457_492_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_493_pl : PLift (testOdd (checkHiR 457) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r457_493 : testOdd (checkHiR 457) 9 613 = true := ch_r457_493_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_494_pl : PLift (testOdd (checkHiR 457) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r457_494 : testOdd (checkHiR 457) 8 631 = true := ch_r457_494_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_495_pl : PLift (testOdd (checkHiR 457) 7 647 = true) := ⟨by decide +kernel⟩
theorem ch_r457_495 : testOdd (checkHiR 457) 7 647 = true := ch_r457_495_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_496_pl : PLift (testOdd (checkHiR 457) 11 661 = true) := ⟨by decide +kernel⟩
theorem ch_r457_496 : testOdd (checkHiR 457) 11 661 = true := ch_r457_496_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r457_497_pl : PLift (testOdd (checkHiR 457) 1 683 = true) := ⟨by decide +kernel⟩
theorem ch_r457_497 : testOdd (checkHiR 457) 1 683 = true := ch_r457_497_pl.down
theorem ch_rc_498 : testOdd (checkHiR 457) 20 459 = true := testOdd_split_eq (by decide) (by decide) ch_r457_486 ch_r457_487
theorem ch_rc_499 : testOdd (checkHiR 457) 32 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_498 ch_r457_488
theorem ch_rc_500 : testOdd (checkHiR 457) 52 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_499 ch_r457_489
theorem ch_rc_501 : testOdd (checkHiR 457) 59 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_500 ch_r457_490
theorem ch_rc_502 : testOdd (checkHiR 457) 70 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_501 ch_r457_491
theorem ch_rc_503 : testOdd (checkHiR 457) 77 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_502 ch_r457_492
theorem ch_rc_504 : testOdd (checkHiR 457) 86 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_503 ch_r457_493
theorem ch_rc_505 : testOdd (checkHiR 457) 94 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_504 ch_r457_494
theorem ch_rc_506 : testOdd (checkHiR 457) 101 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_505 ch_r457_495
theorem ch_rc_507 : testOdd (checkHiR 457) 112 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_506 ch_r457_496
theorem ch_rc_508 : testOdd (checkHiR 457) 113 459 = true := testOdd_split_eq (by decide) (by decide) ch_rc_507 ch_r457_497
theorem cert_walk_t457 : checkHiT 457 685 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_508
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t461_pl : PLift (powLoop 461 220000000000 (bootFrac 48 1 220000000000 6 5 (461+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t461 : powLoop 461 220000000000 (bootFrac 48 1 220000000000 6 5 (461+2)) 30 315 624 624 = true := cert_boot_t461_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_509_pl : PLift (testOdd (checkHiR 461) 14 463 = true) := ⟨by decide +kernel⟩
theorem ch_r461_509 : testOdd (checkHiR 461) 14 463 = true := ch_r461_509_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_510_pl : PLift (testOdd (checkHiR 461) 15 491 = true) := ⟨by decide +kernel⟩
theorem ch_r461_510 : testOdd (checkHiR 461) 15 491 = true := ch_r461_510_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_511_pl : PLift (testOdd (checkHiR 461) 18 521 = true) := ⟨by decide +kernel⟩
theorem ch_r461_511 : testOdd (checkHiR 461) 18 521 = true := ch_r461_511_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_512_pl : PLift (testOdd (checkHiR 461) 10 557 = true) := ⟨by decide +kernel⟩
theorem ch_r461_512 : testOdd (checkHiR 461) 10 557 = true := ch_r461_512_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_513_pl : PLift (testOdd (checkHiR 461) 11 577 = true) := ⟨by decide +kernel⟩
theorem ch_r461_513 : testOdd (checkHiR 461) 11 577 = true := ch_r461_513_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_514_pl : PLift (testOdd (checkHiR 461) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r461_514 : testOdd (checkHiR 461) 7 599 = true := ch_r461_514_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_515_pl : PLift (testOdd (checkHiR 461) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r461_515 : testOdd (checkHiR 461) 9 613 = true := ch_r461_515_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_516_pl : PLift (testOdd (checkHiR 461) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r461_516 : testOdd (checkHiR 461) 8 631 = true := ch_r461_516_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_517_pl : PLift (testOdd (checkHiR 461) 7 647 = true) := ⟨by decide +kernel⟩
theorem ch_r461_517 : testOdd (checkHiR 461) 7 647 = true := ch_r461_517_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r461_518_pl : PLift (testOdd (checkHiR 461) 10 661 = true) := ⟨by decide +kernel⟩
theorem ch_r461_518 : testOdd (checkHiR 461) 10 661 = true := ch_r461_518_pl.down
theorem ch_rc_519 : testOdd (checkHiR 461) 29 463 = true := testOdd_split_eq (by decide) (by decide) ch_r461_509 ch_r461_510
theorem ch_rc_520 : testOdd (checkHiR 461) 47 463 = true := testOdd_split_eq (by decide) (by decide) ch_rc_519 ch_r461_511
theorem ch_rc_521 : testOdd (checkHiR 461) 57 463 = true := testOdd_split_eq (by decide) (by decide) ch_rc_520 ch_r461_512
theorem ch_rc_522 : testOdd (checkHiR 461) 68 463 = true := testOdd_split_eq (by decide) (by decide) ch_rc_521 ch_r461_513
theorem ch_rc_523 : testOdd (checkHiR 461) 75 463 = true := testOdd_split_eq (by decide) (by decide) ch_rc_522 ch_r461_514
theorem ch_rc_524 : testOdd (checkHiR 461) 84 463 = true := testOdd_split_eq (by decide) (by decide) ch_rc_523 ch_r461_515
theorem ch_rc_525 : testOdd (checkHiR 461) 92 463 = true := testOdd_split_eq (by decide) (by decide) ch_rc_524 ch_r461_516
theorem ch_rc_526 : testOdd (checkHiR 461) 99 463 = true := testOdd_split_eq (by decide) (by decide) ch_rc_525 ch_r461_517
theorem ch_rc_527 : testOdd (checkHiR 461) 109 463 = true := testOdd_split_eq (by decide) (by decide) ch_rc_526 ch_r461_518
theorem cert_walk_t461 : checkHiT 461 680 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_527
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t463_pl : PLift (powLoop 463 220000000000 (bootFrac 48 1 220000000000 6 5 (463+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t463 : powLoop 463 220000000000 (bootFrac 48 1 220000000000 6 5 (463+2)) 30 315 624 624 = true := cert_boot_t463_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_528_pl : PLift (testOdd (checkHiR 463) 17 465 = true) := ⟨by decide +kernel⟩
theorem ch_r463_528 : testOdd (checkHiR 463) 17 465 = true := ch_r463_528_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_529_pl : PLift (testOdd (checkHiR 463) 12 499 = true) := ⟨by decide +kernel⟩
theorem ch_r463_529 : testOdd (checkHiR 463) 12 499 = true := ch_r463_529_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_530_pl : PLift (testOdd (checkHiR 463) 20 523 = true) := ⟨by decide +kernel⟩
theorem ch_r463_530 : testOdd (checkHiR 463) 20 523 = true := ch_r463_530_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_531_pl : PLift (testOdd (checkHiR 463) 7 563 = true) := ⟨by decide +kernel⟩
theorem ch_r463_531 : testOdd (checkHiR 463) 7 563 = true := ch_r463_531_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_532_pl : PLift (testOdd (checkHiR 463) 11 577 = true) := ⟨by decide +kernel⟩
theorem ch_r463_532 : testOdd (checkHiR 463) 11 577 = true := ch_r463_532_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_533_pl : PLift (testOdd (checkHiR 463) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r463_533 : testOdd (checkHiR 463) 7 599 = true := ch_r463_533_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_534_pl : PLift (testOdd (checkHiR 463) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r463_534 : testOdd (checkHiR 463) 9 613 = true := ch_r463_534_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_535_pl : PLift (testOdd (checkHiR 463) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r463_535 : testOdd (checkHiR 463) 8 631 = true := ch_r463_535_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_536_pl : PLift (testOdd (checkHiR 463) 7 647 = true) := ⟨by decide +kernel⟩
theorem ch_r463_536 : testOdd (checkHiR 463) 7 647 = true := ch_r463_536_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r463_537_pl : PLift (testOdd (checkHiR 463) 10 661 = true) := ⟨by decide +kernel⟩
theorem ch_r463_537 : testOdd (checkHiR 463) 10 661 = true := ch_r463_537_pl.down
theorem ch_rc_538 : testOdd (checkHiR 463) 29 465 = true := testOdd_split_eq (by decide) (by decide) ch_r463_528 ch_r463_529
theorem ch_rc_539 : testOdd (checkHiR 463) 49 465 = true := testOdd_split_eq (by decide) (by decide) ch_rc_538 ch_r463_530
theorem ch_rc_540 : testOdd (checkHiR 463) 56 465 = true := testOdd_split_eq (by decide) (by decide) ch_rc_539 ch_r463_531
theorem ch_rc_541 : testOdd (checkHiR 463) 67 465 = true := testOdd_split_eq (by decide) (by decide) ch_rc_540 ch_r463_532
theorem ch_rc_542 : testOdd (checkHiR 463) 74 465 = true := testOdd_split_eq (by decide) (by decide) ch_rc_541 ch_r463_533
theorem ch_rc_543 : testOdd (checkHiR 463) 83 465 = true := testOdd_split_eq (by decide) (by decide) ch_rc_542 ch_r463_534
theorem ch_rc_544 : testOdd (checkHiR 463) 91 465 = true := testOdd_split_eq (by decide) (by decide) ch_rc_543 ch_r463_535
theorem ch_rc_545 : testOdd (checkHiR 463) 98 465 = true := testOdd_split_eq (by decide) (by decide) ch_rc_544 ch_r463_536
theorem ch_rc_546 : testOdd (checkHiR 463) 108 465 = true := testOdd_split_eq (by decide) (by decide) ch_rc_545 ch_r463_537
theorem cert_walk_t463 : checkHiT 463 680 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_546
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t467_pl : PLift (powLoop 467 220000000000 (bootFrac 48 1 220000000000 6 5 (467+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t467 : powLoop 467 220000000000 (bootFrac 48 1 220000000000 6 5 (467+2)) 30 315 624 624 = true := cert_boot_t467_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_547_pl : PLift (testOdd (checkHiR 467) 17 469 = true) := ⟨by decide +kernel⟩
theorem ch_r467_547 : testOdd (checkHiR 467) 17 469 = true := ch_r467_547_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_548_pl : PLift (testOdd (checkHiR 467) 19 503 = true) := ⟨by decide +kernel⟩
theorem ch_r467_548 : testOdd (checkHiR 467) 19 503 = true := ch_r467_548_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_549_pl : PLift (testOdd (checkHiR 467) 14 541 = true) := ⟨by decide +kernel⟩
theorem ch_r467_549 : testOdd (checkHiR 467) 14 541 = true := ch_r467_549_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_550_pl : PLift (testOdd (checkHiR 467) 9 569 = true) := ⟨by decide +kernel⟩
theorem ch_r467_550 : testOdd (checkHiR 467) 9 569 = true := ch_r467_550_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_551_pl : PLift (testOdd (checkHiR 467) 7 587 = true) := ⟨by decide +kernel⟩
theorem ch_r467_551 : testOdd (checkHiR 467) 7 587 = true := ch_r467_551_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_552_pl : PLift (testOdd (checkHiR 467) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r467_552 : testOdd (checkHiR 467) 8 601 = true := ch_r467_552_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_553_pl : PLift (testOdd (checkHiR 467) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r467_553 : testOdd (checkHiR 467) 12 617 = true := ch_r467_553_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_554_pl : PLift (testOdd (checkHiR 467) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r467_554 : testOdd (checkHiR 467) 6 641 = true := ch_r467_554_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_555_pl : PLift (testOdd (checkHiR 467) 10 653 = true) := ⟨by decide +kernel⟩
theorem ch_r467_555 : testOdd (checkHiR 467) 10 653 = true := ch_r467_555_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r467_556_pl : PLift (testOdd (checkHiR 467) 4 673 = true) := ⟨by decide +kernel⟩
theorem ch_r467_556 : testOdd (checkHiR 467) 4 673 = true := ch_r467_556_pl.down
theorem ch_rc_557 : testOdd (checkHiR 467) 36 469 = true := testOdd_split_eq (by decide) (by decide) ch_r467_547 ch_r467_548
theorem ch_rc_558 : testOdd (checkHiR 467) 50 469 = true := testOdd_split_eq (by decide) (by decide) ch_rc_557 ch_r467_549
theorem ch_rc_559 : testOdd (checkHiR 467) 59 469 = true := testOdd_split_eq (by decide) (by decide) ch_rc_558 ch_r467_550
theorem ch_rc_560 : testOdd (checkHiR 467) 66 469 = true := testOdd_split_eq (by decide) (by decide) ch_rc_559 ch_r467_551
theorem ch_rc_561 : testOdd (checkHiR 467) 74 469 = true := testOdd_split_eq (by decide) (by decide) ch_rc_560 ch_r467_552
theorem ch_rc_562 : testOdd (checkHiR 467) 86 469 = true := testOdd_split_eq (by decide) (by decide) ch_rc_561 ch_r467_553
theorem ch_rc_563 : testOdd (checkHiR 467) 92 469 = true := testOdd_split_eq (by decide) (by decide) ch_rc_562 ch_r467_554
theorem ch_rc_564 : testOdd (checkHiR 467) 102 469 = true := testOdd_split_eq (by decide) (by decide) ch_rc_563 ch_r467_555
theorem ch_rc_565 : testOdd (checkHiR 467) 106 469 = true := testOdd_split_eq (by decide) (by decide) ch_rc_564 ch_r467_556
theorem cert_walk_t467 : checkHiT 467 680 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_565
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t479_pl : PLift (powLoop 479 220000000000 (bootFrac 48 1 220000000000 6 5 (479+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t479 : powLoop 479 220000000000 (bootFrac 48 1 220000000000 6 5 (479+2)) 30 315 624 624 = true := cert_boot_t479_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_566_pl : PLift (testOdd (checkHiR 479) 14 481 = true) := ⟨by decide +kernel⟩
theorem ch_r479_566 : testOdd (checkHiR 479) 14 481 = true := ch_r479_566_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_567_pl : PLift (testOdd (checkHiR 479) 19 509 = true) := ⟨by decide +kernel⟩
theorem ch_r479_567 : testOdd (checkHiR 479) 19 509 = true := ch_r479_567_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_568_pl : PLift (testOdd (checkHiR 479) 11 547 = true) := ⟨by decide +kernel⟩
theorem ch_r479_568 : testOdd (checkHiR 479) 11 547 = true := ch_r479_568_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_569_pl : PLift (testOdd (checkHiR 479) 9 569 = true) := ⟨by decide +kernel⟩
theorem ch_r479_569 : testOdd (checkHiR 479) 9 569 = true := ch_r479_569_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_570_pl : PLift (testOdd (checkHiR 479) 7 587 = true) := ⟨by decide +kernel⟩
theorem ch_r479_570 : testOdd (checkHiR 479) 7 587 = true := ch_r479_570_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_571_pl : PLift (testOdd (checkHiR 479) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r479_571 : testOdd (checkHiR 479) 8 601 = true := ch_r479_571_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_572_pl : PLift (testOdd (checkHiR 479) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r479_572 : testOdd (checkHiR 479) 12 617 = true := ch_r479_572_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_573_pl : PLift (testOdd (checkHiR 479) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r479_573 : testOdd (checkHiR 479) 6 641 = true := ch_r479_573_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_574_pl : PLift (testOdd (checkHiR 479) 10 653 = true) := ⟨by decide +kernel⟩
theorem ch_r479_574 : testOdd (checkHiR 479) 10 653 = true := ch_r479_574_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r479_575_pl : PLift (testOdd (checkHiR 479) 1 673 = true) := ⟨by decide +kernel⟩
theorem ch_r479_575 : testOdd (checkHiR 479) 1 673 = true := ch_r479_575_pl.down
theorem ch_rc_576 : testOdd (checkHiR 479) 33 481 = true := testOdd_split_eq (by decide) (by decide) ch_r479_566 ch_r479_567
theorem ch_rc_577 : testOdd (checkHiR 479) 44 481 = true := testOdd_split_eq (by decide) (by decide) ch_rc_576 ch_r479_568
theorem ch_rc_578 : testOdd (checkHiR 479) 53 481 = true := testOdd_split_eq (by decide) (by decide) ch_rc_577 ch_r479_569
theorem ch_rc_579 : testOdd (checkHiR 479) 60 481 = true := testOdd_split_eq (by decide) (by decide) ch_rc_578 ch_r479_570
theorem ch_rc_580 : testOdd (checkHiR 479) 68 481 = true := testOdd_split_eq (by decide) (by decide) ch_rc_579 ch_r479_571
theorem ch_rc_581 : testOdd (checkHiR 479) 80 481 = true := testOdd_split_eq (by decide) (by decide) ch_rc_580 ch_r479_572
theorem ch_rc_582 : testOdd (checkHiR 479) 86 481 = true := testOdd_split_eq (by decide) (by decide) ch_rc_581 ch_r479_573
theorem ch_rc_583 : testOdd (checkHiR 479) 96 481 = true := testOdd_split_eq (by decide) (by decide) ch_rc_582 ch_r479_574
theorem ch_rc_584 : testOdd (checkHiR 479) 97 481 = true := testOdd_split_eq (by decide) (by decide) ch_rc_583 ch_r479_575
theorem cert_walk_t479 : checkHiT 479 675 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_584
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t487_pl : PLift (powLoop 487 220000000000 (bootFrac 48 1 220000000000 6 5 (487+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t487 : powLoop 487 220000000000 (bootFrac 48 1 220000000000 6 5 (487+2)) 30 315 624 624 = true := cert_boot_t487_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r487_585_pl : PLift (testOdd (checkHiR 487) 16 489 = true) := ⟨by decide +kernel⟩
theorem ch_r487_585 : testOdd (checkHiR 487) 16 489 = true := ch_r487_585_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r487_586_pl : PLift (testOdd (checkHiR 487) 18 521 = true) := ⟨by decide +kernel⟩
theorem ch_r487_586 : testOdd (checkHiR 487) 18 521 = true := ch_r487_586_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r487_587_pl : PLift (testOdd (checkHiR 487) 7 557 = true) := ⟨by decide +kernel⟩
theorem ch_r487_587 : testOdd (checkHiR 487) 7 557 = true := ch_r487_587_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r487_588_pl : PLift (testOdd (checkHiR 487) 11 571 = true) := ⟨by decide +kernel⟩
theorem ch_r487_588 : testOdd (checkHiR 487) 11 571 = true := ch_r487_588_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r487_589_pl : PLift (testOdd (checkHiR 487) 7 593 = true) := ⟨by decide +kernel⟩
theorem ch_r487_589 : testOdd (checkHiR 487) 7 593 = true := ch_r487_589_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r487_590_pl : PLift (testOdd (checkHiR 487) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r487_590 : testOdd (checkHiR 487) 6 607 = true := ch_r487_590_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r487_591_pl : PLift (testOdd (checkHiR 487) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r487_591 : testOdd (checkHiR 487) 12 619 = true := ch_r487_591_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r487_592_pl : PLift (testOdd (checkHiR 487) 8 643 = true) := ⟨by decide +kernel⟩
theorem ch_r487_592 : testOdd (checkHiR 487) 8 643 = true := ch_r487_592_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r487_593_pl : PLift (testOdd (checkHiR 487) 6 659 = true) := ⟨by decide +kernel⟩
theorem ch_r487_593 : testOdd (checkHiR 487) 6 659 = true := ch_r487_593_pl.down
theorem ch_rc_594 : testOdd (checkHiR 487) 34 489 = true := testOdd_split_eq (by decide) (by decide) ch_r487_585 ch_r487_586
theorem ch_rc_595 : testOdd (checkHiR 487) 41 489 = true := testOdd_split_eq (by decide) (by decide) ch_rc_594 ch_r487_587
theorem ch_rc_596 : testOdd (checkHiR 487) 52 489 = true := testOdd_split_eq (by decide) (by decide) ch_rc_595 ch_r487_588
theorem ch_rc_597 : testOdd (checkHiR 487) 59 489 = true := testOdd_split_eq (by decide) (by decide) ch_rc_596 ch_r487_589
theorem ch_rc_598 : testOdd (checkHiR 487) 65 489 = true := testOdd_split_eq (by decide) (by decide) ch_rc_597 ch_r487_590
theorem ch_rc_599 : testOdd (checkHiR 487) 77 489 = true := testOdd_split_eq (by decide) (by decide) ch_rc_598 ch_r487_591
theorem ch_rc_600 : testOdd (checkHiR 487) 85 489 = true := testOdd_split_eq (by decide) (by decide) ch_rc_599 ch_r487_592
theorem ch_rc_601 : testOdd (checkHiR 487) 91 489 = true := testOdd_split_eq (by decide) (by decide) ch_rc_600 ch_r487_593
theorem cert_walk_t487 : checkHiT 487 670 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_601
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t491_pl : PLift (powLoop 491 220000000000 (bootFrac 48 1 220000000000 6 5 (491+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t491 : powLoop 491 220000000000 (bootFrac 48 1 220000000000 6 5 (491+2)) 30 315 624 624 = true := cert_boot_t491_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r491_602_pl : PLift (testOdd (checkHiR 491) 15 493 = true) := ⟨by decide +kernel⟩
theorem ch_r491_602 : testOdd (checkHiR 491) 15 493 = true := ch_r491_602_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r491_603_pl : PLift (testOdd (checkHiR 491) 20 523 = true) := ⟨by decide +kernel⟩
theorem ch_r491_603 : testOdd (checkHiR 491) 20 523 = true := ch_r491_603_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r491_604_pl : PLift (testOdd (checkHiR 491) 7 563 = true) := ⟨by decide +kernel⟩
theorem ch_r491_604 : testOdd (checkHiR 491) 7 563 = true := ch_r491_604_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r491_605_pl : PLift (testOdd (checkHiR 491) 11 577 = true) := ⟨by decide +kernel⟩
theorem ch_r491_605 : testOdd (checkHiR 491) 11 577 = true := ch_r491_605_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r491_606_pl : PLift (testOdd (checkHiR 491) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r491_606 : testOdd (checkHiR 491) 7 599 = true := ch_r491_606_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r491_607_pl : PLift (testOdd (checkHiR 491) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r491_607 : testOdd (checkHiR 491) 9 613 = true := ch_r491_607_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r491_608_pl : PLift (testOdd (checkHiR 491) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r491_608 : testOdd (checkHiR 491) 8 631 = true := ch_r491_608_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r491_609_pl : PLift (testOdd (checkHiR 491) 7 647 = true) := ⟨by decide +kernel⟩
theorem ch_r491_609 : testOdd (checkHiR 491) 7 647 = true := ch_r491_609_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r491_610_pl : PLift (testOdd (checkHiR 491) 5 661 = true) := ⟨by decide +kernel⟩
theorem ch_r491_610 : testOdd (checkHiR 491) 5 661 = true := ch_r491_610_pl.down
theorem ch_rc_611 : testOdd (checkHiR 491) 35 493 = true := testOdd_split_eq (by decide) (by decide) ch_r491_602 ch_r491_603
theorem ch_rc_612 : testOdd (checkHiR 491) 42 493 = true := testOdd_split_eq (by decide) (by decide) ch_rc_611 ch_r491_604
theorem ch_rc_613 : testOdd (checkHiR 491) 53 493 = true := testOdd_split_eq (by decide) (by decide) ch_rc_612 ch_r491_605
theorem ch_rc_614 : testOdd (checkHiR 491) 60 493 = true := testOdd_split_eq (by decide) (by decide) ch_rc_613 ch_r491_606
theorem ch_rc_615 : testOdd (checkHiR 491) 69 493 = true := testOdd_split_eq (by decide) (by decide) ch_rc_614 ch_r491_607
theorem ch_rc_616 : testOdd (checkHiR 491) 77 493 = true := testOdd_split_eq (by decide) (by decide) ch_rc_615 ch_r491_608
theorem ch_rc_617 : testOdd (checkHiR 491) 84 493 = true := testOdd_split_eq (by decide) (by decide) ch_rc_616 ch_r491_609
theorem ch_rc_618 : testOdd (checkHiR 491) 89 493 = true := testOdd_split_eq (by decide) (by decide) ch_rc_617 ch_r491_610
theorem cert_walk_t491 : checkHiT 491 670 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_618
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t499_pl : PLift (powLoop 499 220000000000 (bootFrac 48 1 220000000000 6 5 (499+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t499 : powLoop 499 220000000000 (bootFrac 48 1 220000000000 6 5 (499+2)) 30 315 624 624 = true := cert_boot_t499_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r499_619_pl : PLift (testOdd (checkHiR 499) 20 501 = true) := ⟨by decide +kernel⟩
theorem ch_r499_619 : testOdd (checkHiR 499) 20 501 = true := ch_r499_619_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r499_620_pl : PLift (testOdd (checkHiR 499) 14 541 = true) := ⟨by decide +kernel⟩
theorem ch_r499_620 : testOdd (checkHiR 499) 14 541 = true := ch_r499_620_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r499_621_pl : PLift (testOdd (checkHiR 499) 9 569 = true) := ⟨by decide +kernel⟩
theorem ch_r499_621 : testOdd (checkHiR 499) 9 569 = true := ch_r499_621_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r499_622_pl : PLift (testOdd (checkHiR 499) 7 587 = true) := ⟨by decide +kernel⟩
theorem ch_r499_622 : testOdd (checkHiR 499) 7 587 = true := ch_r499_622_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r499_623_pl : PLift (testOdd (checkHiR 499) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r499_623 : testOdd (checkHiR 499) 8 601 = true := ch_r499_623_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r499_624_pl : PLift (testOdd (checkHiR 499) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r499_624 : testOdd (checkHiR 499) 12 617 = true := ch_r499_624_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r499_625_pl : PLift (testOdd (checkHiR 499) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r499_625 : testOdd (checkHiR 499) 6 641 = true := ch_r499_625_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r499_626_pl : PLift (testOdd (checkHiR 499) 6 653 = true) := ⟨by decide +kernel⟩
theorem ch_r499_626 : testOdd (checkHiR 499) 6 653 = true := ch_r499_626_pl.down
theorem ch_rc_627 : testOdd (checkHiR 499) 34 501 = true := testOdd_split_eq (by decide) (by decide) ch_r499_619 ch_r499_620
theorem ch_rc_628 : testOdd (checkHiR 499) 43 501 = true := testOdd_split_eq (by decide) (by decide) ch_rc_627 ch_r499_621
theorem ch_rc_629 : testOdd (checkHiR 499) 50 501 = true := testOdd_split_eq (by decide) (by decide) ch_rc_628 ch_r499_622
theorem ch_rc_630 : testOdd (checkHiR 499) 58 501 = true := testOdd_split_eq (by decide) (by decide) ch_rc_629 ch_r499_623
theorem ch_rc_631 : testOdd (checkHiR 499) 70 501 = true := testOdd_split_eq (by decide) (by decide) ch_rc_630 ch_r499_624
theorem ch_rc_632 : testOdd (checkHiR 499) 76 501 = true := testOdd_split_eq (by decide) (by decide) ch_rc_631 ch_r499_625
theorem ch_rc_633 : testOdd (checkHiR 499) 82 501 = true := testOdd_split_eq (by decide) (by decide) ch_rc_632 ch_r499_626
theorem cert_walk_t499 : checkHiT 499 665 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_633
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t503_pl : PLift (powLoop 503 220000000000 (bootFrac 48 1 220000000000 6 5 (503+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t503 : powLoop 503 220000000000 (bootFrac 48 1 220000000000 6 5 (503+2)) 30 315 624 624 = true := cert_boot_t503_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r503_634_pl : PLift (testOdd (checkHiR 503) 21 505 = true) := ⟨by decide +kernel⟩
theorem ch_r503_634 : testOdd (checkHiR 503) 21 505 = true := ch_r503_634_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r503_635_pl : PLift (testOdd (checkHiR 503) 11 547 = true) := ⟨by decide +kernel⟩
theorem ch_r503_635 : testOdd (checkHiR 503) 11 547 = true := ch_r503_635_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r503_636_pl : PLift (testOdd (checkHiR 503) 9 569 = true) := ⟨by decide +kernel⟩
theorem ch_r503_636 : testOdd (checkHiR 503) 9 569 = true := ch_r503_636_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r503_637_pl : PLift (testOdd (checkHiR 503) 7 587 = true) := ⟨by decide +kernel⟩
theorem ch_r503_637 : testOdd (checkHiR 503) 7 587 = true := ch_r503_637_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r503_638_pl : PLift (testOdd (checkHiR 503) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r503_638 : testOdd (checkHiR 503) 8 601 = true := ch_r503_638_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r503_639_pl : PLift (testOdd (checkHiR 503) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r503_639 : testOdd (checkHiR 503) 12 617 = true := ch_r503_639_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r503_640_pl : PLift (testOdd (checkHiR 503) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r503_640 : testOdd (checkHiR 503) 6 641 = true := ch_r503_640_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r503_641_pl : PLift (testOdd (checkHiR 503) 6 653 = true) := ⟨by decide +kernel⟩
theorem ch_r503_641 : testOdd (checkHiR 503) 6 653 = true := ch_r503_641_pl.down
theorem ch_rc_642 : testOdd (checkHiR 503) 32 505 = true := testOdd_split_eq (by decide) (by decide) ch_r503_634 ch_r503_635
theorem ch_rc_643 : testOdd (checkHiR 503) 41 505 = true := testOdd_split_eq (by decide) (by decide) ch_rc_642 ch_r503_636
theorem ch_rc_644 : testOdd (checkHiR 503) 48 505 = true := testOdd_split_eq (by decide) (by decide) ch_rc_643 ch_r503_637
theorem ch_rc_645 : testOdd (checkHiR 503) 56 505 = true := testOdd_split_eq (by decide) (by decide) ch_rc_644 ch_r503_638
theorem ch_rc_646 : testOdd (checkHiR 503) 68 505 = true := testOdd_split_eq (by decide) (by decide) ch_rc_645 ch_r503_639
theorem ch_rc_647 : testOdd (checkHiR 503) 74 505 = true := testOdd_split_eq (by decide) (by decide) ch_rc_646 ch_r503_640
theorem ch_rc_648 : testOdd (checkHiR 503) 80 505 = true := testOdd_split_eq (by decide) (by decide) ch_rc_647 ch_r503_641
theorem cert_walk_t503 : checkHiT 503 665 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_648
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t509_pl : PLift (powLoop 509 220000000000 (bootFrac 48 1 220000000000 6 5 (509+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t509 : powLoop 509 220000000000 (bootFrac 48 1 220000000000 6 5 (509+2)) 30 315 624 624 = true := cert_boot_t509_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r509_649_pl : PLift (testOdd (checkHiR 509) 23 511 = true) := ⟨by decide +kernel⟩
theorem ch_r509_649 : testOdd (checkHiR 509) 23 511 = true := ch_r509_649_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r509_650_pl : PLift (testOdd (checkHiR 509) 7 557 = true) := ⟨by decide +kernel⟩
theorem ch_r509_650 : testOdd (checkHiR 509) 7 557 = true := ch_r509_650_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r509_651_pl : PLift (testOdd (checkHiR 509) 11 571 = true) := ⟨by decide +kernel⟩
theorem ch_r509_651 : testOdd (checkHiR 509) 11 571 = true := ch_r509_651_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r509_652_pl : PLift (testOdd (checkHiR 509) 7 593 = true) := ⟨by decide +kernel⟩
theorem ch_r509_652 : testOdd (checkHiR 509) 7 593 = true := ch_r509_652_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r509_653_pl : PLift (testOdd (checkHiR 509) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r509_653 : testOdd (checkHiR 509) 6 607 = true := ch_r509_653_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r509_654_pl : PLift (testOdd (checkHiR 509) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r509_654 : testOdd (checkHiR 509) 12 619 = true := ch_r509_654_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r509_655_pl : PLift (testOdd (checkHiR 509) 8 643 = true) := ⟨by decide +kernel⟩
theorem ch_r509_655 : testOdd (checkHiR 509) 8 643 = true := ch_r509_655_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r509_656_pl : PLift (testOdd (checkHiR 509) 3 659 = true) := ⟨by decide +kernel⟩
theorem ch_r509_656 : testOdd (checkHiR 509) 3 659 = true := ch_r509_656_pl.down
theorem ch_rc_657 : testOdd (checkHiR 509) 30 511 = true := testOdd_split_eq (by decide) (by decide) ch_r509_649 ch_r509_650
theorem ch_rc_658 : testOdd (checkHiR 509) 41 511 = true := testOdd_split_eq (by decide) (by decide) ch_rc_657 ch_r509_651
theorem ch_rc_659 : testOdd (checkHiR 509) 48 511 = true := testOdd_split_eq (by decide) (by decide) ch_rc_658 ch_r509_652
theorem ch_rc_660 : testOdd (checkHiR 509) 54 511 = true := testOdd_split_eq (by decide) (by decide) ch_rc_659 ch_r509_653
theorem ch_rc_661 : testOdd (checkHiR 509) 66 511 = true := testOdd_split_eq (by decide) (by decide) ch_rc_660 ch_r509_654
theorem ch_rc_662 : testOdd (checkHiR 509) 74 511 = true := testOdd_split_eq (by decide) (by decide) ch_rc_661 ch_r509_655
theorem ch_rc_663 : testOdd (checkHiR 509) 77 511 = true := testOdd_split_eq (by decide) (by decide) ch_rc_662 ch_r509_656
theorem cert_walk_t509 : checkHiT 509 665 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_663
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t521_pl : PLift (powLoop 521 220000000000 (bootFrac 48 1 220000000000 6 5 (521+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t521 : powLoop 521 220000000000 (bootFrac 48 1 220000000000 6 5 (521+2)) 30 315 624 624 = true := cert_boot_t521_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r521_664_pl : PLift (testOdd (checkHiR 521) 20 523 = true) := ⟨by decide +kernel⟩
theorem ch_r521_664 : testOdd (checkHiR 521) 20 523 = true := ch_r521_664_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r521_665_pl : PLift (testOdd (checkHiR 521) 7 563 = true) := ⟨by decide +kernel⟩
theorem ch_r521_665 : testOdd (checkHiR 521) 7 563 = true := ch_r521_665_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r521_666_pl : PLift (testOdd (checkHiR 521) 11 577 = true) := ⟨by decide +kernel⟩
theorem ch_r521_666 : testOdd (checkHiR 521) 11 577 = true := ch_r521_666_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r521_667_pl : PLift (testOdd (checkHiR 521) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r521_667 : testOdd (checkHiR 521) 7 599 = true := ch_r521_667_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r521_668_pl : PLift (testOdd (checkHiR 521) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r521_668 : testOdd (checkHiR 521) 9 613 = true := ch_r521_668_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r521_669_pl : PLift (testOdd (checkHiR 521) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r521_669 : testOdd (checkHiR 521) 8 631 = true := ch_r521_669_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r521_670_pl : PLift (testOdd (checkHiR 521) 7 647 = true) := ⟨by decide +kernel⟩
theorem ch_r521_670 : testOdd (checkHiR 521) 7 647 = true := ch_r521_670_pl.down
theorem ch_rc_671 : testOdd (checkHiR 521) 27 523 = true := testOdd_split_eq (by decide) (by decide) ch_r521_664 ch_r521_665
theorem ch_rc_672 : testOdd (checkHiR 521) 38 523 = true := testOdd_split_eq (by decide) (by decide) ch_rc_671 ch_r521_666
theorem ch_rc_673 : testOdd (checkHiR 521) 45 523 = true := testOdd_split_eq (by decide) (by decide) ch_rc_672 ch_r521_667
theorem ch_rc_674 : testOdd (checkHiR 521) 54 523 = true := testOdd_split_eq (by decide) (by decide) ch_rc_673 ch_r521_668
theorem ch_rc_675 : testOdd (checkHiR 521) 62 523 = true := testOdd_split_eq (by decide) (by decide) ch_rc_674 ch_r521_669
theorem ch_rc_676 : testOdd (checkHiR 521) 69 523 = true := testOdd_split_eq (by decide) (by decide) ch_rc_675 ch_r521_670
theorem cert_walk_t521 : checkHiT 521 660 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_676
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t523_pl : PLift (powLoop 523 220000000000 (bootFrac 48 1 220000000000 6 5 (523+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t523 : powLoop 523 220000000000 (bootFrac 48 1 220000000000 6 5 (523+2)) 30 315 624 624 = true := cert_boot_t523_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r523_677_pl : PLift (testOdd (checkHiR 523) 19 525 = true) := ⟨by decide +kernel⟩
theorem ch_r523_677 : testOdd (checkHiR 523) 19 525 = true := ch_r523_677_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r523_678_pl : PLift (testOdd (checkHiR 523) 7 563 = true) := ⟨by decide +kernel⟩
theorem ch_r523_678 : testOdd (checkHiR 523) 7 563 = true := ch_r523_678_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r523_679_pl : PLift (testOdd (checkHiR 523) 11 577 = true) := ⟨by decide +kernel⟩
theorem ch_r523_679 : testOdd (checkHiR 523) 11 577 = true := ch_r523_679_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r523_680_pl : PLift (testOdd (checkHiR 523) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r523_680 : testOdd (checkHiR 523) 7 599 = true := ch_r523_680_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r523_681_pl : PLift (testOdd (checkHiR 523) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r523_681 : testOdd (checkHiR 523) 9 613 = true := ch_r523_681_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r523_682_pl : PLift (testOdd (checkHiR 523) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r523_682 : testOdd (checkHiR 523) 8 631 = true := ch_r523_682_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r523_683_pl : PLift (testOdd (checkHiR 523) 7 647 = true) := ⟨by decide +kernel⟩
theorem ch_r523_683 : testOdd (checkHiR 523) 7 647 = true := ch_r523_683_pl.down
theorem ch_rc_684 : testOdd (checkHiR 523) 26 525 = true := testOdd_split_eq (by decide) (by decide) ch_r523_677 ch_r523_678
theorem ch_rc_685 : testOdd (checkHiR 523) 37 525 = true := testOdd_split_eq (by decide) (by decide) ch_rc_684 ch_r523_679
theorem ch_rc_686 : testOdd (checkHiR 523) 44 525 = true := testOdd_split_eq (by decide) (by decide) ch_rc_685 ch_r523_680
theorem ch_rc_687 : testOdd (checkHiR 523) 53 525 = true := testOdd_split_eq (by decide) (by decide) ch_rc_686 ch_r523_681
theorem ch_rc_688 : testOdd (checkHiR 523) 61 525 = true := testOdd_split_eq (by decide) (by decide) ch_rc_687 ch_r523_682
theorem ch_rc_689 : testOdd (checkHiR 523) 68 525 = true := testOdd_split_eq (by decide) (by decide) ch_rc_688 ch_r523_683
theorem cert_walk_t523 : checkHiT 523 660 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_689
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t541_pl : PLift (powLoop 541 220000000000 (bootFrac 48 1 220000000000 6 5 (541+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t541 : powLoop 541 220000000000 (bootFrac 48 1 220000000000 6 5 (541+2)) 30 315 624 624 = true := cert_boot_t541_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r541_690_pl : PLift (testOdd (checkHiR 541) 13 543 = true) := ⟨by decide +kernel⟩
theorem ch_r541_690 : testOdd (checkHiR 541) 13 543 = true := ch_r541_690_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r541_691_pl : PLift (testOdd (checkHiR 541) 9 569 = true) := ⟨by decide +kernel⟩
theorem ch_r541_691 : testOdd (checkHiR 541) 9 569 = true := ch_r541_691_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r541_692_pl : PLift (testOdd (checkHiR 541) 7 587 = true) := ⟨by decide +kernel⟩
theorem ch_r541_692 : testOdd (checkHiR 541) 7 587 = true := ch_r541_692_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r541_693_pl : PLift (testOdd (checkHiR 541) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r541_693 : testOdd (checkHiR 541) 8 601 = true := ch_r541_693_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r541_694_pl : PLift (testOdd (checkHiR 541) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r541_694 : testOdd (checkHiR 541) 12 617 = true := ch_r541_694_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r541_695_pl : PLift (testOdd (checkHiR 541) 6 641 = true) := ⟨by decide +kernel⟩
theorem ch_r541_695 : testOdd (checkHiR 541) 6 641 = true := ch_r541_695_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r541_696_pl : PLift (testOdd (checkHiR 541) 1 653 = true) := ⟨by decide +kernel⟩
theorem ch_r541_696 : testOdd (checkHiR 541) 1 653 = true := ch_r541_696_pl.down
theorem ch_rc_697 : testOdd (checkHiR 541) 22 543 = true := testOdd_split_eq (by decide) (by decide) ch_r541_690 ch_r541_691
theorem ch_rc_698 : testOdd (checkHiR 541) 29 543 = true := testOdd_split_eq (by decide) (by decide) ch_rc_697 ch_r541_692
theorem ch_rc_699 : testOdd (checkHiR 541) 37 543 = true := testOdd_split_eq (by decide) (by decide) ch_rc_698 ch_r541_693
theorem ch_rc_700 : testOdd (checkHiR 541) 49 543 = true := testOdd_split_eq (by decide) (by decide) ch_rc_699 ch_r541_694
theorem ch_rc_701 : testOdd (checkHiR 541) 55 543 = true := testOdd_split_eq (by decide) (by decide) ch_rc_700 ch_r541_695
theorem ch_rc_702 : testOdd (checkHiR 541) 56 543 = true := testOdd_split_eq (by decide) (by decide) ch_rc_701 ch_r541_696
theorem cert_walk_t541 : checkHiT 541 655 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_702
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t547_pl : PLift (powLoop 547 220000000000 (bootFrac 48 1 220000000000 6 5 (547+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t547 : powLoop 547 220000000000 (bootFrac 48 1 220000000000 6 5 (547+2)) 30 315 624 624 = true := cert_boot_t547_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r547_703_pl : PLift (testOdd (checkHiR 547) 11 549 = true) := ⟨by decide +kernel⟩
theorem ch_r547_703 : testOdd (checkHiR 547) 11 549 = true := ch_r547_703_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r547_704_pl : PLift (testOdd (checkHiR 547) 11 571 = true) := ⟨by decide +kernel⟩
theorem ch_r547_704 : testOdd (checkHiR 547) 11 571 = true := ch_r547_704_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r547_705_pl : PLift (testOdd (checkHiR 547) 7 593 = true) := ⟨by decide +kernel⟩
theorem ch_r547_705 : testOdd (checkHiR 547) 7 593 = true := ch_r547_705_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r547_706_pl : PLift (testOdd (checkHiR 547) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r547_706 : testOdd (checkHiR 547) 6 607 = true := ch_r547_706_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r547_707_pl : PLift (testOdd (checkHiR 547) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r547_707 : testOdd (checkHiR 547) 12 619 = true := ch_r547_707_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r547_708_pl : PLift (testOdd (checkHiR 547) 4 643 = true) := ⟨by decide +kernel⟩
theorem ch_r547_708 : testOdd (checkHiR 547) 4 643 = true := ch_r547_708_pl.down
theorem ch_rc_709 : testOdd (checkHiR 547) 22 549 = true := testOdd_split_eq (by decide) (by decide) ch_r547_703 ch_r547_704
theorem ch_rc_710 : testOdd (checkHiR 547) 29 549 = true := testOdd_split_eq (by decide) (by decide) ch_rc_709 ch_r547_705
theorem ch_rc_711 : testOdd (checkHiR 547) 35 549 = true := testOdd_split_eq (by decide) (by decide) ch_rc_710 ch_r547_706
theorem ch_rc_712 : testOdd (checkHiR 547) 47 549 = true := testOdd_split_eq (by decide) (by decide) ch_rc_711 ch_r547_707
theorem ch_rc_713 : testOdd (checkHiR 547) 51 549 = true := testOdd_split_eq (by decide) (by decide) ch_rc_712 ch_r547_708
theorem cert_walk_t547 : checkHiT 547 650 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_713
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t557_pl : PLift (powLoop 557 220000000000 (bootFrac 48 1 220000000000 6 5 (557+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t557 : powLoop 557 220000000000 (bootFrac 48 1 220000000000 6 5 (557+2)) 30 315 624 624 = true := cert_boot_t557_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r557_714_pl : PLift (testOdd (checkHiR 557) 9 559 = true) := ⟨by decide +kernel⟩
theorem ch_r557_714 : testOdd (checkHiR 557) 9 559 = true := ch_r557_714_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r557_715_pl : PLift (testOdd (checkHiR 557) 11 577 = true) := ⟨by decide +kernel⟩
theorem ch_r557_715 : testOdd (checkHiR 557) 11 577 = true := ch_r557_715_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r557_716_pl : PLift (testOdd (checkHiR 557) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r557_716 : testOdd (checkHiR 557) 7 599 = true := ch_r557_716_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r557_717_pl : PLift (testOdd (checkHiR 557) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r557_717 : testOdd (checkHiR 557) 9 613 = true := ch_r557_717_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r557_718_pl : PLift (testOdd (checkHiR 557) 8 631 = true) := ⟨by decide +kernel⟩
theorem ch_r557_718 : testOdd (checkHiR 557) 8 631 = true := ch_r557_718_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r557_719_pl : PLift (testOdd (checkHiR 557) 2 647 = true) := ⟨by decide +kernel⟩
theorem ch_r557_719 : testOdd (checkHiR 557) 2 647 = true := ch_r557_719_pl.down
theorem ch_rc_720 : testOdd (checkHiR 557) 20 559 = true := testOdd_split_eq (by decide) (by decide) ch_r557_714 ch_r557_715
theorem ch_rc_721 : testOdd (checkHiR 557) 27 559 = true := testOdd_split_eq (by decide) (by decide) ch_rc_720 ch_r557_716
theorem ch_rc_722 : testOdd (checkHiR 557) 36 559 = true := testOdd_split_eq (by decide) (by decide) ch_rc_721 ch_r557_717
theorem ch_rc_723 : testOdd (checkHiR 557) 44 559 = true := testOdd_split_eq (by decide) (by decide) ch_rc_722 ch_r557_718
theorem ch_rc_724 : testOdd (checkHiR 557) 46 559 = true := testOdd_split_eq (by decide) (by decide) ch_rc_723 ch_r557_719
theorem cert_walk_t557 : checkHiT 557 650 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_724
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t563_pl : PLift (powLoop 563 220000000000 (bootFrac 48 1 220000000000 6 5 (563+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t563 : powLoop 563 220000000000 (bootFrac 48 1 220000000000 6 5 (563+2)) 30 315 624 624 = true := cert_boot_t563_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r563_725_pl : PLift (testOdd (checkHiR 563) 11 565 = true) := ⟨by decide +kernel⟩
theorem ch_r563_725 : testOdd (checkHiR 563) 11 565 = true := ch_r563_725_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r563_726_pl : PLift (testOdd (checkHiR 563) 7 587 = true) := ⟨by decide +kernel⟩
theorem ch_r563_726 : testOdd (checkHiR 563) 7 587 = true := ch_r563_726_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r563_727_pl : PLift (testOdd (checkHiR 563) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r563_727 : testOdd (checkHiR 563) 8 601 = true := ch_r563_727_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r563_728_pl : PLift (testOdd (checkHiR 563) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r563_728 : testOdd (checkHiR 563) 12 617 = true := ch_r563_728_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r563_729_pl : PLift (testOdd (checkHiR 563) 2 641 = true) := ⟨by decide +kernel⟩
theorem ch_r563_729 : testOdd (checkHiR 563) 2 641 = true := ch_r563_729_pl.down
theorem ch_rc_730 : testOdd (checkHiR 563) 18 565 = true := testOdd_split_eq (by decide) (by decide) ch_r563_725 ch_r563_726
theorem ch_rc_731 : testOdd (checkHiR 563) 26 565 = true := testOdd_split_eq (by decide) (by decide) ch_rc_730 ch_r563_727
theorem ch_rc_732 : testOdd (checkHiR 563) 38 565 = true := testOdd_split_eq (by decide) (by decide) ch_rc_731 ch_r563_728
theorem ch_rc_733 : testOdd (checkHiR 563) 40 565 = true := testOdd_split_eq (by decide) (by decide) ch_rc_732 ch_r563_729
theorem cert_walk_t563 : checkHiT 563 645 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_733
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t569_pl : PLift (powLoop 569 220000000000 (bootFrac 48 1 220000000000 6 5 (569+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t569 : powLoop 569 220000000000 (bootFrac 48 1 220000000000 6 5 (569+2)) 30 315 624 624 = true := cert_boot_t569_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r569_734_pl : PLift (testOdd (checkHiR 569) 11 571 = true) := ⟨by decide +kernel⟩
theorem ch_r569_734 : testOdd (checkHiR 569) 11 571 = true := ch_r569_734_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r569_735_pl : PLift (testOdd (checkHiR 569) 7 593 = true) := ⟨by decide +kernel⟩
theorem ch_r569_735 : testOdd (checkHiR 569) 7 593 = true := ch_r569_735_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r569_736_pl : PLift (testOdd (checkHiR 569) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r569_736 : testOdd (checkHiR 569) 6 607 = true := ch_r569_736_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r569_737_pl : PLift (testOdd (checkHiR 569) 12 619 = true) := ⟨by decide +kernel⟩
theorem ch_r569_737 : testOdd (checkHiR 569) 12 619 = true := ch_r569_737_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r569_738_pl : PLift (testOdd (checkHiR 569) 1 643 = true) := ⟨by decide +kernel⟩
theorem ch_r569_738 : testOdd (checkHiR 569) 1 643 = true := ch_r569_738_pl.down
theorem ch_rc_739 : testOdd (checkHiR 569) 18 571 = true := testOdd_split_eq (by decide) (by decide) ch_r569_734 ch_r569_735
theorem ch_rc_740 : testOdd (checkHiR 569) 24 571 = true := testOdd_split_eq (by decide) (by decide) ch_rc_739 ch_r569_736
theorem ch_rc_741 : testOdd (checkHiR 569) 36 571 = true := testOdd_split_eq (by decide) (by decide) ch_rc_740 ch_r569_737
theorem ch_rc_742 : testOdd (checkHiR 569) 37 571 = true := testOdd_split_eq (by decide) (by decide) ch_rc_741 ch_r569_738
theorem cert_walk_t569 : checkHiT 569 645 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_742
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t571_pl : PLift (powLoop 571 220000000000 (bootFrac 48 1 220000000000 6 5 (571+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t571 : powLoop 571 220000000000 (bootFrac 48 1 220000000000 6 5 (571+2)) 30 315 624 624 = true := cert_boot_t571_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r571_743_pl : PLift (testOdd (checkHiR 571) 13 573 = true) := ⟨by decide +kernel⟩
theorem ch_r571_743 : testOdd (checkHiR 571) 13 573 = true := ch_r571_743_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r571_744_pl : PLift (testOdd (checkHiR 571) 7 599 = true) := ⟨by decide +kernel⟩
theorem ch_r571_744 : testOdd (checkHiR 571) 7 599 = true := ch_r571_744_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r571_745_pl : PLift (testOdd (checkHiR 571) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r571_745 : testOdd (checkHiR 571) 9 613 = true := ch_r571_745_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r571_746_pl : PLift (testOdd (checkHiR 571) 7 631 = true) := ⟨by decide +kernel⟩
theorem ch_r571_746 : testOdd (checkHiR 571) 7 631 = true := ch_r571_746_pl.down
theorem ch_rc_747 : testOdd (checkHiR 571) 20 573 = true := testOdd_split_eq (by decide) (by decide) ch_r571_743 ch_r571_744
theorem ch_rc_748 : testOdd (checkHiR 571) 29 573 = true := testOdd_split_eq (by decide) (by decide) ch_rc_747 ch_r571_745
theorem ch_rc_749 : testOdd (checkHiR 571) 36 573 = true := testOdd_split_eq (by decide) (by decide) ch_rc_748 ch_r571_746
theorem cert_walk_t571 : checkHiT 571 645 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_749
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t577_pl : PLift (powLoop 577 220000000000 (bootFrac 48 1 220000000000 6 5 (577+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t577 : powLoop 577 220000000000 (bootFrac 48 1 220000000000 6 5 (577+2)) 30 315 624 624 = true := cert_boot_t577_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r577_750_pl : PLift (testOdd (checkHiR 577) 11 579 = true) := ⟨by decide +kernel⟩
theorem ch_r577_750 : testOdd (checkHiR 577) 11 579 = true := ch_r577_750_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r577_751_pl : PLift (testOdd (checkHiR 577) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r577_751 : testOdd (checkHiR 577) 8 601 = true := ch_r577_751_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r577_752_pl : PLift (testOdd (checkHiR 577) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r577_752 : testOdd (checkHiR 577) 12 617 = true := ch_r577_752_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r577_753_pl : PLift (testOdd (checkHiR 577) 2 641 = true) := ⟨by decide +kernel⟩
theorem ch_r577_753 : testOdd (checkHiR 577) 2 641 = true := ch_r577_753_pl.down
theorem ch_rc_754 : testOdd (checkHiR 577) 19 579 = true := testOdd_split_eq (by decide) (by decide) ch_r577_750 ch_r577_751
theorem ch_rc_755 : testOdd (checkHiR 577) 31 579 = true := testOdd_split_eq (by decide) (by decide) ch_rc_754 ch_r577_752
theorem ch_rc_756 : testOdd (checkHiR 577) 33 579 = true := testOdd_split_eq (by decide) (by decide) ch_rc_755 ch_r577_753
theorem cert_walk_t577 : checkHiT 577 645 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_756
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t587_pl : PLift (powLoop 587 220000000000 (bootFrac 48 1 220000000000 6 5 (587+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t587 : powLoop 587 220000000000 (bootFrac 48 1 220000000000 6 5 (587+2)) 30 315 624 624 = true := cert_boot_t587_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r587_757_pl : PLift (testOdd (checkHiR 587) 9 589 = true) := ⟨by decide +kernel⟩
theorem ch_r587_757 : testOdd (checkHiR 587) 9 589 = true := ch_r587_757_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r587_758_pl : PLift (testOdd (checkHiR 587) 6 607 = true) := ⟨by decide +kernel⟩
theorem ch_r587_758 : testOdd (checkHiR 587) 6 607 = true := ch_r587_758_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r587_759_pl : PLift (testOdd (checkHiR 587) 11 619 = true) := ⟨by decide +kernel⟩
theorem ch_r587_759 : testOdd (checkHiR 587) 11 619 = true := ch_r587_759_pl.down
theorem ch_rc_760 : testOdd (checkHiR 587) 15 589 = true := testOdd_split_eq (by decide) (by decide) ch_r587_757 ch_r587_758
theorem ch_rc_761 : testOdd (checkHiR 587) 26 589 = true := testOdd_split_eq (by decide) (by decide) ch_rc_760 ch_r587_759
theorem cert_walk_t587 : checkHiT 587 640 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_761
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t593_pl : PLift (powLoop 593 220000000000 (bootFrac 48 1 220000000000 6 5 (593+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t593 : powLoop 593 220000000000 (bootFrac 48 1 220000000000 6 5 (593+2)) 30 315 624 624 = true := cert_boot_t593_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r593_762_pl : PLift (testOdd (checkHiR 593) 9 595 = true) := ⟨by decide +kernel⟩
theorem ch_r593_762 : testOdd (checkHiR 593) 9 595 = true := ch_r593_762_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r593_763_pl : PLift (testOdd (checkHiR 593) 9 613 = true) := ⟨by decide +kernel⟩
theorem ch_r593_763 : testOdd (checkHiR 593) 9 613 = true := ch_r593_763_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r593_764_pl : PLift (testOdd (checkHiR 593) 5 631 = true) := ⟨by decide +kernel⟩
theorem ch_r593_764 : testOdd (checkHiR 593) 5 631 = true := ch_r593_764_pl.down
theorem ch_rc_765 : testOdd (checkHiR 593) 18 595 = true := testOdd_split_eq (by decide) (by decide) ch_r593_762 ch_r593_763
theorem ch_rc_766 : testOdd (checkHiR 593) 23 595 = true := testOdd_split_eq (by decide) (by decide) ch_rc_765 ch_r593_764
theorem cert_walk_t593 : checkHiT 593 640 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_766
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t599_pl : PLift (powLoop 599 220000000000 (bootFrac 48 1 220000000000 6 5 (599+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t599 : powLoop 599 220000000000 (bootFrac 48 1 220000000000 6 5 (599+2)) 30 315 624 624 = true := cert_boot_t599_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r599_767_pl : PLift (testOdd (checkHiR 599) 8 601 = true) := ⟨by decide +kernel⟩
theorem ch_r599_767 : testOdd (checkHiR 599) 8 601 = true := ch_r599_767_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r599_768_pl : PLift (testOdd (checkHiR 599) 12 617 = true) := ⟨by decide +kernel⟩
theorem ch_r599_768 : testOdd (checkHiR 599) 12 617 = true := ch_r599_768_pl.down
theorem ch_rc_769 : testOdd (checkHiR 599) 20 601 = true := testOdd_split_eq (by decide) (by decide) ch_r599_767 ch_r599_768
theorem cert_walk_t599 : checkHiT 599 640 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_769
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_cut_t599_r631_pl : PLift (testRangeAll (okTR 599 631) 5915 1561 = true) := ⟨by decide +kernel⟩
theorem cert_cut_t599_r631 : testRangeAll (okTR 599 631) 5915 1561 = true := cert_cut_t599_r631_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t601_pl : PLift (powLoop 601 220000000000 (bootFrac 48 1 220000000000 6 5 (601+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t601 : powLoop 601 220000000000 (bootFrac 48 1 220000000000 6 5 (601+2)) 30 315 624 624 = true := cert_boot_t601_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r601_770_pl : PLift (testOdd (checkHiR 601) 8 603 = true) := ⟨by decide +kernel⟩
theorem ch_r601_770 : testOdd (checkHiR 601) 8 603 = true := ch_r601_770_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def ch_r601_771_pl : PLift (testOdd (checkHiR 601) 11 619 = true) := ⟨by decide +kernel⟩
theorem ch_r601_771 : testOdd (checkHiR 601) 11 619 = true := ch_r601_771_pl.down
theorem ch_rc_772 : testOdd (checkHiR 601) 19 603 = true := testOdd_split_eq (by decide) (by decide) ch_r601_770 ch_r601_771
theorem cert_walk_t601 : checkHiT 601 640 = true := checkHiT_from_testOdd (by decide +kernel) (by decide +kernel) ch_rc_772
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_cut_t601_r631_pl : PLift (testRangeAll (okTR 601 631) 5921 1561 = true) := ⟨by decide +kernel⟩
theorem cert_cut_t601_r631 : testRangeAll (okTR 601 631) 5921 1561 = true := cert_cut_t601_r631_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t607_pl : PLift (powLoop 607 220000000000 (bootFrac 48 1 220000000000 6 5 (607+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t607 : powLoop 607 220000000000 (bootFrac 48 1 220000000000 6 5 (607+2)) 30 315 624 624 = true := cert_boot_t607_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_t607_pl : PLift (checkHiT 607 631 = true) := ⟨by decide +kernel⟩
theorem cert_walk_t607 : checkHiT 607 631 = true := cert_walk_t607_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_cut_t607_r617_pl : PLift (testRangeAll (okTR 607 617) 5813 1561 = true) := ⟨by decide +kernel⟩
theorem cert_cut_t607_r617 : testRangeAll (okTR 607 617) 5813 1561 = true := cert_cut_t607_r617_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_cut_t607_r619_pl : PLift (testRangeAll (okTR 607 619) 5831 1561 = true) := ⟨by decide +kernel⟩
theorem cert_cut_t607_r619 : testRangeAll (okTR 607 619) 5831 1561 = true := cert_cut_t607_r619_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_boot_t613_pl : PLift (powLoop 613 220000000000 (bootFrac 48 1 220000000000 6 5 (613+2)) 30 315 624 624 = true) := ⟨by decide +kernel⟩
theorem cert_boot_t613 : powLoop 613 220000000000 (bootFrac 48 1 220000000000 6 5 (613+2)) 30 315 624 624 = true := cert_boot_t613_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_walk_t613_pl : PLift (checkHiT 613 631 = true) := ⟨by decide +kernel⟩
theorem cert_walk_t613 : checkHiT 613 631 = true := cert_walk_t613_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_cut_t613_r617_pl : PLift (testRangeAll (okTR 613 617) 5831 1561 = true) := ⟨by decide +kernel⟩
theorem cert_cut_t613_r617 : testRangeAll (okTR 613 617) 5831 1561 = true := cert_cut_t613_r617_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cert_cut_t613_r619_pl : PLift (testRangeAll (okTR 613 619) 5849 1561 = true) := ⟨by decide +kernel⟩
theorem cert_cut_t613_r619 : testRangeAll (okTR 613 619) 5849 1561 = true := cert_cut_t613_r619_pl.down

private theorem prime_t367 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 367 < r) (hr_lt : r < 735)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 367 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 367 ^ e * r ^ f * number ys) < 624 * powerSum 367 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 367 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 367 e * powerSum r f * divisorSum ys - 2 * (315 * 367 ^ e * r ^ f * number ys)) ≤ 315 * 367 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 367 e * powerSum r f * divisorSum ys - 2 * (315 * 367 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 367 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 367 e * powerSum r f * divisorSum ys - 2 * (315 * 367 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t367 cert_walk_t367

private theorem prime_t373 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 373 < r) (hr_lt : r < 730)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 373 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 373 ^ e * r ^ f * number ys) < 624 * powerSum 373 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 373 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 373 e * powerSum r f * divisorSum ys - 2 * (315 * 373 ^ e * r ^ f * number ys)) ≤ 315 * 373 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 373 e * powerSum r f * divisorSum ys - 2 * (315 * 373 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 373 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 373 e * powerSum r f * divisorSum ys - 2 * (315 * 373 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t373 cert_walk_t373

private theorem prime_t379 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 379 < r) (hr_lt : r < 725)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 379 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 379 ^ e * r ^ f * number ys) < 624 * powerSum 379 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 379 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 379 e * powerSum r f * divisorSum ys - 2 * (315 * 379 ^ e * r ^ f * number ys)) ≤ 315 * 379 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 379 e * powerSum r f * divisorSum ys - 2 * (315 * 379 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 379 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 379 e * powerSum r f * divisorSum ys - 2 * (315 * 379 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t379 cert_walk_t379

private theorem prime_t383 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 383 < r) (hr_lt : r < 725)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 383 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 383 ^ e * r ^ f * number ys) < 624 * powerSum 383 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 383 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 383 e * powerSum r f * divisorSum ys - 2 * (315 * 383 ^ e * r ^ f * number ys)) ≤ 315 * 383 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 383 e * powerSum r f * divisorSum ys - 2 * (315 * 383 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 383 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 383 e * powerSum r f * divisorSum ys - 2 * (315 * 383 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t383 cert_walk_t383

private theorem prime_t389 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 389 < r) (hr_lt : r < 720)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 389 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 389 ^ e * r ^ f * number ys) < 624 * powerSum 389 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 389 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 389 e * powerSum r f * divisorSum ys - 2 * (315 * 389 ^ e * r ^ f * number ys)) ≤ 315 * 389 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 389 e * powerSum r f * divisorSum ys - 2 * (315 * 389 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 389 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 389 e * powerSum r f * divisorSum ys - 2 * (315 * 389 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t389 cert_walk_t389

private theorem prime_t397 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 397 < r) (hr_lt : r < 715)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 397 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 397 ^ e * r ^ f * number ys) < 624 * powerSum 397 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 397 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 397 e * powerSum r f * divisorSum ys - 2 * (315 * 397 ^ e * r ^ f * number ys)) ≤ 315 * 397 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 397 e * powerSum r f * divisorSum ys - 2 * (315 * 397 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 397 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 397 e * powerSum r f * divisorSum ys - 2 * (315 * 397 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t397 cert_walk_t397

private theorem prime_t401 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 401 < r) (hr_lt : r < 710)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 401 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 401 ^ e * r ^ f * number ys) < 624 * powerSum 401 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 401 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 401 e * powerSum r f * divisorSum ys - 2 * (315 * 401 ^ e * r ^ f * number ys)) ≤ 315 * 401 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 401 e * powerSum r f * divisorSum ys - 2 * (315 * 401 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 401 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 401 e * powerSum r f * divisorSum ys - 2 * (315 * 401 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t401 cert_walk_t401

private theorem prime_t409 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 409 < r) (hr_lt : r < 705)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 409 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 409 ^ e * r ^ f * number ys) < 624 * powerSum 409 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 409 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 409 e * powerSum r f * divisorSum ys - 2 * (315 * 409 ^ e * r ^ f * number ys)) ≤ 315 * 409 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 409 e * powerSum r f * divisorSum ys - 2 * (315 * 409 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 409 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 409 e * powerSum r f * divisorSum ys - 2 * (315 * 409 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t409 cert_walk_t409

private theorem prime_t419 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 419 < r) (hr_lt : r < 700)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 419 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 419 ^ e * r ^ f * number ys) < 624 * powerSum 419 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 419 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 419 e * powerSum r f * divisorSum ys - 2 * (315 * 419 ^ e * r ^ f * number ys)) ≤ 315 * 419 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 419 e * powerSum r f * divisorSum ys - 2 * (315 * 419 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 419 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 419 e * powerSum r f * divisorSum ys - 2 * (315 * 419 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t419 cert_walk_t419

private theorem prime_t421 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 421 < r) (hr_lt : r < 700)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 421 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 421 ^ e * r ^ f * number ys) < 624 * powerSum 421 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 421 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 421 e * powerSum r f * divisorSum ys - 2 * (315 * 421 ^ e * r ^ f * number ys)) ≤ 315 * 421 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 421 e * powerSum r f * divisorSum ys - 2 * (315 * 421 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 421 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 421 e * powerSum r f * divisorSum ys - 2 * (315 * 421 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t421 cert_walk_t421

private theorem prime_t431 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 431 < r) (hr_lt : r < 695)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 431 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 431 ^ e * r ^ f * number ys) < 624 * powerSum 431 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 431 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 431 e * powerSum r f * divisorSum ys - 2 * (315 * 431 ^ e * r ^ f * number ys)) ≤ 315 * 431 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 431 e * powerSum r f * divisorSum ys - 2 * (315 * 431 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 431 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 431 e * powerSum r f * divisorSum ys - 2 * (315 * 431 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t431 cert_walk_t431

private theorem prime_t433 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 433 < r) (hr_lt : r < 695)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 433 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 433 ^ e * r ^ f * number ys) < 624 * powerSum 433 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 433 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 433 e * powerSum r f * divisorSum ys - 2 * (315 * 433 ^ e * r ^ f * number ys)) ≤ 315 * 433 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 433 e * powerSum r f * divisorSum ys - 2 * (315 * 433 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 433 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 433 e * powerSum r f * divisorSum ys - 2 * (315 * 433 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t433 cert_walk_t433

private theorem prime_t439 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 439 < r) (hr_lt : r < 690)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 439 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 439 ^ e * r ^ f * number ys) < 624 * powerSum 439 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 439 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 439 e * powerSum r f * divisorSum ys - 2 * (315 * 439 ^ e * r ^ f * number ys)) ≤ 315 * 439 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 439 e * powerSum r f * divisorSum ys - 2 * (315 * 439 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 439 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 439 e * powerSum r f * divisorSum ys - 2 * (315 * 439 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t439 cert_walk_t439

private theorem prime_t443 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 443 < r) (hr_lt : r < 690)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 443 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 443 ^ e * r ^ f * number ys) < 624 * powerSum 443 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 443 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 443 e * powerSum r f * divisorSum ys - 2 * (315 * 443 ^ e * r ^ f * number ys)) ≤ 315 * 443 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 443 e * powerSum r f * divisorSum ys - 2 * (315 * 443 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 443 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 443 e * powerSum r f * divisorSum ys - 2 * (315 * 443 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t443 cert_walk_t443

private theorem prime_t449 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 449 < r) (hr_lt : r < 685)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 449 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 449 ^ e * r ^ f * number ys) < 624 * powerSum 449 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 449 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 449 e * powerSum r f * divisorSum ys - 2 * (315 * 449 ^ e * r ^ f * number ys)) ≤ 315 * 449 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 449 e * powerSum r f * divisorSum ys - 2 * (315 * 449 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 449 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 449 e * powerSum r f * divisorSum ys - 2 * (315 * 449 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t449 cert_walk_t449

private theorem prime_t457 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 457 < r) (hr_lt : r < 685)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 457 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 457 ^ e * r ^ f * number ys) < 624 * powerSum 457 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 457 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 457 e * powerSum r f * divisorSum ys - 2 * (315 * 457 ^ e * r ^ f * number ys)) ≤ 315 * 457 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 457 e * powerSum r f * divisorSum ys - 2 * (315 * 457 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 457 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 457 e * powerSum r f * divisorSum ys - 2 * (315 * 457 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t457 cert_walk_t457

private theorem prime_t461 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 461 < r) (hr_lt : r < 680)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 461 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 461 ^ e * r ^ f * number ys) < 624 * powerSum 461 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 461 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 461 e * powerSum r f * divisorSum ys - 2 * (315 * 461 ^ e * r ^ f * number ys)) ≤ 315 * 461 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 461 e * powerSum r f * divisorSum ys - 2 * (315 * 461 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 461 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 461 e * powerSum r f * divisorSum ys - 2 * (315 * 461 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t461 cert_walk_t461

private theorem prime_t463 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 463 < r) (hr_lt : r < 680)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 463 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 463 ^ e * r ^ f * number ys) < 624 * powerSum 463 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 463 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 463 e * powerSum r f * divisorSum ys - 2 * (315 * 463 ^ e * r ^ f * number ys)) ≤ 315 * 463 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 463 e * powerSum r f * divisorSum ys - 2 * (315 * 463 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 463 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 463 e * powerSum r f * divisorSum ys - 2 * (315 * 463 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t463 cert_walk_t463

private theorem prime_t467 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 467 < r) (hr_lt : r < 680)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 467 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 467 ^ e * r ^ f * number ys) < 624 * powerSum 467 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 467 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 467 e * powerSum r f * divisorSum ys - 2 * (315 * 467 ^ e * r ^ f * number ys)) ≤ 315 * 467 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 467 e * powerSum r f * divisorSum ys - 2 * (315 * 467 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 467 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 467 e * powerSum r f * divisorSum ys - 2 * (315 * 467 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t467 cert_walk_t467

private theorem prime_t479 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 479 < r) (hr_lt : r < 675)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 479 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 479 ^ e * r ^ f * number ys) < 624 * powerSum 479 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 479 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 479 e * powerSum r f * divisorSum ys - 2 * (315 * 479 ^ e * r ^ f * number ys)) ≤ 315 * 479 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 479 e * powerSum r f * divisorSum ys - 2 * (315 * 479 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 479 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 479 e * powerSum r f * divisorSum ys - 2 * (315 * 479 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t479 cert_walk_t479

private theorem prime_t487 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 487 < r) (hr_lt : r < 670)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 487 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 487 ^ e * r ^ f * number ys) < 624 * powerSum 487 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 487 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 487 e * powerSum r f * divisorSum ys - 2 * (315 * 487 ^ e * r ^ f * number ys)) ≤ 315 * 487 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 487 e * powerSum r f * divisorSum ys - 2 * (315 * 487 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 487 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 487 e * powerSum r f * divisorSum ys - 2 * (315 * 487 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t487 cert_walk_t487

private theorem prime_t491 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 491 < r) (hr_lt : r < 670)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 491 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 491 ^ e * r ^ f * number ys) < 624 * powerSum 491 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 491 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 491 e * powerSum r f * divisorSum ys - 2 * (315 * 491 ^ e * r ^ f * number ys)) ≤ 315 * 491 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 491 e * powerSum r f * divisorSum ys - 2 * (315 * 491 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 491 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 491 e * powerSum r f * divisorSum ys - 2 * (315 * 491 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t491 cert_walk_t491

private theorem prime_t499 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 499 < r) (hr_lt : r < 665)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 499 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 499 ^ e * r ^ f * number ys) < 624 * powerSum 499 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 499 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 499 e * powerSum r f * divisorSum ys - 2 * (315 * 499 ^ e * r ^ f * number ys)) ≤ 315 * 499 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 499 e * powerSum r f * divisorSum ys - 2 * (315 * 499 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 499 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 499 e * powerSum r f * divisorSum ys - 2 * (315 * 499 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t499 cert_walk_t499

private theorem prime_t503 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 503 < r) (hr_lt : r < 665)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 503 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 503 ^ e * r ^ f * number ys) < 624 * powerSum 503 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 503 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 503 e * powerSum r f * divisorSum ys - 2 * (315 * 503 ^ e * r ^ f * number ys)) ≤ 315 * 503 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 503 e * powerSum r f * divisorSum ys - 2 * (315 * 503 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 503 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 503 e * powerSum r f * divisorSum ys - 2 * (315 * 503 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t503 cert_walk_t503

private theorem prime_t509 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 509 < r) (hr_lt : r < 665)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 509 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 509 ^ e * r ^ f * number ys) < 624 * powerSum 509 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 509 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 509 e * powerSum r f * divisorSum ys - 2 * (315 * 509 ^ e * r ^ f * number ys)) ≤ 315 * 509 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 509 e * powerSum r f * divisorSum ys - 2 * (315 * 509 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 509 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 509 e * powerSum r f * divisorSum ys - 2 * (315 * 509 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t509 cert_walk_t509

private theorem prime_t521 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 521 < r) (hr_lt : r < 660)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 521 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 521 ^ e * r ^ f * number ys) < 624 * powerSum 521 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 521 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 521 e * powerSum r f * divisorSum ys - 2 * (315 * 521 ^ e * r ^ f * number ys)) ≤ 315 * 521 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 521 e * powerSum r f * divisorSum ys - 2 * (315 * 521 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 521 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 521 e * powerSum r f * divisorSum ys - 2 * (315 * 521 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t521 cert_walk_t521

private theorem prime_t523 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 523 < r) (hr_lt : r < 660)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 523 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 523 ^ e * r ^ f * number ys) < 624 * powerSum 523 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 523 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 523 e * powerSum r f * divisorSum ys - 2 * (315 * 523 ^ e * r ^ f * number ys)) ≤ 315 * 523 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 523 e * powerSum r f * divisorSum ys - 2 * (315 * 523 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 523 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 523 e * powerSum r f * divisorSum ys - 2 * (315 * 523 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t523 cert_walk_t523

private theorem prime_t541 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 541 < r) (hr_lt : r < 655)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 541 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 541 ^ e * r ^ f * number ys) < 624 * powerSum 541 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 541 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 541 e * powerSum r f * divisorSum ys - 2 * (315 * 541 ^ e * r ^ f * number ys)) ≤ 315 * 541 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 541 e * powerSum r f * divisorSum ys - 2 * (315 * 541 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 541 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 541 e * powerSum r f * divisorSum ys - 2 * (315 * 541 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t541 cert_walk_t541

private theorem prime_t547 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 547 < r) (hr_lt : r < 650)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 547 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 547 ^ e * r ^ f * number ys) < 624 * powerSum 547 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 547 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 547 e * powerSum r f * divisorSum ys - 2 * (315 * 547 ^ e * r ^ f * number ys)) ≤ 315 * 547 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 547 e * powerSum r f * divisorSum ys - 2 * (315 * 547 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 547 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 547 e * powerSum r f * divisorSum ys - 2 * (315 * 547 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t547 cert_walk_t547

private theorem prime_t557 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 557 < r) (hr_lt : r < 650)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 557 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 557 ^ e * r ^ f * number ys) < 624 * powerSum 557 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 557 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 557 e * powerSum r f * divisorSum ys - 2 * (315 * 557 ^ e * r ^ f * number ys)) ≤ 315 * 557 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 557 e * powerSum r f * divisorSum ys - 2 * (315 * 557 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 557 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 557 e * powerSum r f * divisorSum ys - 2 * (315 * 557 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t557 cert_walk_t557

private theorem prime_t563 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 563 < r) (hr_lt : r < 645)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 563 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 563 ^ e * r ^ f * number ys) < 624 * powerSum 563 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 563 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 563 e * powerSum r f * divisorSum ys - 2 * (315 * 563 ^ e * r ^ f * number ys)) ≤ 315 * 563 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 563 e * powerSum r f * divisorSum ys - 2 * (315 * 563 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 563 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 563 e * powerSum r f * divisorSum ys - 2 * (315 * 563 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t563 cert_walk_t563

private theorem prime_t569 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 569 < r) (hr_lt : r < 645)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 569 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 569 ^ e * r ^ f * number ys) < 624 * powerSum 569 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 569 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 569 e * powerSum r f * divisorSum ys - 2 * (315 * 569 ^ e * r ^ f * number ys)) ≤ 315 * 569 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 569 e * powerSum r f * divisorSum ys - 2 * (315 * 569 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 569 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 569 e * powerSum r f * divisorSum ys - 2 * (315 * 569 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t569 cert_walk_t569

private theorem prime_t571 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 571 < r) (hr_lt : r < 645)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 571 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 571 ^ e * r ^ f * number ys) < 624 * powerSum 571 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 571 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 571 e * powerSum r f * divisorSum ys - 2 * (315 * 571 ^ e * r ^ f * number ys)) ≤ 315 * 571 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 571 e * powerSum r f * divisorSum ys - 2 * (315 * 571 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 571 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 571 e * powerSum r f * divisorSum ys - 2 * (315 * 571 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t571 cert_walk_t571

private theorem prime_t577 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 577 < r) (hr_lt : r < 645)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 577 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 577 ^ e * r ^ f * number ys) < 624 * powerSum 577 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 577 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 577 e * powerSum r f * divisorSum ys - 2 * (315 * 577 ^ e * r ^ f * number ys)) ≤ 315 * 577 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 577 e * powerSum r f * divisorSum ys - 2 * (315 * 577 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 577 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 577 e * powerSum r f * divisorSum ys - 2 * (315 * 577 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by omega) cert_boot_t577 cert_walk_t577

private theorem prime_t587 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 587 < r) (hr_lt : r < 640)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 587 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 587 ^ e * r ^ f * number ys) < 624 * powerSum 587 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 587 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 587 e * powerSum r f * divisorSum ys - 2 * (315 * 587 ^ e * r ^ f * number ys)) ≤ 315 * 587 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 587 e * powerSum r f * divisorSum ys - 2 * (315 * 587 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 587 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 587 e * powerSum r f * divisorSum ys - 2 * (315 * 587 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by
    have hr_le : r ≤ 631 := (by decide +kernel : ∀ x < 640, 587 < x → rough x = true → x.Prime → x ≤ 631) r hr_lt htr (rough_sound hr_pr (by omega)) hr_pr
    omega) cert_boot_t587 cert_walk_t587

private theorem prime_t593 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 593 < r) (hr_lt : r < 640)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 593 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 593 ^ e * r ^ f * number ys) < 624 * powerSum 593 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 593 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 593 e * powerSum r f * divisorSum ys - 2 * (315 * 593 ^ e * r ^ f * number ys)) ≤ 315 * 593 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 593 e * powerSum r f * divisorSum ys - 2 * (315 * 593 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 593 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 593 e * powerSum r f * divisorSum ys - 2 * (315 * 593 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu _ => by
    have hr_le : r ≤ 631 := (by decide +kernel : ∀ x < 640, 593 < x → rough x = true → x.Prime → x ≤ 631) r hr_lt htr (rough_sound hr_pr (by omega)) hr_pr
    omega) cert_boot_t593 cert_walk_t593

private theorem prime_t599 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 599 < r) (hr_lt : r < 640)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 599 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 599 ^ e * r ^ f * number ys) < 624 * powerSum 599 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 599 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 599 e * powerSum r f * divisorSum ys - 2 * (315 * 599 ^ e * r ^ f * number ys)) ≤ 315 * 599 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 599 e * powerSum r f * divisorSum ys - 2 * (315 * 599 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 599 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 599 e * powerSum r f * divisorSum ys - 2 * (315 * 599 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu huf => by
    by_cases hrr_631 : r = 631
    · subst hrr_631
      have hu1560 : u ≤ 1560 := by
        by_contra! hgt
        have hok := testRangeAll_sound (x := u) cert_cut_t599_r631 (by omega) (by omega)
        rw [hok] at huf; cases huf
      omega
    have hr_le : r ≤ 619 := by
      have hchk : ∀ x < 640, 599 < x → rough x = true → x.Prime → x ≠ 631 → x ≤ 619 := by decide +kernel
      exact hchk r hr_lt htr (rough_sound hr_pr (by omega)) hr_pr hrr_631
    omega) cert_boot_t599 cert_walk_t599

private theorem prime_t601 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 601 < r) (hr_lt : r < 640)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 601 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 601 ^ e * r ^ f * number ys) < 624 * powerSum 601 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 601 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 601 e * powerSum r f * divisorSum ys - 2 * (315 * 601 ^ e * r ^ f * number ys)) ≤ 315 * 601 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 601 e * powerSum r f * divisorSum ys - 2 * (315 * 601 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 601 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 601 e * powerSum r f * divisorSum ys - 2 * (315 * 601 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu huf => by
    by_cases hrr_631 : r = 631
    · subst hrr_631
      have hu1560 : u ≤ 1560 := by
        by_contra! hgt
        have hok := testRangeAll_sound (x := u) cert_cut_t601_r631 (by omega) (by omega)
        rw [hok] at huf; cases huf
      omega
    have hr_le : r ≤ 619 := by
      have hchk : ∀ x < 640, 601 < x → rough x = true → x.Prime → x ≠ 631 → x ≤ 619 := by decide +kernel
      exact hchk r hr_lt htr (rough_sound hr_pr (by omega)) hr_pr hrr_631
    omega) cert_boot_t601 cert_walk_t601

private theorem prime_t607 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 607 < r) (hr_lt : r < 631)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 607 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 607 ^ e * r ^ f * number ys) < 624 * powerSum 607 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 607 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 607 e * powerSum r f * divisorSum ys - 2 * (315 * 607 ^ e * r ^ f * number ys)) ≤ 315 * 607 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 607 e * powerSum r f * divisorSum ys - 2 * (315 * 607 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 607 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 607 e * powerSum r f * divisorSum ys - 2 * (315 * 607 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu huf => by
    by_cases hrr_617 : r = 617
    · subst hrr_617
      have hu1560 : u ≤ 1560 := by
        by_contra! hgt
        have hok := testRangeAll_sound (x := u) cert_cut_t607_r617 (by omega) (by omega)
        rw [hok] at huf; cases huf
      omega
    by_cases hrr_619 : r = 619
    · subst hrr_619
      have hu1560 : u ≤ 1560 := by
        by_contra! hgt
        have hok := testRangeAll_sound (x := u) cert_cut_t607_r619 (by omega) (by omega)
        rw [hok] at huf; cases huf
      omega
    have hr_le : r ≤ 613 := by
      by_contra! hr614
      have hr_cases : r = 615 ∨ r = 617 ∨ r = 619 ∨ r = 621 ∨ r = 623 ∨ r = 625 ∨ r = 627 ∨ r = 629 := by
        obtain ⟨_k, _hk⟩ := hr_pr.odd_of_ne_two (by omega); omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hr_pr (by norm_num)
      · exact hrr_617 rfl
      · exact hrr_619 rfl
      · exact absurd hr_pr (by norm_num)
      · exact absurd hr_pr (by norm_num)
      · exact absurd hr_pr (by norm_num)
      · exact absurd hr_pr (by norm_num)
      · exact absurd hr_pr (by norm_num)
    omega) cert_boot_t607 cert_walk_t607

private theorem prime_t613 (e r f : ℕ) (ys : Coordinates)
    (hr_pr : r.Prime) (htr : 613 < r) (hr_lt : r < 631)
    (he : 1 ≤ e) (hf : 1 ≤ f) (fit : TailFits (r + 2) ys) (rep : LastSingle ys)
    (hne : ys ≠ []) (hmin : 2 ≤ ys.length) (lu : ys.length ≤ 5)
    (hnlt : 315 * 613 ^ e * r ^ f * number ys < 10^21)
    (hab : 2 * (315 * 613 ^ e * r ^ f * number ys) < 624 * powerSum 613 e * powerSum r f * divisorSum ys)
    (hprim : ∀ d ∈ (315 * 613 ^ e * r ^ f * number ys).properDivisors, d.Deficient)
    (h4E : 4 * (624 * powerSum 613 e * powerSum r f * divisorSum ys - 2 * (315 * 613 ^ e * r ^ f * number ys)) ≤ 315 * 613 ^ e * r ^ f * number ys)
    (hE12 : (624 * powerSum 613 e * powerSum r f * divisorSum ys - 2 * (315 * 613 ^ e * r ^ f * number ys)) % 12 = 6) :
    ∃ T ⊆ (315 * 613 ^ e * r ^ f * number ys).properDivisors,
      ∑ d ∈ T, d = 624 * powerSum 613 e * powerSum r f * divisorSum ys - 2 * (315 * 613 ^ e * r ^ f * number ys) :=
  solve_Hi_prime (by norm_num) hr_pr (by decide) (by decide) htr hr_lt (by decide) he hf fit rep hne hmin lu
    hnlt hab hprim h4E hE12 (fun u hu huf => by
    by_cases hrr_617 : r = 617
    · subst hrr_617
      have hu1560 : u ≤ 1560 := by
        by_contra! hgt
        have hok := testRangeAll_sound (x := u) cert_cut_t613_r617 (by omega) (by omega)
        rw [hok] at huf; cases huf
      omega
    by_cases hrr_619 : r = 619
    · subst hrr_619
      have hu1560 : u ≤ 1560 := by
        by_contra! hgt
        have hok := testRangeAll_sound (x := u) cert_cut_t613_r619 (by omega) (by omega)
        rw [hok] at huf; cases huf
      omega
    have hr_le : r ≤ 613 := by
      by_contra! hr614
      have hr_cases : r = 615 ∨ r = 617 ∨ r = 619 ∨ r = 621 ∨ r = 623 ∨ r = 625 ∨ r = 627 ∨ r = 629 := by
        obtain ⟨_k, _hk⟩ := hr_pr.odd_of_ne_two (by omega); omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hr_pr (by norm_num)
      · exact hrr_617 rfl
      · exact hrr_619 rfl
      · exact absurd hr_pr (by norm_num)
      · exact absurd hr_pr (by norm_num)
      · exact absurd hr_pr (by norm_num)
      · exact absurd hr_pr (by norm_num)
      · exact absurd hr_pr (by norm_num)
    omega) cert_boot_t613 cert_walk_t613

private def hiPrimes : List ℕ := [367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613]

private def hchk_hiPrimes_pl : PLift (testRange 367 614 (fun x => !(rough x) || !(decide x.Prime) || hiPrimes.contains x) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 800000 in
theorem represent (b q : ℕ) (hv3 : b.factorization 3 = 2) (h5b : 5 ∣ b)
    (hne5 : (b * q).primeFactors.card ≠ 5) (h6 : (b * q).primeFactors.card = 6 → 11 ∣ b * q ∨ 17 ∣ b * q)
    (h7b : 7 ∣ b) (hgt307 : ∀ p ∈ b.primeFactors, 7 < p → 307 < p) (hgt : ∀ p ∈ b.primeFactors, 7 < p → 359 < p)
    (hb : 1 < b) (hq : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q)
    (bound : b * q < 10^21) (odd : Odd (b * q))
    (abundant : (b * q).Abundant) (primitive : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (three_n : 3 ∣ b * q) (hgt4 : ¬ (b * q).primeFactors.card ≤ 4) :
    ∃ s ⊆ (b * q).properDivisors, ∑ d ∈ s, d = (∑ d ∈ (b * q).divisors, d) - 2 * (b * q) := by

  let n := b * q
  have np : 0 < n := abundant.pos
  have bp : b ≠ 0 := by omega
  have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have q3 : 3 < q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3b, bp⟩)
  have q5 : 5 < q := largest 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5b, bp⟩)
  have q7 : 7 < q := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide, h7b, bp⟩)
  obtain ⟨xs, coords, five⟩ := primeCoordinates_three odd three_n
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
    · exact h
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).le
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n; rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have single : LastSingle xs := lastSingle_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) five (by
    intro x hx
    have mem : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1, primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 5 ≤ xs.length := by
    have h := primeCoordinates_length n; rw [coords, List.length_cons] at h
    dsimp only [n] at h
    have hge6 : 5 + 1 ≤ xs.length + 1 := by omega
    exact Nat.le_of_add_le_add_right hge6
  have hn3 : n.factorization 3 = 2 := by
    dsimp [n]; rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    simpa [q3.ne, q3.ne'] using hv3
  obtain _ | ⟨⟨p5, v5⟩, xs1⟩ := xs
  · simp at len
  have hp5_eq : p5 = 5 := by
    have h5mem : (5, n.factorization 5) ∈ (p5, v5) :: xs1 := by
      have h : (5, n.factorization 5) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_five, dvd_mul_of_dvd_left h5b _, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
    rcases List.mem_cons.mp h5mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : p5 < 5 := (List.pairwise_cons.mp sorted).1 _ h
      have := tail.1; omega
  subst hp5_eq
  have hv5_pos : 1 ≤ v5 := tail.2.2.2.2.1
  have sorted1 : xs1.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp sorted).2
  have tail1_7 : TailFits 7 xs1 := tail.2.2.2.2.2
  have len1 : 4 ≤ xs1.length := by simp only [List.length_cons] at len; omega
  have single1 : LastSingle xs1 := by
    cases xs1 with
    | nil => simp at len1
    | cons _ _ => exact single
  obtain _ | ⟨⟨p7, v7⟩, xs2⟩ := xs1
  · simp at len1
  have hp7_eq : p7 = 7 := by
    have h7mem : (7, n.factorization 7) ∈ (p7, v7) :: xs2 := by
      have h : (7, n.factorization 7) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left h7b _, np.ne'⟩, rfl⟩
      rw [coords] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · exact h
    rcases List.mem_cons.mp h7mem with h | h
    · exact (congrArg Prod.fst h).symm
    · have hlt : p7 < 7 := (List.pairwise_cons.mp sorted1).1 _ h
      have := tail1_7.1; omega
  subst hp7_eq
  have hv7_pos : 1 ≤ v7 := tail1_7.2.2.2.2.1
  have sorted2 : xs2.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp sorted1).2
  have tail2_9 : TailFits 9 xs2 := tail1_7.2.2.2.2.2
  have len2 : 3 ≤ xs2.length := by simp only [List.length_cons] at len1; omega
  have single2 : LastSingle xs2 := by
    cases xs2 with
    | nil => simp at len2
    | cons _ _ => exact single1
  have hn_prod : n = 9 * 5 ^ v5 * 7 ^ v7 * number xs2 := by
    have h := primeCoordinates_prod (n := n) np.ne'
    change number (primeCoordinates n) = n at h
    rw [coords, hn3, number_cons, number_cons, number_cons] at h
    dsimp only at h
    linarith [show 3 ^ 2 * (5 ^ v5 * (7 ^ v7 * number xs2)) = 9 * 5 ^ v5 * 7 ^ v7 * number xs2 by ring]
  have hxs2_gt1 : 1 < number xs2 := by
    cases xs2 with
    | nil => simp at len2
    | cons x rest =>
      rw [number_cons]
      have h1 : 1 < x.1 ^ x.2 := by
        have hx9 : 9 ≤ x.1 := tail2_9.1
        have hxe : 1 ≤ x.2 := tail2_9.2.2.2.2.1
        exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) x.1)
      exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (tail_pos tail2_9.2.2.2.2.2))
  have hv5_eq1 : v5 = 1 := by
    by_contra! hne1
    have hv5_2 : 2 ≤ v5 := by omega
    have hdvd : 1575 ∣ n := by
      rw [hn_prod]
      have h5d : 25 ∣ 5 ^ v5 := by rw [show (25 : ℕ) = 5 ^ 2 by decide]; exact pow_dvd_pow 5 hv5_2
      have h7d : 7 ∣ 7 ^ v7 := by rw [show (7 : ℕ) = 7 ^ 1 by decide]; exact pow_dvd_pow 7 hv7_pos
      have h1 : 9 * 25 * 7 ∣ 9 * 5 ^ v5 * 7 ^ v7 := mul_dvd_mul (mul_dvd_mul_left 9 h5d) h7d
      exact dvd_mul_of_dvd_left h1 _
    have hlt : 1575 < n := by
      rw [hn_prod]
      have h5le : 25 ≤ 5 ^ v5 := by rw [show (25 : ℕ) = 5 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) hv5_2
      have h7le : 7 ≤ 7 ^ v7 := Nat.le_self_pow (by omega) 7
      have h1 : 1575 ≤ 9 * 5 ^ v5 * 7 ^ v7 := by
        calc 1575 = 9 * 25 * 7 := by decide
          _ ≤ 9 * 5 ^ v5 * 7 ^ v7 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5le) h7le
      exact lt_of_le_of_lt h1 (lt_mul_of_one_lt_right (by omega) hxs2_gt1)
    have hdef := primitive 1575 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
    have hpc : PrimeCoordinates [(3, 2), (5, 2), (7, 1)] := by
      refine ⟨fun x hx => ?_, by decide⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    rw [show (1575 : ℕ) = number [(3, 2), (5, 2), (7, 1)] by decide] at hdef
    have hlt_d := (deficient_iff_divisorSum_lt hpc).mp hdef
    exact (by decide : ¬ divisorSum [(3, 2), (5, 2), (7, 1)] < 2 * number [(3, 2), (5, 2), (7, 1)]) hlt_d
  subst hv5_eq1
  have hv7_eq1 : v7 = 1 := by
    by_contra! hne1
    have hv7_2 : 2 ≤ v7 := by omega
    have hdvd : 2205 ∣ n := by
      rw [hn_prod]
      have h7d : 49 ∣ 7 ^ v7 := by rw [show (49 : ℕ) = 7 ^ 2 by decide]; exact pow_dvd_pow 7 hv7_2
      have h1 : 45 * 49 ∣ 9 * 5 ^ 1 * 7 ^ v7 := mul_dvd_mul (by decide : 45 ∣ 9 * 5 ^ 1) h7d
      exact dvd_mul_of_dvd_left h1 _
    have hlt : 2205 < n := by
      rw [hn_prod]
      have h7le : 49 ≤ 7 ^ v7 := by rw [show (49 : ℕ) = 7 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) hv7_2
      have h1 : 2205 ≤ 9 * 5 ^ 1 * 7 ^ v7 := by
        calc 2205 = 45 * 49 := by decide
          _ ≤ 9 * 5 ^ 1 * 7 ^ v7 := Nat.mul_le_mul (by decide) h7le
      exact lt_of_le_of_lt h1 (lt_mul_of_one_lt_right (by omega) hxs2_gt1)
    have hdef := primitive 2205 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
    have hpc : PrimeCoordinates [(3, 2), (5, 1), (7, 2)] := by
      refine ⟨fun x hx => ?_, by decide⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    rw [show (2205 : ℕ) = number [(3, 2), (5, 1), (7, 2)] by decide] at hdef
    have hlt_d := (deficient_iff_divisorSum_lt hpc).mp hdef
    exact (by decide : ¬ divisorSum [(3, 2), (5, 1), (7, 2)] < 2 * number [(3, 2), (5, 1), (7, 2)]) hlt_d
  subst hv7_eq1
  obtain _ | ⟨⟨t, e⟩, xs3⟩ := xs2
  · simp at len2
  have ht_pr : t.Prime := tail2_9.2.2.1
  have he_pos : 1 ≤ e := tail2_9.2.2.2.2.1
  have tail3 : TailFits (t + 2) xs3 := tail2_9.2.2.2.2.2
  have len3 : 2 ≤ xs3.length := by simp only [List.length_cons] at len2; omega
  have hxs3_ne : xs3 ≠ [] := by intro h; rw [h] at len3; simp at len3
  have single3 : LastSingle xs3 := by
    cases xs3 with
    | nil => exact absurd rfl hxs3_ne
    | cons _ _ => exact single2
  have ht_ge107 : 107 ≤ t := by
    have ht_gt7 : 7 < t := by have := tail2_9.1; omega
    have hpc315t : PrimeCoordinates [(3, 2), (5, 1), (7, 1), (t, 1)] := by
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Nat.prime_three
        · exact Nat.prime_five
        · decide
        · exact ht_pr
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun _ hy => False.elim hy⟩
        · rcases hy with rfl | rfl | rfl <;> dsimp only <;> omega
        · rcases hy with rfl | rfl <;> dsimp only <;> omega
        · rcases hy with rfl; dsimp only; omega
    have hdvd : 315 * t ∣ n := by
      rw [hn_prod, number_cons]
      have hte : t ∣ t ^ e := dvd_pow_self t (by omega)
      have h1 : 9 * 5 ^ 1 * 7 ^ 1 * t ∣ 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := mul_dvd_mul_left _ hte
      have h2 : 315 * t = 9 * 5 ^ 1 * 7 ^ 1 * t := by ring
      rw [h2]; exact dvd_mul_of_dvd_left h1 _ |>.trans (by rw [mul_assoc])
    have hlt : 315 * t < n := by
      rw [hn_prod, number_cons]
      have hte : t ≤ t ^ e := Nat.le_self_pow (by omega) t
      have hxs3_gt1 : 1 < number xs3 := by
        cases xs3 with
        | nil => exact absurd rfl hxs3_ne
        | cons x rest =>
          rw [number_cons]
          have h1 : 1 < x.1 ^ x.2 := lt_of_lt_of_le (by have := tail3.1; omega) (Nat.le_self_pow (by have := tail3.2.2.2.2.1; omega) x.1)
          exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (tail_pos tail3.2.2.2.2.2))
      have h1 : 315 * t ≤ 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := by
        calc 315 * t = 9 * 5 ^ 1 * 7 ^ 1 * t := by ring
          _ ≤ 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := Nat.mul_le_mul_left _ hte
      have hpos : 0 < 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := by have := ht_pr.pos; positivity
      calc 315 * t ≤ 9 * 5 ^ 1 * 7 ^ 1 * t ^ e := h1
        _ < 9 * 5 ^ 1 * 7 ^ 1 * t ^ e * number xs3 := lt_mul_of_one_lt_right hpos hxs3_gt1
        _ = 9 * 5 ^ 1 * 7 ^ 1 * (t ^ e * number xs3) := by ring
    have hdef := primitive (315 * t) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
    have hnum_eq : number [(3, 2), (5, 1), (7, 1), (t, 1)] = 315 * t := by
      simp only [number, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    rw [← hnum_eq] at hdef
    have hlt_d := (deficient_iff_divisorSum_lt hpc315t).mp hdef
    have hds_eq : divisorSum [(3, 2), (5, 1), (7, 1), (t, 1)] = 624 * (t + 1) := by
      simp only [divisorSum, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        powerSum, Nat.zero_add, pow_one]
      ring
    rw [hds_eq, hnum_eq] at hlt_d
    have ht_not105 : t ≠ 105 := fun h => by subst h; exact absurd ht_pr (by norm_num)
    obtain ⟨kt, hkt⟩ := tail2_9.2.2.2.1
    omega
  have tail2 : TailFits 107 ((t, e) :: xs3) := ⟨ht_ge107, by omega, tail2_9.2.2⟩
  obtain ⟨ne, sig, half⟩ := cofactor_facts_315 bound odd abundant primitive hn3 coords
  have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
  have hE_mod12 : ((∑ d ∈ (b * q).divisors, d) - 2 * (b * q)) % 12 = 6 := by
    have h4s : 4 ∣ ∑ d ∈ (b * q).divisors, d := by rw [sig]; exact dvd_mul_of_dvd_left (by decide : 4 ∣ 624) _
    have h3s : 3 ∣ ∑ d ∈ (b * q).divisors, d := by rw [sig]; exact dvd_mul_of_dvd_left (by decide : 3 ∣ 624) _
    obtain ⟨k4, hk4⟩ := h4s
    obtain ⟨k3, hk3⟩ := h3s
    obtain ⟨ko, hko⟩ := odd
    obtain ⟨k3n, hk3n⟩ := three_n
    omega
  have hge7 : 3 ≤ xs3.length := by
    have hn11 : ¬ 11 ∣ b * q := by
      intro hd
      have hmem : (11, n.factorization 11) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hd, np.ne'⟩, rfl⟩
      rw [coords] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · exact absurd (congrArg Prod.fst h) (by simp)
          · rcases List.mem_cons.mp h with h | h
            · have := congrArg Prod.fst h; dsimp only at this; omega
            · have := (List.pairwise_cons.mp sorted2).1 _ h; dsimp only at this; omega
    have hn17 : ¬ 17 ∣ b * q := by
      intro hd
      have hmem : (17, n.factorization 17) ∈ primeCoordinates n :=
        mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hd, np.ne'⟩, rfl⟩
      rw [coords] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) (by simp)
        · rcases List.mem_cons.mp h with h | h
          · exact absurd (congrArg Prod.fst h) (by simp)
          · rcases List.mem_cons.mp h with h | h
            · have := congrArg Prod.fst h; dsimp only at this; omega
            · have := (List.pairwise_cons.mp sorted2).1 _ h; dsimp only at this; omega
    have hne6 : (b * q).primeFactors.card ≠ 6 := fun h => by
      rcases h6 h with h11 | h17
      · exact hn11 h11
      · exact hn17 h17
    have hcard := primeCoordinates_length n
    rw [coords] at hcard; dsimp only [n] at hcard
    simp only [List.length_cons] at hcard
    omega
  have ht_mem_b : t ∈ b.primeFactors := by
    have htm : (t, e) ∈ primeCoordinates n := by
      rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have htdvd : t ∣ b * q := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp htm).1
    have ht_lt_q : t < q := by
      have hqmem' : (q, n.factorization q) ∈ (t, e) :: xs3 := by
        rcases List.mem_cons.mp qmem with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · exact h
      rcases List.mem_cons.mp hqmem' with h | h
      · have hteq : t = q := (congrArg Prod.fst h).symm
        obtain _ | ⟨y, _⟩ := xs3
        · exact absurd rfl hxs3_ne
        have hy_gt : t < y.1 := (List.pairwise_cons.mp sorted2).1 y List.mem_cons_self
        have hy_le : y.1 ≤ q := xmax y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        omega
      · exact (List.pairwise_cons.mp sorted2).1 _ h
    have htb : t ∣ b := by
      rcases ht_pr.dvd_mul.mp htdvd with h | h
      · exact h
      · have := (Nat.prime_dvd_prime_iff_eq ht_pr hq).mp h; omega
    exact Nat.mem_primeFactors.mpr ⟨ht_pr, htb, bp⟩
  have ht_min_b : ∀ p ∈ b.primeFactors, 7 < p → t ≤ p := by
    intro p hp hp7
    have hpm : (p, n.factorization p) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        dvd_mul_of_dvd_left (Nat.mem_primeFactors.mp hp).2.1 _, np.ne'⟩, rfl⟩
    rw [coords] at hpm
    rcases List.mem_cons.mp hpm with h | h
    · have := congrArg Prod.fst h; dsimp only at this; omega
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · rcases List.mem_cons.mp h with h | h
          · have := congrArg Prod.fst h; dsimp only at this; omega
          · exact ((List.pairwise_cons.mp sorted2).1 _ h).le

  have ht_gt307 : 307 < t := hgt307 t ht_mem_b (by omega)
  have ht_ge311 : 311 ≤ t := by
    have : t ≠ 309 := fun h => by subst h; exact absurd ht_pr (by norm_num)
    obtain ⟨kt, hkt⟩ := tail2.2.2.2.1; omega
  obtain _ | ⟨⟨r, f⟩, ys⟩ := xs3
  · simp at hge7
  have tail_r : TailFits (t + 2) ((r, f) :: ys) := tail3
  have ⟨htr_2, _, hr_pr, _hr_odd, hf_pos, tail_ys⟩ := tail_r
  have htr : t < r := by omega
  have hmin_ys : 2 ≤ ys.length := by simp only [List.length_cons] at hge7; omega
  have hys_ne : ys ≠ [] := by intro h; rw [h] at hmin_ys; simp at hmin_ys
  have single_ys : LastSingle ys := by
    cases ys with
    | nil => exact absurd rfl hys_ne
    | cons _ _ => exact single3
  have hlu_ys : ys.length ≤ 5 := by
    by_contra! bad
    have h0 : 315 * pMin 311 8 ≤ b * q := by
      rw [ne]
      have htail311 : TailFits 311 ((t, e) :: (r, f) :: ys) := ⟨ht_ge311, by omega, tail2.2.2⟩
      have hpm : pMin 311 8 ≤ number ((t, e) :: (r, f) :: ys) :=
        (pMin_mono_length (by decide : 1 ≤ 311) (by simp only [List.length_cons]; omega)).trans (pMin_le htail311)
      exact Nat.mul_le_mul_left 315 hpm
    exact (by decide +kernel : ¬ 315 * pMin 311 8 < 10^21) (h0.trans_lt bound)
  have hne_tr : b * q = 315 * t ^ e * r ^ f * number ys := by rw [ne, number_cons, number_cons]; dsimp only; ring
  have hsig_tr : ∑ d ∈ (b * q).divisors, d = 624 * powerSum t e * powerSum r f * divisorSum ys := by
    have hds : divisorSum ((t, e) :: (r, f) :: ys) = powerSum t e * (powerSum r f * divisorSum ys) := rfl
    rw [sig, hds]; ring
  have hnlt_tr : 315 * t ^ e * r ^ f * number ys < 10^21 := by rwa [← hne_tr]
  have hab_tr : 2 * (315 * t ^ e * r ^ f * number ys) < 624 * powerSum t e * powerSum r f * divisorSum ys := by
    rwa [← hne_tr, ← hsig_tr]
  have hprim_tr : ∀ d ∈ (315 * t ^ e * r ^ f * number ys).properDivisors, d.Deficient := by rwa [← hne_tr]
  have h4E_tr : 4 * (624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)) ≤ 315 * t ^ e * r ^ f * number ys := by
    rwa [← hne_tr, ← hsig_tr]
  have hE12_tr : (624 * powerSum t e * powerSum r f * divisorSum ys - 2 * (315 * t ^ e * r ^ f * number ys)) % 12 = 6 := by
    rwa [← hne_tr, ← hsig_tr]
  have h_r_bound : ∀ {t0 K ct : ℕ}, 311 ≤ t0 → 104 * (K + 2) * t0 ≤ 105 * (K + 1) * (t0 - 1) →
      ceiling (315 * t0) (K + 2) 6 = ct → t = t0 → r < ct := by
    intro t0 K ct ht0 halg hceil hteq
    subst hteq
    have hmt_lt : 315 * t ^ e * number ((r, f) :: ys) < 10^21 := by rw [number_cons, ← mul_assoc]; exact hnlt_tr
    have hab_t : 2 * (315 * t ^ e * number ((r, f) :: ys)) < 624 * powerSum t e * divisorSum ((r, f) :: ys) := by
      have hds : divisorSum ((r, f) :: ys) = powerSum r f * divisorSum ys := rfl
      rw [hds, number_cons]; linarith [hab_tr]
    have hps_lt := powerSum_mul_pred_lt ht_pr.two_le e
    have hdf : 624 * powerSum t e < 2 * (315 * t ^ e) := by
      have h1 : 624 * (powerSum t e * (t - 1)) < 624 * (t * t ^ e) := Nat.mul_lt_mul_of_pos_left hps_lt (by decide)
      have h2 : 624 * t ≤ 630 * (t - 1) := by omega
      have h3 : 624 * powerSum t e * (t - 1) < 2 * (315 * t ^ e) * (t - 1) := by
        calc 624 * powerSum t e * (t - 1)
            = 624 * (powerSum t e * (t - 1)) := by ring
          _ < 624 * (t * t ^ e) := h1
          _ = (624 * t) * t ^ e := by ring
          _ ≤ (630 * (t - 1)) * t ^ e := Nat.mul_le_mul_right (t ^ e) h2
          _ = 2 * (315 * t ^ e) * (t - 1) := by ring
      exact Nat.lt_of_mul_lt_mul_right h3
    have hdiv_le : 624 * powerSum t e / (2 * (315 * t ^ e) - 624 * powerSum t e) ≤ K := by
      have hdp : 0 < 2 * (315 * t ^ e) - 624 * powerSum t e := by omega
      have hlt_k : 624 * powerSum t e < (K + 1) * (2 * (315 * t ^ e) - 624 * powerSum t e) := by
        have hgoal_mul : (K + 2) * (624 * powerSum t e) * (t - 1) < 2 * (K + 1) * (315 * t ^ e) * (t - 1) := by
          have h1 : (K + 2) * (624 * powerSum t e) * (t - 1) = (K + 2) * 624 * (powerSum t e * (t - 1)) := by ring
          have h2 : (K + 2) * 624 * (powerSum t e * (t - 1)) < (K + 2) * 624 * (t * t ^ e) :=
            Nat.mul_lt_mul_of_pos_left hps_lt (by positivity)
          have h3 : (K + 2) * 624 * t ≤ 2 * (K + 1) * 315 * (t - 1) := by
            have h6 := Nat.mul_le_mul_left 6 halg
            have hl : 6 * (104 * (K + 2) * t) = (K + 2) * 624 * t := by ring
            have hr : 6 * (105 * (K + 1) * (t - 1)) = 2 * (K + 1) * 315 * (t - 1) := by ring
            omega
          have h4 : (K + 2) * 624 * (t * t ^ e) ≤ 2 * (K + 1) * (315 * t ^ e) * (t - 1) := by
            calc (K + 2) * 624 * (t * t ^ e)
                = ((K + 2) * 624 * t) * t ^ e := by ring
              _ ≤ (2 * (K + 1) * 315 * (t - 1)) * t ^ e := Nat.mul_le_mul_right (t ^ e) h3
              _ = 2 * (K + 1) * (315 * t ^ e) * (t - 1) := by ring
          omega
        have hlt2 : (K + 2) * (624 * powerSum t e) < 2 * (K + 1) * (315 * t ^ e) := Nat.lt_of_mul_lt_mul_right hgoal_mul
        have hsub : (K + 1) * (2 * (315 * t ^ e) - 624 * powerSum t e) + (K + 1) * (624 * powerSum t e) = (K + 1) * (2 * (315 * t ^ e)) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hdf.le]
        have hlin : (K + 2) * (624 * powerSum t e) = 624 * powerSum t e + (K + 1) * (624 * powerSum t e) := by ring
        have hrhs : 2 * (K + 1) * (315 * t ^ e) = (K + 1) * (2 * (315 * t ^ e)) := by ring
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdp).mpr hlt_k)
    have hsu := (single_upper tail_r hab_t hdf rfl).1
    have hsu_K : r < (ys.length + 1) * (K + 2) := hsu.trans_le (Nat.mul_le_mul_left _ (by omega))
    have hpow_lim : 315 * t * r ^ (ys.length + 1) < 10^21 := by
      have hte : t ≤ t ^ e := Nat.le_self_pow (by omega) t
      have h1 : 315 * t * r ^ (ys.length + 1) ≤ 315 * t ^ e * number ((r, f) :: ys) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 315 hte) (power_min tail_r)
      exact h1.trans_lt hmt_lt
    have hcup := ceiling_bound (by omega : ys.length + 1 ≤ 6) hr_pr.pos hpow_lim hsu_K
    rwa [hceil] at hcup

  have ht_hi : t ≤ 613 := by
    by_contra! ht614
    have ht617 : 617 ≤ t := by
      have hchk : ∀ x < 617, 614 ≤ x → ¬ x.Prime := by decide +kernel
      by_contra! hlt; exact hchk t hlt ht614 ht_pr
    have hlen6 : ((t, e) :: (r, f) :: ys).length ≤ 6 := by
      by_contra! h7
      have h0 : 315 * pMin 617 7 ≤ b * q := by
        rw [ne]
        have htail617 : TailFits 617 ((t, e) :: (r, f) :: ys) := ⟨ht617, by omega, tail2.2.2⟩
        have hpm : pMin 617 7 ≤ number ((t, e) :: (r, f) :: ys) :=
          (pMin_mono_length (by decide : 1 ≤ 617) (by omega)).trans (pMin_le htail617)
        exact Nat.mul_le_mul_left 315 hpm
      exact (by decide +kernel : ¬ 315 * pMin 617 7 < 10^21) (h0.trans_lt bound)
    have hr619 : 619 ≤ r := by omega
    obtain _ | ⟨⟨u, g⟩, zs⟩ := ys
    · exact absurd rfl hys_ne
    have ⟨hru_2, _, hu_pr, _hu_odd, _hg_pos, tail_zs⟩ := tail_ys
    have hu631 : 631 ≤ u := by
      have hchk : ∀ x < 631, 621 ≤ x → ¬ x.Prime := by decide +kernel
      by_contra! hlt; exact hchk u hlt (by omega) hu_pr
    have hzs641 : TailFits 641 zs := by
      cases zs with
      | nil => trivial
      | cons z rest =>
        obtain ⟨hz_ge, _, hzp, hzo, hze, hzt⟩ := tail_zs
        have hz641 : 641 ≤ z.1 := by
          have hchk : ∀ x < 641, 633 ≤ x → ¬ x.Prime := by decide +kernel
          by_contra! hlt; exact hchk z.1 hlt (by omega) hzp
        exact ⟨hz641, by omega, hzp, hzo, hze, hzt⟩
    have hzs_le3 : zs.length ≤ 3 := by simp only [List.length_cons] at hlen6; omega
    have hrat_z := tail_ratio_bound (by decide : 2 ≤ 641) hzs641
    have hrat_z3 : divisorSum zs * 640 ^ 3 ≤ number zs * 641 ^ 3 := by
      have hp_le : 640 ^ (3 - zs.length) ≤ 641 ^ (3 - zs.length) := Nat.pow_le_pow_left (by decide) _
      have h1 := Nat.mul_le_mul hrat_z hp_le
      have e1 : 640 ^ zs.length * 640 ^ (3 - zs.length) = 640 ^ 3 := by rw [← pow_add, Nat.add_sub_of_le hzs_le3]
      have e2 : 641 ^ zs.length * 641 ^ (3 - zs.length) = 641 ^ 3 := by rw [← pow_add, Nat.add_sub_of_le hzs_le3]
      calc divisorSum zs * 640 ^ 3 = divisorSum zs * 640 ^ zs.length * 640 ^ (3 - zs.length) := by rw [mul_assoc, e1]
        _ ≤ number zs * 641 ^ zs.length * 641 ^ (3 - zs.length) := h1
        _ = number zs * 641 ^ 3 := by rw [mul_assoc, e2]
    have hst := powerSum_ratio_le (k := e) (B := 617) (by decide) ht617 ht_pr
    have hsr := powerSum_ratio_le (k := f) (B := 619) (by decide) hr619 hr_pr
    have hsu := powerSum_ratio_le (k := g) (B := 631) (by decide) hu631 hu_pr
    have hprod : (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (616 * 618 * 630 * 640 ^ 3) ≤
        (t ^ e * r ^ f * u ^ g * number zs) * (617 * 619 * 631 * 641 ^ 3) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hst hsr) hsu) hrat_z3
      calc (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (616 * 618 * 630 * 640 ^ 3)
          = (powerSum t e * 616) * (powerSum r f * 618) * (powerSum u g * 630) * (divisorSum zs * 640 ^ 3) := by ring
        _ ≤ (t ^ e * 617) * (r ^ f * 619) * (u ^ g * 631) * (number zs * 641 ^ 3) := h1
        _ = (t ^ e * r ^ f * u ^ g * number zs) * (617 * 619 * 631 * 641 ^ 3) := by ring
    have hnum_lt : 624 * (617 * 619 * 631 * 641 ^ 3) < 630 * (616 * 618 * 630 * 640 ^ 3) := by norm_num
    have hpos_m : 0 < t ^ e * r ^ f * u ^ g * number zs := by
      have := ht_pr.pos; have := hr_pr.pos; have := hu_pr.pos; have := tail_pos tail_zs; positivity
    have hnab : 624 * (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) <
        630 * (t ^ e * r ^ f * u ^ g * number zs) := by
      have hmul : 624 * (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (616 * 618 * 630 * 640 ^ 3) <
          630 * (t ^ e * r ^ f * u ^ g * number zs) * (616 * 618 * 630 * 640 ^ 3) := by
        calc 624 * (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (616 * 618 * 630 * 640 ^ 3)
            = 624 * ((powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (616 * 618 * 630 * 640 ^ 3)) := by ring
          _ ≤ 624 * ((t ^ e * r ^ f * u ^ g * number zs) * (617 * 619 * 631 * 641 ^ 3)) := Nat.mul_le_mul_left 624 hprod
          _ = (t ^ e * r ^ f * u ^ g * number zs) * (624 * (617 * 619 * 631 * 641 ^ 3)) := by ring
          _ < (t ^ e * r ^ f * u ^ g * number zs) * (630 * (616 * 618 * 630 * 640 ^ 3)) := Nat.mul_lt_mul_of_pos_left hnum_lt hpos_m
          _ = 630 * (t ^ e * r ^ f * u ^ g * number zs) * (616 * 618 * 630 * 640 ^ 3) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hds_eq : divisorSum ((u, g) :: zs) = powerSum u g * divisorSum zs := rfl
    have hnm_eq : number ((u, g) :: zs) = u ^ g * number zs := number_cons _ _
    rw [hds_eq, hnm_eq] at hab_tr
    have : 2 * (315 * t ^ e * r ^ f * (u ^ g * number zs)) = 630 * (t ^ e * r ^ f * u ^ g * number zs) := by ring
    have : 624 * powerSum t e * powerSum r f * (powerSum u g * divisorSum zs) = 624 * (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) := by ring
    omega
  have h_r_lt631 : 607 ≤ t → r < 631 := by
    intro ht607
    by_contra! hr631
    have hlen6 : ((t, e) :: (r, f) :: ys).length ≤ 6 := by
      by_contra! h7
      have h0 : 315 * pMin 607 7 ≤ b * q := by
        rw [ne]
        have htail607 : TailFits 607 ((t, e) :: (r, f) :: ys) := ⟨ht607, by omega, tail2.2.2⟩
        have hpm : pMin 607 7 ≤ number ((t, e) :: (r, f) :: ys) :=
          (pMin_mono_length (by decide : 1 ≤ 607) (by omega)).trans (pMin_le htail607)
        exact Nat.mul_le_mul_left 315 hpm
      exact (by decide +kernel : ¬ 315 * pMin 607 7 < 10^21) (h0.trans_lt bound)
    obtain _ | ⟨⟨u, g⟩, zs⟩ := ys
    · exact absurd rfl hys_ne
    have ⟨hru_2, _, hu_pr, _hu_odd, _hg_pos, tail_zs⟩ := tail_ys
    have hu641 : 641 ≤ u := by
      have hchk : ∀ x < 641, 633 ≤ x → ¬ x.Prime := by decide +kernel
      by_contra! hlt; exact hchk u hlt (by omega) hu_pr
    have hzs643 : TailFits 643 zs := tailFits_mono (by omega : 643 ≤ u + 2) tail_zs
    have hzs_le3 : zs.length ≤ 3 := by simp only [List.length_cons] at hlen6; omega
    have hrat_z := tail_ratio_bound (by decide : 2 ≤ 643) hzs643
    have hrat_z3 : divisorSum zs * 642 ^ 3 ≤ number zs * 643 ^ 3 := by
      have hp_le : 642 ^ (3 - zs.length) ≤ 643 ^ (3 - zs.length) := Nat.pow_le_pow_left (by decide) _
      have h1 := Nat.mul_le_mul hrat_z hp_le
      have e1 : 642 ^ zs.length * 642 ^ (3 - zs.length) = 642 ^ 3 := by rw [← pow_add, Nat.add_sub_of_le hzs_le3]
      have e2 : 643 ^ zs.length * 643 ^ (3 - zs.length) = 643 ^ 3 := by rw [← pow_add, Nat.add_sub_of_le hzs_le3]
      calc divisorSum zs * 642 ^ 3 = divisorSum zs * 642 ^ zs.length * 642 ^ (3 - zs.length) := by rw [mul_assoc, e1]
        _ ≤ number zs * 643 ^ zs.length * 643 ^ (3 - zs.length) := h1
        _ = number zs * 643 ^ 3 := by rw [mul_assoc, e2]
    have hst := powerSum_ratio_le (k := e) (B := 607) (by decide) ht607 ht_pr
    have hsr := powerSum_ratio_le (k := f) (B := 631) (by decide) hr631 hr_pr
    have hsu := powerSum_ratio_le (k := g) (B := 641) (by decide) hu641 hu_pr
    have hprod : (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (606 * 630 * 640 * 642 ^ 3) ≤
        (t ^ e * r ^ f * u ^ g * number zs) * (607 * 631 * 641 * 643 ^ 3) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hst hsr) hsu) hrat_z3
      calc (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (606 * 630 * 640 * 642 ^ 3)
          = (powerSum t e * 606) * (powerSum r f * 630) * (powerSum u g * 640) * (divisorSum zs * 642 ^ 3) := by ring
        _ ≤ (t ^ e * 607) * (r ^ f * 631) * (u ^ g * 641) * (number zs * 643 ^ 3) := h1
        _ = (t ^ e * r ^ f * u ^ g * number zs) * (607 * 631 * 641 * 643 ^ 3) := by ring
    have hnum_lt : 624 * (607 * 631 * 641 * 643 ^ 3) < 630 * (606 * 630 * 640 * 642 ^ 3) := by norm_num
    have hpos_m : 0 < t ^ e * r ^ f * u ^ g * number zs := by
      have := ht_pr.pos; have := hr_pr.pos; have := hu_pr.pos; have := tail_pos tail_zs; positivity
    have hnab : 624 * (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) <
        630 * (t ^ e * r ^ f * u ^ g * number zs) := by
      have hmul : 624 * (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (606 * 630 * 640 * 642 ^ 3) <
          630 * (t ^ e * r ^ f * u ^ g * number zs) * (606 * 630 * 640 * 642 ^ 3) := by
        calc 624 * (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (606 * 630 * 640 * 642 ^ 3)
            = 624 * ((powerSum t e * powerSum r f * powerSum u g * divisorSum zs) * (606 * 630 * 640 * 642 ^ 3)) := by ring
          _ ≤ 624 * ((t ^ e * r ^ f * u ^ g * number zs) * (607 * 631 * 641 * 643 ^ 3)) := Nat.mul_le_mul_left 624 hprod
          _ = (t ^ e * r ^ f * u ^ g * number zs) * (624 * (607 * 631 * 641 * 643 ^ 3)) := by ring
          _ < (t ^ e * r ^ f * u ^ g * number zs) * (630 * (606 * 630 * 640 * 642 ^ 3)) := Nat.mul_lt_mul_of_pos_left hnum_lt hpos_m
          _ = 630 * (t ^ e * r ^ f * u ^ g * number zs) * (606 * 630 * 640 * 642 ^ 3) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hds_eq : divisorSum ((u, g) :: zs) = powerSum u g * divisorSum zs := rfl
    have hnm_eq : number ((u, g) :: zs) = u ^ g * number zs := number_cons _ _
    rw [hds_eq, hnm_eq] at hab_tr
    have : 2 * (315 * t ^ e * r ^ f * (u ^ g * number zs)) = 630 * (t ^ e * r ^ f * u ^ g * number zs) := by ring
    have : 624 * powerSum t e * powerSum r f * (powerSum u g * divisorSum zs) = 624 * (powerSum t e * powerSum r f * powerSum u g * divisorSum zs) := by ring
    omega

  rw [hsig_tr, hne_tr]
  have ht_gt : 359 < t := hgt t ht_mem_b (by omega)
  have ht_lo : 367 ≤ t := by
    have hchk : ∀ x < 367, 360 ≤ x → ¬ x.Prime := by decide +kernel
    by_contra! hlt; exact hchk t hlt (by omega) ht_pr
  have ht_mem : t ∈ hiPrimes := by
    have hst := range_sound hchk_hiPrimes_pl.down (ht_pr.odd_of_ne_two (by omega)) ht_lo (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hst
    have hr : rough t = true := rough_sound ht_pr (by omega)
    have hc : hiPrimes.contains t = true := by rcases hst with (h | h) | h; exact absurd hr h; exact absurd (decide_eq_true ht_pr) h; exact h
    exact List.contains_iff_mem.mp hc
  simp only [hiPrimes, List.mem_cons, List.not_mem_nil, or_false] at ht_mem
  rcases ht_mem with rfl | ht_m_0
  · exact prime_t367 e r f ys hr_pr htr (h_r_bound (t0 := 367) (K := 145) (ct := 735) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_0 with rfl | ht_m_1
  · exact prime_t373 e r f ys hr_pr htr (h_r_bound (t0 := 373) (K := 144) (ct := 730) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_1 with rfl | ht_m_2
  · exact prime_t379 e r f ys hr_pr htr (h_r_bound (t0 := 379) (K := 143) (ct := 725) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_2 with rfl | ht_m_3
  · exact prime_t383 e r f ys hr_pr htr (h_r_bound (t0 := 383) (K := 143) (ct := 725) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_3 with rfl | ht_m_4
  · exact prime_t389 e r f ys hr_pr htr (h_r_bound (t0 := 389) (K := 142) (ct := 720) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_4 with rfl | ht_m_5
  · exact prime_t397 e r f ys hr_pr htr (h_r_bound (t0 := 397) (K := 141) (ct := 715) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_5 with rfl | ht_m_6
  · exact prime_t401 e r f ys hr_pr htr (h_r_bound (t0 := 401) (K := 140) (ct := 710) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_6 with rfl | ht_m_7
  · exact prime_t409 e r f ys hr_pr htr (h_r_bound (t0 := 409) (K := 139) (ct := 705) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_7 with rfl | ht_m_8
  · exact prime_t419 e r f ys hr_pr htr (h_r_bound (t0 := 419) (K := 138) (ct := 700) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_8 with rfl | ht_m_9
  · exact prime_t421 e r f ys hr_pr htr (h_r_bound (t0 := 421) (K := 138) (ct := 700) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_9 with rfl | ht_m_10
  · exact prime_t431 e r f ys hr_pr htr (h_r_bound (t0 := 431) (K := 137) (ct := 695) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_10 with rfl | ht_m_11
  · exact prime_t433 e r f ys hr_pr htr (h_r_bound (t0 := 433) (K := 137) (ct := 695) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_11 with rfl | ht_m_12
  · exact prime_t439 e r f ys hr_pr htr (h_r_bound (t0 := 439) (K := 136) (ct := 690) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_12 with rfl | ht_m_13
  · exact prime_t443 e r f ys hr_pr htr (h_r_bound (t0 := 443) (K := 136) (ct := 690) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_13 with rfl | ht_m_14
  · exact prime_t449 e r f ys hr_pr htr (h_r_bound (t0 := 449) (K := 135) (ct := 685) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_14 with rfl | ht_m_15
  · exact prime_t457 e r f ys hr_pr htr (h_r_bound (t0 := 457) (K := 135) (ct := 685) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_15 with rfl | ht_m_16
  · exact prime_t461 e r f ys hr_pr htr (h_r_bound (t0 := 461) (K := 134) (ct := 680) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_16 with rfl | ht_m_17
  · exact prime_t463 e r f ys hr_pr htr (h_r_bound (t0 := 463) (K := 134) (ct := 680) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_17 with rfl | ht_m_18
  · exact prime_t467 e r f ys hr_pr htr (h_r_bound (t0 := 467) (K := 134) (ct := 680) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_18 with rfl | ht_m_19
  · exact prime_t479 e r f ys hr_pr htr (h_r_bound (t0 := 479) (K := 133) (ct := 675) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_19 with rfl | ht_m_20
  · exact prime_t487 e r f ys hr_pr htr (h_r_bound (t0 := 487) (K := 132) (ct := 670) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_20 with rfl | ht_m_21
  · exact prime_t491 e r f ys hr_pr htr (h_r_bound (t0 := 491) (K := 132) (ct := 670) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_21 with rfl | ht_m_22
  · exact prime_t499 e r f ys hr_pr htr (h_r_bound (t0 := 499) (K := 131) (ct := 665) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_22 with rfl | ht_m_23
  · exact prime_t503 e r f ys hr_pr htr (h_r_bound (t0 := 503) (K := 131) (ct := 665) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_23 with rfl | ht_m_24
  · exact prime_t509 e r f ys hr_pr htr (h_r_bound (t0 := 509) (K := 131) (ct := 665) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_24 with rfl | ht_m_25
  · exact prime_t521 e r f ys hr_pr htr (h_r_bound (t0 := 521) (K := 130) (ct := 660) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_25 with rfl | ht_m_26
  · exact prime_t523 e r f ys hr_pr htr (h_r_bound (t0 := 523) (K := 130) (ct := 660) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_26 with rfl | ht_m_27
  · exact prime_t541 e r f ys hr_pr htr (h_r_bound (t0 := 541) (K := 129) (ct := 655) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_27 with rfl | ht_m_28
  · exact prime_t547 e r f ys hr_pr htr (h_r_bound (t0 := 547) (K := 128) (ct := 650) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_28 with rfl | ht_m_29
  · exact prime_t557 e r f ys hr_pr htr (h_r_bound (t0 := 557) (K := 128) (ct := 650) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_29 with rfl | ht_m_30
  · exact prime_t563 e r f ys hr_pr htr (h_r_bound (t0 := 563) (K := 127) (ct := 645) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_30 with rfl | ht_m_31
  · exact prime_t569 e r f ys hr_pr htr (h_r_bound (t0 := 569) (K := 127) (ct := 645) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_31 with rfl | ht_m_32
  · exact prime_t571 e r f ys hr_pr htr (h_r_bound (t0 := 571) (K := 127) (ct := 645) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_32 with rfl | ht_m_33
  · exact prime_t577 e r f ys hr_pr htr (h_r_bound (t0 := 577) (K := 127) (ct := 645) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_33 with rfl | ht_m_34
  · exact prime_t587 e r f ys hr_pr htr (h_r_bound (t0 := 587) (K := 126) (ct := 640) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_34 with rfl | ht_m_35
  · exact prime_t593 e r f ys hr_pr htr (h_r_bound (t0 := 593) (K := 126) (ct := 640) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_35 with rfl | ht_m_36
  · exact prime_t599 e r f ys hr_pr htr (h_r_bound (t0 := 599) (K := 126) (ct := 640) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_36 with rfl | ht_m_37
  · exact prime_t601 e r f ys hr_pr htr (h_r_bound (t0 := 601) (K := 126) (ct := 640) (by decide) (by norm_num) (by decide +kernel) rfl) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  rcases ht_m_37 with rfl | ht_m_38
  · exact prime_t607 e r f ys hr_pr htr (h_r_lt631 (by decide)) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr
  · subst ht_m_38; exact prime_t613 e r f ys hr_pr htr (h_r_lt631 (by decide)) he_pos hf_pos tail_ys single_ys hys_ne hmin_ys hlu_ys hnlt_tr hab_tr hprim_tr h4E_tr hE12_tr

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro b q hv3 h5b hne5 h6 h7b hgt307 hgt hb hq _hq3 _hcop largest n bound odd abundant primitive three_n h4 E P R G _hnotE _hGE _hEpos _hLG
  have hgt4 : ¬ (b * q).primeFactors.card ≤ 4 := fun h => h4 (Or.inl h)
  obtain ⟨T, hT, eT⟩ := OMA.ThreeHighSingle.represent b q hv3 h5b hne5 h6 h7b hgt307 hgt hb hq largest bound odd abundant primitive three_n hgt4
  have hE_nat : (E : ℤ) = (((∑ d ∈ (b * q).divisors, d) - 2 * (b * q) : ℕ) : ℤ) := by
    have hsig : (ArithmeticFunction.sigma 1 (b * q) : ℕ) = ∑ d ∈ (b * q).divisors, d := by
      simp [ArithmeticFunction.sigma_apply]
    have hab : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp abundant
    dsimp only [E, n]
    rw [hsig]; omega
  refine ⟨T, ?_, ?_⟩
  · intro d hd
    refine Finset.mem_filter.mpr ⟨hT hd, ?_⟩
    have hd_le : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
    rw [hE_nat, ← eT]; exact_mod_cast hd_le
  · rw [hE_nat, ← eT]; simp
