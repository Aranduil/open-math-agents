import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H3_R1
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



def reachBits : List ℕ → ℕ
  | [] => 1
  | d :: ds => let b := reachBits ds; b ||| (b <<< d)

def checkAllRange (b lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => Nat.testBit b lo && checkAllRange b (lo + 1) k

def checkDown (b g : ℕ) : ℕ → Bool
  | 0 => Nat.testBit b 0
  | j + 1 =>
    ((List.range g).any fun off => decide (off ≤ j + 1) && Nat.testBit b (j + 1 - off)) &&
    checkDown b g j

def checkUp (b g : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    ((List.range g).any fun off => Nat.testBit b (j + 1 + off)) &&
    checkUp b g j

def checkTail (cur L : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (2 * L ≤ cur + 1 ∧ d ≤ cur + 1 - 2 * L) && checkTail (cur + d) L ds

def checkSeed (y s_y L g : ℕ) (A B : List ℕ) : Bool :=
  let all := A ++ B
  decide (all.Nodup) &&
  all.all (fun d => decide (d ∣ y ∧ d < y)) &&
  decide (all.sum + y = s_y) &&
  decide (2 * L ≤ A.sum) &&
  (let b := reachBits A
   checkAllRange b L (A.sum + 1 - 2 * L) &&
   checkDown b g (L - 1) &&
   checkUp b g L) &&
  checkTail A.sum L B

def checkModRes (x0 p M : ℕ) (Ax : List ℕ) : Bool :=
  decide (Ax.Nodup) &&
  Ax.all (fun d => decide (d ∣ x0)) &&
  (let b := reachBits Ax
   (List.range p).all fun r =>
     (List.range (M + 1)).any fun v => decide (v % p = r) && Nat.testBit b v)

def checkMod12Excl (n0 L : ℕ) (excl : List ℕ) (As : List ℕ) : Bool :=
  decide (As.Nodup) &&
  As.all (fun d => decide (d ∣ n0)) &&
  (let b := reachBits As
   (List.range L).all fun z =>
     !(decide (30 ≤ z ∧ z % 12 = 6)) || excl.contains z || Nat.testBit b z)

def bootLift (g L capM maxL : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, m, s => Nat.ble capM m || Nat.ble (2 * m) s
  | i + 1, b, m, s =>
    Nat.ble capM m || Nat.ble (2 * m) s ||
    (let c := ceiling m (s / (2 * m - s) + 2) maxL
     Nat.ble (g * c + 2 * L + m) s &&
     testRange b (min (capM / m + 1) c) fun t =>
       !(rough t) || powers t capM m s (bootLift g L capM maxL i (t + 2)))

structure Base2Case where
  p3 : ℕ
  p4 : ℕ
  k3 : ℕ
  M3 : ℕ
  M4 : ℕ
  A : List ℕ
  B : List ℕ
  A3 : List ℕ
  A4 : List ℕ

def checkBase2 (L g capM maxL : ℕ) (c : Base2Case) : Bool :=
  let y0 := 15 * c.p3 ^ c.k3 * c.p4
  let sy0 := 24 * powerSum c.p3 c.k3 * (c.p4 + 1)
  let Py0 := sy0 - y0
  decide (y0 < sy0) &&
  decide ((2 * g + 1) * (2 * L + 8 * g + 8) ≤ Py0) &&
  decide (c.M3 + c.p3 * L + L ≤ Py0 + 1) &&
  decide (2 * c.p3 * L + 2 ≤ (c.p3 - 1) * Py0) &&
  decide (c.M4 + c.p4 * L + L ≤ Py0 + 1) &&
  decide (2 * c.p4 * L + 2 ≤ (c.p4 - 1) * Py0) &&
  decide (capM ≤ y0 * 13 ^ 6) &&
  checkSeed y0 sy0 L g c.A c.B &&
  checkModRes (15 * c.p4) c.p3 c.M3 c.A3 &&
  checkModRes (15 * c.p3 ^ c.k3) c.p4 c.M4 c.A4 &&
  powLoop c.p3 capM (fun m s => powers c.p4 capM m s (bootLift g L capM maxL 6 (c.p4 + 2)))
    30 (15 * c.p3 ^ (c.k3 - 1)) (24 * powerSum c.p3 (c.k3 - 1)) 24

structure Base3Case where
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  M3 : ℕ
  M4 : ℕ
  M5 : ℕ
  A : List ℕ
  B : List ℕ
  A3 : List ℕ
  A4 : List ℕ
  A5 : List ℕ
  g6 : List ℕ
  As : List ℕ

def checkBase3 (L g capM maxL : ℕ) (c : Base3Case) : Bool :=
  let y0 := 15 * c.p3 * c.p4 * c.p5
  let sy0 := 24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1)
  let Py0 := sy0 - y0
  decide (y0 < sy0) &&
  decide ((2 * g + 1) * (2 * L + 8 * g + 8) ≤ Py0) &&
  decide (c.M3 + c.p3 * L + L ≤ Py0 + 1) &&
  decide (2 * c.p3 * L + 2 ≤ (c.p3 - 1) * Py0) &&
  decide (c.M4 + c.p4 * L + L ≤ Py0 + 1) &&
  decide (2 * c.p4 * L + 2 ≤ (c.p4 - 1) * Py0) &&
  decide (c.M5 + c.p5 * L + L ≤ Py0 + 1) &&
  decide (2 * c.p5 * L + 2 ≤ (c.p5 - 1) * Py0) &&
  decide (capM ≤ y0 * 13 ^ 6) &&
  checkSeed y0 sy0 L g c.A c.B &&
  checkModRes (15 * c.p4 * c.p5) c.p3 c.M3 c.A3 &&
  checkModRes (15 * c.p3 * c.p5) c.p4 c.M4 c.A4 &&
  checkModRes (15 * c.p3 * c.p4) c.p5 c.M5 c.A5 &&
  checkMod12Excl y0 L c.g6 c.As &&
  powers c.p3 capM 15 24 (fun m s =>
    powers c.p4 capM m s (fun m s =>
      powers c.p5 capM m s (bootLift g L capM maxL 6 (c.p5 + 2))))

def isPrimeSmall (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d => decide (d < 2 ∨ p < d * d ∨ p % d ≠ 0)

def possible1 (A B cap rmax a c : ℕ) : Bool :=
  (List.range rmax).any fun r =>
    decide (1 ≤ r ∧ a * pMin c r ≤ cap ∧ A * ((a - 1) * pDen c r) < B * (a * pNum c r))

def possible2 (A B cap rmax a b c : ℕ) : Bool :=
  (List.range rmax).any fun r =>
    decide (1 ≤ r ∧ a * b * pMin c r ≤ cap ∧ A * ((a - 1) * (b - 1) * pDen c r) < B * (a * b * pNum c r))

def possible3 (A B cap rmax a b c d : ℕ) : Bool :=
  (List.range rmax).any fun r =>
    decide (1 ≤ r ∧ a * b * c * pMin d r ≤ cap ∧ A * ((a - 1) * (b - 1) * (c - 1) * pDen d r) < B * (a * b * c * pNum d r))

def ok15 (x : ℕ) : Bool :=
  x == 0 || x == 1 || x == 3 || x == 4 || x == 5 || x == 6 || x == 8 || x == 9 ||
  x == 15 || x == 16 || x == 18 || x == 19 || x == 20 || x == 21 || x == 23 || x == 24

def rep15 (z p : ℕ) : Bool :=
  [1, 3, 4, 5, 6, 8, 9].any fun c => decide (c * p ≤ z) && ok15 (z - c * p)

def step15 (z k minRem : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q m s : ℕ) : Bool :=
  Nat.ble (2 * m) s ||
  (let d := 2 * m - s
   let a := s / d + 1
   let lo := max q a
   (Nat.blt 1 minRem || !(Nat.beq ((s - z) % d) 0) || Nat.blt ((s - z) / d) q ||
    Nat.ble (10^21) (m * ((s - z) / d)) || rep15 z ((s - z) / d)) &&
   (Nat.ble (10^21) (m * (lo * lo)) || sieve m s z (noSuffix s lo) ||
    testRange lo (ceiling m (a + 1) k) fun t =>
      !(rough t) || rep15 z t || powers t ((10^21 - 1) / t + 1) m s (next (t + 2))))

def walk15 (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k + 1, minRem, q, m, s => step15 z (k + 1) minRem (walk15 z k (minRem - 1)) q m s

def walk15Step (z k minRem m s : ℕ) (t : ℕ) : Bool :=
  !(rough t) || rep15 z t || powers t ((10^21 - 1) / t + 1) m s (walk15 z k (minRem - 1) (t + 2))

theorem walk15_from_testOdd {z k minRem q m s count start : ℕ}
    (hhead : (Nat.blt 1 minRem || !(Nat.beq ((s - z) % (2 * m - s)) 0) || Nat.blt ((s - z) / (2 * m - s)) q ||
      Nat.ble (10^21) (m * ((s - z) / (2 * m - s))) || rep15 z ((s - z) / (2 * m - s))) = true)
    (hst : (if Nat.beq ((max q (s / (2 * m - s) + 1)) % 2) 1 then max q (s / (2 * m - s) + 1) else max q (s / (2 * m - s) + 1) + 1) = start)
    (hcnt : ((ceiling m (s / (2 * m - s) + 1 + 1) (k + 1) - start + 1) / 2) = count)
    (hodd : testOdd (walk15Step z k minRem m s) count start = true) :
    walk15 z (k + 1) minRem q m s = true := by
  have hr : testRange (max q (s / (2 * m - s) + 1)) (ceiling m (s / (2 * m - s) + 1 + 1) (k + 1))
      (fun t => !(rough t) || rep15 z t || powers t ((10^21 - 1) / t + 1) m s (walk15 z k (minRem - 1) (t + 2))) = true := by
    unfold testRange; dsimp only; rw [hst, hcnt]; exact hodd
  unfold walk15 step15; dsimp only; rw [hhead, hr]; simp

theorem powLoop_split_eq {p cap k k1 m s s0 m1 s1 : ℕ} {f : ℕ → ℕ → Bool}
    (hk : k + 1 = k1) (hm : m * p = m1) (hs : s * p + s0 = s1) (hlt : Nat.ble cap m1 = false)
    (h1 : (Nat.ble cap m1 || f m1 s1) = true)
    (h2 : powLoop p cap f k m1 s1 s0 = true) :
    powLoop p cap f k1 m s s0 = true := by
  subst hk; unfold powLoop; dsimp only; rw [hm, hs, hlt]; simp only [Bool.false_or]
  rw [hlt, Bool.false_or] at h1; exact (Bool.and_eq_true _ _).mpr ⟨h1, h2⟩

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

theorem or_right_true {a b : Bool} (h : b = true) : (a || b) = true := by
  simp [h]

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



private theorem isPrimeSmall_of_prime {p : ℕ} (hp : p.Prime) : isPrimeSmall p = true := by
  unfold isPrimeSmall
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  rw [List.mem_range] at hd
  by_cases h2 : d < 2
  · exact Or.inl h2
  · right; right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private theorem unpack_all1 {N : ℕ} {f : ℕ → Bool} {L : List ℕ}
    (h : ((List.range N).all fun p => !(f p) || L.contains p) = true)
    {p : ℕ} (hp : p < N) (hf : f p = true) : p ∈ L := by
  have h1 := List.all_eq_true.mp h p (List.mem_range.mpr hp)
  simp only [hf, Bool.not_true, Bool.false_or] at h1
  exact List.contains_iff_mem.mp h1

private theorem unpack_all2 {N1 N2 : ℕ} {f1 : ℕ → Bool} {f2 : ℕ → ℕ → Bool} {L : List (ℕ × ℕ)}
    (h : ((List.range N1).all fun p => !(f1 p) || (List.range N2).all fun r => !(f2 p r) || L.contains (p, r)) = true)
    {p r : ℕ} (hp : p < N1) (hr : r < N2) (hf1 : f1 p = true) (hf2 : f2 p r = true) : (p, r) ∈ L := by
  have h1 := List.all_eq_true.mp h p (List.mem_range.mpr hp)
  simp only [hf1, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr hr)
  simp only [hf2, Bool.not_true, Bool.false_or] at h2
  exact List.contains_iff_mem.mp h2

private theorem unpack_all3 {N1 N2 N3 : ℕ} {f1 : ℕ → Bool} {f2 : ℕ → ℕ → Bool} {f3 : ℕ → ℕ → ℕ → Bool} {L : List (ℕ × ℕ × ℕ)}
    (h : ((List.range N1).all fun p => !(f1 p) || (List.range N2).all fun q => !(f2 p q) ||
      (List.range N3).all fun r => !(f3 p q r) || L.contains (p, q, r)) = true)
    {p q r : ℕ} (hp : p < N1) (hq : q < N2) (hr : r < N3)
    (hf1 : f1 p = true) (hf2 : f2 p q = true) (hf3 : f3 p q r = true) : (p, q, r) ∈ L := by
  have h1 := List.all_eq_true.mp h p (List.mem_range.mpr hp)
  simp only [hf1, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr hq)
  simp only [hf2, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 r (List.mem_range.mpr hr)
  simp only [hf3, Bool.not_true, Bool.false_or] at h3
  exact List.contains_iff_mem.mp h3

private theorem powerSum_mul_step (p k : ℕ) : powerSum p (k + 1) = powerSum p k * p + 1 := by
  rw [powerSum_succ_mul, mul_comm]

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have h : ArithmeticFunction.sigma 1 (p ^ 1) = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    ArithmeticFunction.sigma_one_apply_prime_pow hp
  rw [pow_one, ← powerSum_eq_sum, powerSum, powerSum, pow_one, add_comm] at h
  exact h

private theorem prime_ge7_not_dvd_15 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ p ∣ 15 := by
  intro hd
  have hle : p ≤ 15 := Nat.le_of_dvd (by decide) hd
  have hchk : ∀ x ≤ 15, 7 ≤ x → x.Prime → ¬ x ∣ 15 := by decide +kernel
  exact hchk p hle h7 hp hd

private theorem list_sum_toFinset_eq {l : List ℕ} (hnd : l.Nodup) : ∑ d ∈ l.toFinset, d = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [ha]), ih hnd', List.sum_cons]

private theorem powerSum_lim {p e : ℕ} (hp : 1 ≤ p) : (p - 1) * powerSum p e < p * p ^ e := by
  have h : (p - 1) * powerSum p e + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp [powerSum]; omega
    | succ k ih =>
      rw [powerSum_mul_step, mul_add, mul_one, ← mul_assoc, pow_succ]
      have h1 := congrArg (· * p) ih
      simp only [add_mul, one_mul] at h1
      omega
  rw [pow_succ'] at h; omega

private theorem sub_one_rat {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : (a - 1) * b ≤ a * (b - 1) := by
  have h1 : (a - 1) * b + b = a * b := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left b ha)]
  have h2 : a * (b - 1) + a = a * b := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right a (by omega))]
  omega

private theorem no_5prime_1 {A B p4 e4 q p_lo q_lo : ℕ}
    (hA : B * p_lo * (q_lo + 1) ≤ A * (p_lo - 1) * q_lo)
    (hp : p_lo ≤ p4) (hplo : 2 ≤ p_lo) (hq : q_lo ≤ q) (hqlo : 1 ≤ q_lo)
    (h5 : A * (p4 ^ e4 * q) < B * (powerSum p4 e4 * (1 + q))) : False := by
  have hlim := powerSum_lim (p := p4) (e := e4) (by omega)
  have h1 := Nat.mul_lt_mul_of_pos_left h5 (by omega : 0 < p4 - 1)
  have h2 := Nat.mul_le_mul_left B (Nat.mul_le_mul_right (1 + q) hlim.le)
  have h3 : A * (p4 - 1) * q * p4 ^ e4 < B * p4 * (1 + q) * p4 ^ e4 := by
    have ha : (p4 - 1) * (A * (p4 ^ e4 * q)) = A * (p4 - 1) * q * p4 ^ e4 := by ring
    have hb : (p4 - 1) * (B * (powerSum p4 e4 * (1 + q))) = B * ((p4 - 1) * powerSum p4 e4 * (1 + q)) := by ring
    have hc : B * (p4 * p4 ^ e4 * (1 + q)) = B * p4 * (1 + q) * p4 ^ e4 := by ring
    linarith only [h1, h2, ha, hb, hc]
  have h4 : A * (p4 - 1) * q < B * p4 * (1 + q) := Nat.lt_of_mul_lt_mul_right h3
  have hp_rat : (p_lo - 1) * p4 ≤ p_lo * (p4 - 1) := sub_one_rat (by omega) hp
  have hq_rat : q_lo * (1 + q) ≤ (q_lo + 1) * q := by nlinarith only [hq]
  have hs := Nat.mul_lt_mul_of_pos_left h4 (Nat.mul_pos (by omega : 0 < p_lo) hqlo)
  have hlo := Nat.mul_le_mul_left (A * q_lo * q) hp_rat
  have hhi := Nat.mul_le_mul_left (B * p_lo * p4) hq_rat
  have hcmp := Nat.mul_le_mul_right (p4 * q) hA
  have e1 : p_lo * q_lo * (A * (p4 - 1) * q) = A * q_lo * q * (p_lo * (p4 - 1)) := by ring
  have e2 : A * q_lo * q * ((p_lo - 1) * p4) = A * (p_lo - 1) * q_lo * (p4 * q) := by ring
  have e3 : p_lo * q_lo * (B * p4 * (1 + q)) = B * p_lo * p4 * (q_lo * (1 + q)) := by ring
  have e4' : B * p_lo * p4 * ((q_lo + 1) * q) = B * p_lo * (q_lo + 1) * (p4 * q) := by ring
  linarith only [hs, hlo, hhi, hcmp, e1, e2, e3, e4']

private theorem no_5prime_2 {A B p3 e3 p4 e4 q p3_lo p4_lo q_lo : ℕ}
    (hA : B * p3_lo * p4_lo * (q_lo + 1) ≤ A * (p3_lo - 1) * (p4_lo - 1) * q_lo)
    (hp3 : p3_lo ≤ p3) (hp4 : p4_lo ≤ p4) (h3lo : 2 ≤ p3_lo) (h4lo : 2 ≤ p4_lo) (hq : q_lo ≤ q) (hqlo : 1 ≤ q_lo)
    (h5 : A * (p3 ^ e3 * p4 ^ e4 * q) < B * (powerSum p3 e3 * powerSum p4 e4 * (1 + q))) : False := by
  have hlim := Nat.mul_lt_mul'' (powerSum_lim (p := p3) (e := e3) (by omega)) (powerSum_lim (p := p4) (e := e4) (by omega))
  have h1 := Nat.mul_lt_mul_of_pos_left h5 (Nat.mul_pos (by omega : 0 < p3 - 1) (by omega : 0 < p4 - 1))
  have h2 := Nat.mul_le_mul_left B (Nat.mul_le_mul_right (1 + q) hlim.le)
  have h3 : A * ((p3 - 1) * (p4 - 1)) * q * (p3 ^ e3 * p4 ^ e4) < B * (p3 * p4) * (1 + q) * (p3 ^ e3 * p4 ^ e4) := by
    have ha : (p3 - 1) * (p4 - 1) * (A * (p3 ^ e3 * p4 ^ e4 * q)) = A * ((p3 - 1) * (p4 - 1)) * q * (p3 ^ e3 * p4 ^ e4) := by ring
    have hb : (p3 - 1) * (p4 - 1) * (B * (powerSum p3 e3 * powerSum p4 e4 * (1 + q))) =
        B * ((p3 - 1) * powerSum p3 e3 * ((p4 - 1) * powerSum p4 e4) * (1 + q)) := by ring
    have hc : B * (p3 * p3 ^ e3 * (p4 * p4 ^ e4) * (1 + q)) = B * (p3 * p4) * (1 + q) * (p3 ^ e3 * p4 ^ e4) := by ring
    linarith only [h1, h2, ha, hb, hc]
  have h4 : A * ((p3 - 1) * (p4 - 1)) * q < B * (p3 * p4) * (1 + q) := Nat.lt_of_mul_lt_mul_right h3
  have hp3_rat : (p3_lo - 1) * p3 ≤ p3_lo * (p3 - 1) := sub_one_rat (by omega) hp3
  have hp4_rat : (p4_lo - 1) * p4 ≤ p4_lo * (p4 - 1) := sub_one_rat (by omega) hp4
  have hp_rat := Nat.mul_le_mul hp3_rat hp4_rat
  have hq_rat : q_lo * (1 + q) ≤ (q_lo + 1) * q := by nlinarith only [hq]
  have hs := Nat.mul_lt_mul_of_pos_left h4 (Nat.mul_pos (Nat.mul_pos (by omega : 0 < p3_lo) (by omega : 0 < p4_lo)) hqlo)
  have hlo := Nat.mul_le_mul_left (A * q_lo * q) hp_rat
  have hhi := Nat.mul_le_mul_left (B * p3_lo * p4_lo * (p3 * p4)) hq_rat
  have hcmp := Nat.mul_le_mul_right (p3 * p4 * q) hA
  have e1 : p3_lo * p4_lo * q_lo * (A * ((p3 - 1) * (p4 - 1)) * q) = A * q_lo * q * (p3_lo * (p3 - 1) * (p4_lo * (p4 - 1))) := by ring
  have e2 : A * q_lo * q * ((p3_lo - 1) * p3 * ((p4_lo - 1) * p4)) = A * (p3_lo - 1) * (p4_lo - 1) * q_lo * (p3 * p4 * q) := by ring
  have e3 : p3_lo * p4_lo * q_lo * (B * (p3 * p4) * (1 + q)) = B * p3_lo * p4_lo * (p3 * p4) * (q_lo * (1 + q)) := by ring
  have e4' : B * p3_lo * p4_lo * (p3 * p4) * ((q_lo + 1) * q) = B * p3_lo * p4_lo * (q_lo + 1) * (p3 * p4 * q) := by ring
  linarith only [hs, hlo, hhi, hcmp, e1, e2, e3, e4']

private theorem no_6prime_131923 {e3 e4 e5 q : ℕ} (hq : 29 ≤ q)
    (h5 : 5 * (13 ^ e3 * (19 ^ e4 * 23 ^ e5) * q) < 4 * (powerSum 13 e3 * (powerSum 19 e4 * powerSum 23 e5) * (1 + q))) : False := by
  have hlim3 := powerSum_lim (p := 13) (e := e3) (by decide)
  have hlim4 := powerSum_lim (p := 19) (e := e4) (by decide)
  have hlim5 := powerSum_lim (p := 23) (e := e5) (by decide)
  have hlim := Nat.mul_lt_mul'' hlim3 (Nat.mul_lt_mul'' hlim4 hlim5)
  have h1 := Nat.mul_lt_mul_of_pos_left h5 (by decide : 0 < 12 * 18 * 22)
  have h2 := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (1 + q) hlim.le)
  have h3 : 5 * (12 * 18 * 22) * q * (13 ^ e3 * (19 ^ e4 * 23 ^ e5)) <
      4 * (13 * 19 * 23) * (1 + q) * (13 ^ e3 * (19 ^ e4 * 23 ^ e5)) := by
    have ha : 12 * 18 * 22 * (5 * (13 ^ e3 * (19 ^ e4 * 23 ^ e5) * q)) =
        5 * (12 * 18 * 22) * q * (13 ^ e3 * (19 ^ e4 * 23 ^ e5)) := by ring
    have hb : 12 * 18 * 22 * (4 * (powerSum 13 e3 * (powerSum 19 e4 * powerSum 23 e5) * (1 + q))) =
        4 * ((13 - 1) * powerSum 13 e3 * ((19 - 1) * powerSum 19 e4 * ((23 - 1) * powerSum 23 e5)) * (1 + q)) := by ring
    have hc : 4 * (13 * 13 ^ e3 * (19 * 19 ^ e4 * (23 * 23 ^ e5)) * (1 + q)) =
        4 * (13 * 19 * 23) * (1 + q) * (13 ^ e3 * (19 ^ e4 * 23 ^ e5)) := by ring
    linarith only [h1, h2, ha, hb, hc]
  have h4 : 5 * (12 * 18 * 22) * q < 4 * (13 * 19 * 23) * (1 + q) := Nat.lt_of_mul_lt_mul_right h3
  omega

private theorem powerSum_add_eq (p a u : ℕ) (hu : 1 ≤ u) :
    powerSum p (a + u) = powerSum p a * p ^ u + powerSum p (u - 1) := by
  induction u with
  | zero => omega
  | succ u ih =>
    rcases u with _ | u
    · simp only [Nat.zero_add, Nat.sub_self, pow_one, show powerSum p 0 = 1 by rfl]
      exact powerSum_mul_step p a
    · rw [show a + (u + 1 + 1) = (a + (u + 1)) + 1 by omega, powerSum_mul_step, ih (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [powerSum_mul_step p u, pow_succ]
      ring

private theorem powLoop_ge_sound {p cap m s a j : ℕ} {f : ℕ → ℕ → Bool}
    (hp5 : 5 ≤ p) (hja : a < j) (mp : 0 < m) (hcap : cap ≤ 10^21)
    (hlt : m * p ^ j < cap)
    (hok : powLoop p cap f 30 (m * p ^ a) (s * powerSum p a) s = true) :
    f (m * p ^ j) (s * powerSum p j) = true := by
  have hj30 : j ≤ 30 := by
    by_contra! bad
    have h1 : 5 ^ 31 ≤ m * p ^ j :=
      (Nat.pow_le_pow_left hp5 31).trans
        ((Nat.pow_le_pow_right (by omega : 0 < p) bad).trans (Nat.le_mul_of_pos_left _ mp))
    have h2 : 10^21 < 5 ^ 31 := by norm_num
    omega
  have go : ∀ k u m0 s0, 1 ≤ u → u ≤ k → m0 * p ^ u < cap →
      powLoop p cap f k m0 s0 s = true →
      f (m0 * p ^ u) (s0 * p ^ u + s * powerSum p (u - 1)) = true := by
    intro k
    induction k with
    | zero => intro u _ _ hu hle; omega
    | succ k ih =>
      intro u m0 s0 hu hle hlt' hok'
      simp only [powLoop, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok'
      have hstep : m0 * p < cap :=
        (Nat.mul_le_mul_left m0 (Nat.le_self_pow (by omega) p)).trans_lt hlt'
      have hok2 := hok'.resolve_left (by omega)
      rcases eq_or_lt_of_le hu with rfl | hgt
      · simpa [powerSum] using hok2.1
      · have hlt2 : (m0 * p) * p ^ (u - 1) < cap := by
          rw [mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega]; exact hlt'
        have hres := ih (u - 1) (m0 * p) (s0 * p + s) (by omega) (by omega) hlt2 hok2.2
        have hm_eq : m0 * p * p ^ (u - 1) = m0 * p ^ u := by
          rw [mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega]
        have hs_eq : (s0 * p + s) * p ^ (u - 1) + s * powerSum p (u - 1 - 1) =
            s0 * p ^ u + s * powerSum p (u - 1) := by
          have hps : powerSum p (u - 1) = p ^ (u - 1) + powerSum p (u - 1 - 1) := by
            cases hu' : u - 1 with
            | zero => omega
            | succ r => simp only [Nat.add_sub_cancel]; rw [powerSum, add_comm]
          rw [hps, add_mul, mul_assoc, ← pow_succ', show u - 1 + 1 = u by omega, mul_add]
          ring
        rwa [hm_eq, hs_eq] at hres
  have hres := go 30 (j - a) (m * p ^ a) (s * powerSum p a) (by omega) (by omega)
    (by rw [mul_assoc, ← pow_add, show a + (j - a) = j by omega]; exact hlt) hok
  have hm_eq : m * p ^ a * p ^ (j - a) = m * p ^ j := by
    rw [mul_assoc, ← pow_add, show a + (j - a) = j by omega]
  have hs_eq : s * powerSum p a * p ^ (j - a) + s * powerSum p (j - a - 1) = s * powerSum p j := by
    have := powerSum_add_eq p a (j - a) (by omega)
    rw [show a + (j - a) = j by omega] at this
    rw [this]; ring
  rwa [hm_eq, hs_eq] at hres

private theorem reachBits_sound {ds : List ℕ} {x : ℕ} (hnd : ds.Nodup)
    (hb : Nat.testBit (reachBits ds) x = true) :
    ∃ s ⊆ ds.toFinset, ∑ a ∈ s, a = x := by
  induction ds generalizing x with
  | nil =>
    simp only [reachBits] at hb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at hb
    subst hx0; exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    simp only [reachBits, Nat.testBit_lor, Bool.or_eq_true] at hb
    have ⟨hd_nmem, hnd'⟩ := List.nodup_cons.mp hnd
    rcases hb with h1 | h2
    · obtain ⟨s, hs, e⟩ := ih hnd' h1
      exact ⟨s, hs.trans (fun a ha => by simp [List.mem_toFinset.mp ha]), e⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨s, hs, e⟩ := ih hnd' h2.2
      have hd_ns : d ∉ s := fun h => hd_nmem (List.mem_toFinset.mp (hs h))
      refine ⟨insert d s, ?_, by rw [Finset.sum_insert hd_ns, e]; omega⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp
      · simp [List.mem_toFinset.mp (hs ha')]

private theorem checkAllRange_sound {b lo k x : ℕ}
    (hok : checkAllRange b lo k = true) (hlo : lo ≤ x) (hhi : x < lo + k) :
    Nat.testBit b x = true := by
  induction k generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [checkAllRange, Bool.and_eq_true] at hok
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact hok.1
    · exact ih hok.2 (by omega) (by omega)

private theorem checkDown_sound {b g m j : ℕ}
    (hg : 1 ≤ g) (hok : checkDown b g m = true) (hj : j ≤ m) :
    ∃ i : ℕ, Nat.testBit b i = true ∧ i ≤ j ∧ j < i + g := by
  induction m with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [checkDown] at hok
    exact ⟨0, hok, le_rfl, by omega⟩
  | succ m ih =>
    simp only [checkDown, Bool.and_eq_true] at hok
    rcases eq_or_lt_of_le hj with rfl | hlt
    · obtain ⟨off, hoff_mem, hoff_ok⟩ := List.any_eq_true.mp hok.1
      rw [List.mem_range] at hoff_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hoff_ok
      exact ⟨m + 1 - off, hoff_ok.2, by omega, by omega⟩
    · exact ih hok.2 (by omega)

private theorem checkUp_sound {b g m j : ℕ}
    (hok : checkUp b g m = true) (hj1 : 1 ≤ j) (hj : j ≤ m) :
    ∃ i : ℕ, Nat.testBit b i = true ∧ j ≤ i ∧ i < j + g := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [checkUp, Bool.and_eq_true] at hok
    rcases eq_or_lt_of_le hj with rfl | hlt
    · obtain ⟨off, hoff_mem, hoff_ok⟩ := List.any_eq_true.mp hok.1
      rw [List.mem_range] at hoff_mem
      exact ⟨m + 1 + off, hoff_ok, by omega, by omega⟩
    · exact ih hok.2 (by omega)

private theorem insert_interval_nat {S : Finset ℕ} {L : ℕ}
    (hcov : ∀ t : ℕ, L ≤ t → t ≤ (∑ d ∈ S, d) - L → ∃ s ⊆ S, ∑ x ∈ s, x = t)
    (a : ℕ) (ha : a ∉ S) (h2L : 2 * L ≤ ∑ d ∈ S, d + 1) (hle : a ≤ ∑ d ∈ S, d + 1 - 2 * L) :
    ∀ t : ℕ, L ≤ t → t ≤ (∑ d ∈ insert a S, d) - L → ∃ s ⊆ insert a S, ∑ x ∈ s, x = t := by
  intro t hLt htU
  rw [Finset.sum_insert ha] at htU
  by_cases h1 : t ≤ (∑ d ∈ S, d) - L
  · obtain ⟨s, hs, e⟩ := hcov t hLt h1
    exact ⟨s, hs.trans (Finset.subset_insert a S), e⟩
  · have hlo : L ≤ t - a := by omega
    have hhi : t - a ≤ (∑ d ∈ S, d) - L := by omega
    obtain ⟨s, hs, e⟩ := hcov (t - a) hlo hhi
    have hans : a ∉ s := fun h => ha (hs h)
    exact ⟨insert a s, Finset.insert_subset_insert a hs, by rw [Finset.sum_insert hans, e]; omega⟩

private theorem checkTail_sound {S : Finset ℕ} {L : ℕ} {B : List ℕ}
    (hnd : B.Nodup) (hdisj : ∀ d ∈ B, d ∉ S)
    (hcov : ∀ t : ℕ, L ≤ t → t ≤ (∑ d ∈ S, d) - L → ∃ s ⊆ S, ∑ x ∈ s, x = t)
    (htail : checkTail (∑ d ∈ S, d) L B = true) :
    ∀ t : ℕ, L ≤ t → t ≤ (∑ d ∈ S ∪ B.toFinset, d) - L →
      ∃ s ⊆ S ∪ B.toFinset, ∑ x ∈ s, x = t := by
  induction B generalizing S with
  | nil => simpa using hcov
  | cons d ds ih =>
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at htail
    have ⟨hd_nds, hnd'⟩ := List.nodup_cons.mp hnd
    have hd_nS : d ∉ S := hdisj d List.mem_cons_self
    have hcov' := insert_interval_nat hcov d hd_nS htail.1.1 htail.1.2
    have hsum' : ∑ x ∈ insert d S, x = (∑ x ∈ S, x) + d := by rw [Finset.sum_insert hd_nS, add_comm]
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := fun x hx hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hS
      · exact hd_nds hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hS
    have hres := ih hnd' hdisj' hcov' (hsum'.symm ▸ htail.2)
    have heq : S ∪ (d :: ds).toFinset = insert d S ∪ ds.toFinset := by
      ext x; simp
    rwa [heq]

private theorem checkSeed_sound {y s_y L g : ℕ} {A B : List ℕ}
    (hL : 1 ≤ L) (hg : 1 ≤ g)
    (hsig : ArithmeticFunction.sigma 1 y = s_y)
    (hok : checkSeed y s_y L g A B = true) :
    (∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
    (∀ j : ℤ, 0 ≤ j → j < (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - (g : ℤ) < i ∧ i ≤ j) ∧
    (∀ j : ℤ, 0 < j → j ≤ (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j ≤ i ∧ i < j + (g : ℤ)) := by
  unfold checkSeed at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hnd_all, hdvd_all⟩, hsum_all⟩, h2L⟩, ⟨⟨hrng, hdn⟩, hup⟩⟩, htail⟩ := hok
  have hnd_A : A.Nodup := (List.nodup_append.mp hnd_all).1
  have hnd_B : B.Nodup := (List.nodup_append.mp hnd_all).2.1
  have hdisj_AB : ∀ d ∈ B, d ∉ A.toFinset := fun d hd hA =>
    (List.nodup_append.mp hnd_all).2.2 d (List.mem_toFinset.mp hA) d hd rfl
  have hsumA_eq : ∑ d ∈ A.toFinset, d = A.sum := list_sum_toFinset_eq hnd_A
  have hsub_all : A.toFinset ∪ B.toFinset ⊆ y.properDivisors := by
    intro d hd
    have hmem : d ∈ A ++ B := by
      rcases Finset.mem_union.mp hd with h | h
      · exact List.mem_append_left B (List.mem_toFinset.mp h)
      · exact List.mem_append_right A (List.mem_toFinset.mp h)
    exact Nat.mem_properDivisors.mpr (hdvd_all d hmem)
  have hsub_A : A.toFinset ⊆ y.properDivisors := Finset.subset_union_left.trans hsub_all
  have hcovA : ∀ t : ℕ, L ≤ t → t ≤ (∑ d ∈ A.toFinset, d) - L → ∃ s ⊆ A.toFinset, ∑ x ∈ s, x = t := by
    intro t hLt htU
    rw [hsumA_eq] at htU
    exact reachBits_sound hnd_A (checkAllRange_sound hrng hLt (by omega))
  have hcovAB := checkTail_sound hnd_B hdisj_AB hcovA (hsumA_eq.symm ▸ htail)
  have hsumAB_eq : ∑ d ∈ A.toFinset ∪ B.toFinset, d = ∑ d ∈ y.properDivisors, d := by
    have h1 : A.toFinset ∪ B.toFinset = (A ++ B).toFinset := by ext x; simp
    rw [h1, list_sum_toFinset_eq hnd_all]
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := y)
    rw [← ArithmeticFunction.sigma_one_apply, hsig] at h2
    omega
  have hP_cast : (∑ d ∈ y.properDivisors, (d : ℤ)) = ((∑ d ∈ y.properDivisors, d : ℕ) : ℤ) := by
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro t hLt htU
    obtain ⟨s, hs, e⟩ := hcovAB t.toNat (by omega) (by rw [hsumAB_eq]; omega)
    exact ⟨s, hs.trans hsub_all, by rw [← Nat.cast_sum, e]; omega⟩
  · intro j hj0 hjL
    obtain ⟨i, hi_bit, hi_le, hi_gt⟩ := checkDown_sound hg hdn (by omega : j.toNat ≤ L - 1)
    obtain ⟨s, hs, e⟩ := reachBits_sound hnd_A hi_bit
    exact ⟨(i : ℤ), ⟨s, hs.trans hsub_A, by rw [← Nat.cast_sum, e]⟩, by omega, by omega⟩
  · intro j hj0 hjL
    obtain ⟨i, hi_bit, hi_ge, hi_lt⟩ := checkUp_sound hup (by omega : 1 ≤ j.toNat) (by omega : j.toNat ≤ L)
    obtain ⟨s, hs, e⟩ := reachBits_sound hnd_A hi_bit
    exact ⟨(i : ℤ), ⟨s, hs.trans hsub_A, by rw [← Nat.cast_sum, e]⟩, by omega, by omega⟩

private theorem checkModRes_sound {x0 p M : ℕ} {Ax : List ℕ}
    (hx0 : 0 < x0) (hok : checkModRes x0 p M Ax = true) :
    ∀ r < p, ∃ v ≤ M, v % p = r ∧ ∃ s ⊆ x0.divisors, ∑ d ∈ s, d = v := by
  unfold checkModRes at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hnd, hdvd⟩, hres⟩ := hok
  intro r hr
  have hr' := hres r (List.mem_range.mpr hr)
  obtain ⟨v, hv_mem, hv_ok⟩ := List.any_eq_true.mp hr'
  rw [List.mem_range] at hv_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_ok
  obtain ⟨s, hs, e⟩ := reachBits_sound hnd hv_ok.2
  refine ⟨v, by omega, hv_ok.1, s, fun d hd => ?_, e⟩
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hs hd)), hx0.ne'⟩

private theorem checkMod12Excl_sound {n0 L : ℕ} {excl As : List ℕ}
    (hn0 : 0 < n0) (hok : checkMod12Excl n0 L excl As = true) :
    ∀ z : ℕ, 30 ≤ z → z < L → z % 12 = 6 → z ∉ excl →
      ∃ s ⊆ n0.divisors, ∑ d ∈ s, d = z := by
  unfold checkMod12Excl at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hnd, hdvd⟩, hall⟩ := hok
  intro z hz30 hzL hz12 hnexcl
  have hz' := hall z (List.mem_range.mpr hzL)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hz'
  have hbit : Nat.testBit (reachBits As) z = true := by
    rcases hz' with (h1 | h2) | h3
    · exact absurd ⟨hz30, hz12⟩ h1
    · exact absurd (List.contains_iff_mem.mp h2) hnexcl
    · exact h3
  obtain ⟨s, hs, e⟩ := reachBits_sound hnd hbit
  refine ⟨s, fun d hd => ?_, e⟩
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hs hd)), hn0.ne'⟩

private theorem lift_prime_mod {x p k L M : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hx_nd : ¬ p ∣ x) (hx15 : 15 ∣ x) (hx0 : 0 < x)
    (hx_def : x.Deficient) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hcov : ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (x * p ^ k).properDivisors, (∑ d ∈ s, (d : ℤ)) = t)
    (hres : ∀ r < p, ∃ v ≤ M, v % p = r ∧ ∃ s ⊆ x.divisors, ∑ d ∈ s, d = v)
    (hML : (M : ℤ) + (p : ℤ) * (L : ℤ) ≤ (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) - (L : ℤ) + 1)
    (hbig : 2 * (p : ℤ) * (L : ℤ) + 2 ≤ ((p : ℤ) - 1) * (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ))) :
    ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (x * p ^ (k + 1)).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (x * p ^ (k + 1)).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
  have hp0 : 0 < p := hp.pos
  have hy0 : 0 < x * p ^ k := Nat.mul_pos hx0 (pow_pos hp0 k)
  have hz0 : 0 < x * p ^ (k + 1) := Nat.mul_pos hx0 (pow_pos hp0 (k + 1))
  have hcop : Nat.Coprime x (p ^ k) := Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hx_nd).symm
  have hcop1 : Nat.Coprime x (p ^ (k + 1)) := Nat.Coprime.pow_right (k + 1) ((Nat.Prime.coprime_iff_not_dvd hp).mpr hx_nd).symm
  have hP_step : (∑ d ∈ (x * p ^ (k + 1)).properDivisors, (d : ℤ)) =
      (ArithmeticFunction.sigma 1 x : ℤ) + (p : ℤ) * (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) := by
    rw [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.sum_prop, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.sum_prop,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
    have hgeo : ∑ i ∈ Finset.range (k + 2), p ^ i = 1 + p * ∑ i ∈ Finset.range (k + 1), p ^ i := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
    rw [hgeo]; push_cast; ring
  have hsig_lt_Py : (ArithmeticFunction.sigma 1 x : ℤ) < ∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ) := by
    have hdf : ArithmeticFunction.sigma 1 x < 2 * x := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at hx_def
      omega
    have hp35 := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.p35 (x * p ^ k) (dvd_mul_of_dvd_left hx15 _) hy0
    have hpk : 7 ≤ p ^ k := hp7.trans (Nat.le_self_pow (by omega) p)
    have h1 : (7 : ℤ) * (x : ℤ) ≤ ((x * p ^ k : ℕ) : ℤ) := by push_cast; nlinarith
    have h2 : (ArithmeticFunction.sigma 1 x : ℤ) < 2 * (x : ℤ) := by exact_mod_cast hdf
    linarith
  have cover_half : ∀ t : ℤ, (L : ℤ) ≤ t → 2 * t ≤ (∑ d ∈ (x * p ^ (k + 1)).properDivisors, (d : ℤ)) + 1 →
      ∃ s ⊆ (x * p ^ (k + 1)).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
    intro t hLt ht_half
    by_cases hlow : t ≤ (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) - (L : ℤ)
    · exact OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.mono (x * p ^ k) (x * p ^ (k + 1)) ⟨p, by ring⟩ hz0 t (hcov t hLt hlow)
    · have ht_ge : (M : ℤ) + (p : ℤ) * (L : ℤ) ≤ t := by omega
      let r := t.toNat % p
      have hr : r < p := Nat.mod_lt t.toNat hp0
      obtain ⟨v, hvM, hvr, sx, hsx, esx⟩ := hres r hr
      have hpl0 : (0 : ℤ) ≤ (p : ℤ) * (L : ℤ) := by positivity
      have hvt : v ≤ t.toNat := by omega
      have hdiv_p : p ∣ t.toNat - v := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h1 := Nat.mod_add_div t.toNat p
        have h2 := Nat.mod_add_div v p
        have h3 : t.toNat - v = p * (t.toNat / p - v / p) := by
          rw [Nat.mul_sub_left_distrib]; dsimp only [r] at hvr; omega
        rw [h3]; exact Nat.mul_mod_right _ _
      let q := (t.toNat - v) / p
      have hqv : v + q * p = t.toNat := by
        have h1 := Nat.div_mul_cancel hdiv_p
        dsimp only [q]; omega
      have hq_lo : (L : ℤ) ≤ (q : ℤ) := by
        have h1 : (p : ℤ) * (L : ℤ) ≤ (q : ℤ) * (p : ℤ) := by omega
        nlinarith
      have hq_hi : (q : ℤ) ≤ (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) - (L : ℤ) := by
        have h1 : 2 * ((q : ℤ) * (p : ℤ)) ≤ 2 * t := by omega
        have h2 : 2 * t ≤ (ArithmeticFunction.sigma 1 x : ℤ) + (p : ℤ) * (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) + 1 := by
          rw [← hP_step]; exact ht_half
        nlinarith
      obtain ⟨sy, hsy, esy⟩ := hcov (q : ℤ) hq_lo hq_hi
      have hdisj : Disjoint sx (sy.image (· * p)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd2
        exact hx_nd ((dvd_mul_left p u).trans (Nat.mem_divisors.mp (hsx hd1)).1)
      refine ⟨sx ∪ sy.image (· * p), Finset.union_subset ?_ ?_, ?_⟩
      · intro d hd
        have hd_x := (Nat.mem_divisors.mp (hsx hd)).1
        have hle_x := Nat.le_of_dvd hx0 hd_x
        have hlt_z : x < x * p ^ (k + 1) :=
          lt_mul_of_one_lt_right hx0 (lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p))
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd_x _, hle_x.trans_lt hlt_z⟩
      · intro d hd
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hu_d, hu_lt⟩ := Nat.mem_properDivisors.mp (hsy hu)
        have hmul_eq : x * p ^ (k + 1) = x * p ^ k * p := by rw [pow_succ, ← mul_assoc]
        rw [hmul_eq]
        exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hu_d p, Nat.mul_lt_mul_of_pos_right hu_lt hp0⟩
      · rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp0 e)]
        have hsum_img : (∑ a ∈ sy, ((a * p : ℕ) : ℤ)) = (∑ a ∈ sy, (a : ℤ)) * (p : ℤ) := by
          push_cast; rw [Finset.sum_mul]
        rw [hsum_img, esy, ← Nat.cast_sum, esx]
        omega
  intro t hLt htU
  by_cases hh : 2 * t ≤ (∑ d ∈ (x * p ^ (k + 1)).properDivisors, (d : ℤ)) + 1
  · exact cover_half t hLt hh
  · have ht' := cover_half ((∑ d ∈ (x * p ^ (k + 1)).properDivisors, (d : ℤ)) - t) (by omega) (by omega)
    have hsym := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.symm_sum _ _ ht'
    simpa only [sub_sub_cancel] using hsym

private theorem lift_prime_mod_pow {x p k0 e L M : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hx_nd : ¬ p ∣ x) (hx15 : 15 ∣ x) (hx0 : 0 < x)
    (hx_def : x.Deficient) (hk0 : 1 ≤ k0) (hL : 1 ≤ L)
    (hcov : ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (x * p ^ k0).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (x * p ^ k0).properDivisors, (∑ d ∈ s, (d : ℤ)) = t)
    (hres : ∀ r < p, ∃ v ≤ M, v % p = r ∧ ∃ s ⊆ x.divisors, ∑ d ∈ s, d = v)
    (hML : (M : ℤ) + (p : ℤ) * (L : ℤ) ≤ (∑ d ∈ (x * p ^ k0).properDivisors, (d : ℤ)) - (L : ℤ) + 1)
    (hbig : 2 * (p : ℤ) * (L : ℤ) + 2 ≤ ((p : ℤ) - 1) * (∑ d ∈ (x * p ^ k0).properDivisors, (d : ℤ))) :
    ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (x * p ^ (k0 + e)).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (x * p ^ (k0 + e)).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hmono : (∑ d ∈ (x * p ^ k0).properDivisors, (d : ℤ)) ≤
        ∑ d ∈ (x * p ^ (k0 + e)).properDivisors, (d : ℤ) :=
      OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.psum_mono _ _ (mul_dvd_mul_left x (pow_dvd_pow p (Nat.le_add_right k0 e)))
        (Nat.mul_pos hx0 (pow_pos hp.pos _))
    have hML' : (M : ℤ) + (p : ℤ) * (L : ℤ) ≤ (∑ d ∈ (x * p ^ (k0 + e)).properDivisors, (d : ℤ)) - (L : ℤ) + 1 := by omega
    have hbig' : 2 * (p : ℤ) * (L : ℤ) + 2 ≤ ((p : ℤ) - 1) * (∑ d ∈ (x * p ^ (k0 + e)).properDivisors, (d : ℤ)) := by
      have : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
      nlinarith
    rw [show k0 + (e + 1) = (k0 + e) + 1 by omega]
    exact lift_prime_mod hp hp7 hx_nd hx15 hx0 hx_def (by omega) hL ih hres hML' hbig'

private theorem psum_mul_pow_ge {x p k : ℕ} (hp : p.Prime) (_hx0 : 0 < x) :
    ((p : ℤ) ^ k) * (∑ d ∈ x.properDivisors, (d : ℤ)) ≤ ∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ) := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hsub : x.properDivisors.image (· * p ^ k) ⊆ (x * p ^ k).properDivisors := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hdu, hlu⟩ := Nat.mem_properDivisors.mp hu
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hdu _, Nat.mul_lt_mul_of_pos_right hlu hpk⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d : ℤ)) hsub (fun _ _ _ => by positivity)
  rw [Finset.sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hpk e)] at hle
  have hmul : (∑ a ∈ x.properDivisors, ((a * p ^ k : ℕ) : ℤ)) =
      ((p : ℤ) ^ k) * (∑ a ∈ x.properDivisors, (a : ℤ)) := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  linarith

private theorem lift_new_prime_pow {x p e L g : ℕ}
    (hp : p.Prime) (hx_nd : ¬ p ∣ x) (hx15 : 15 ∣ x) (hx0 : 0 < x)
    (hL : 1 ≤ L) (hg : 1 ≤ g)
    (hcov : ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ x.properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ x.properDivisors, (∑ d ∈ s, (d : ℤ)) = t)
    (hgap : ∀ j : ℤ, 0 ≤ j → j < (∑ d ∈ x.properDivisors, (d : ℤ)) →
      ∃ i : ℤ, (∃ s ⊆ x.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - (g : ℤ) < i ∧ i ≤ j)
    (hS0 : (p : ℤ) * (g : ℤ) + 2 * (L : ℤ) - 1 ≤ ∑ d ∈ x.properDivisors, (d : ℤ)) :
    ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (x * p ^ e).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (x * p ^ e).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    have hpk_ge1 : (1 : ℤ) ≤ (p : ℤ) ^ k := one_le_pow₀ (by exact_mod_cast hp.one_le)
    have hP_ge := psum_mul_pow_ge (k := k) hp hx0
    have hS : (p : ℤ) ^ (k + 1) * (g : ℤ) ≤ (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) - 2 * (L : ℤ) + 1 := by
      have h1 : (p : ℤ) ^ k * ((p : ℤ) * (g : ℤ) + 2 * (L : ℤ) - 1) ≤
          (p : ℤ) ^ k * (∑ d ∈ x.properDivisors, (d : ℤ)) :=
        mul_le_mul_of_nonneg_left hS0 (by positivity)
      have h2 : (p : ℤ) ^ k * (2 * (L : ℤ) - 1) ≥ 2 * (L : ℤ) - 1 := by nlinarith
      have h3 : (p : ℤ) ^ (k + 1) * (g : ℤ) = (p : ℤ) ^ k * ((p : ℤ) * (g : ℤ)) := by ring
      nlinarith
    have hM : ((x * p ^ k : ℕ) : ℤ) - (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) + 2 * (L : ℤ) - 1 ≤
        (p : ℤ) ^ (k + 1) * (∑ d ∈ x.properDivisors, (d : ℤ)) := by
      have hp35 := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.p35 x hx15 hx0
      have hPx0 : 0 ≤ ∑ d ∈ x.properDivisors, (d : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
      have hPy_ge : 2 * (L : ℤ) - 1 ≤ ∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ) := by
        have hpg0 : 0 ≤ (p : ℤ) ^ (k + 1) * (g : ℤ) := by positivity
        linarith
      have h2 : 3 * ((p : ℤ) ^ k * (x : ℤ)) ≤ 5 * ((p : ℤ) ^ k * (∑ d ∈ x.properDivisors, (d : ℤ))) := by nlinarith
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      have h3 : 2 * ((p : ℤ) ^ k * (∑ d ∈ x.properDivisors, (d : ℤ))) ≤
          (p : ℤ) * ((p : ℤ) ^ k * (∑ d ∈ x.properDivisors, (d : ℤ))) := by
        have : 0 ≤ (p : ℤ) ^ k * (∑ d ∈ x.properDivisors, (d : ℤ)) := by positivity
        nlinarith
      have e1 : (p : ℤ) ^ (k + 1) * (∑ d ∈ x.properDivisors, (d : ℤ)) =
          (p : ℤ) * ((p : ℤ) ^ k * (∑ d ∈ x.properDivisors, (d : ℤ))) := by ring
      push_cast; nlinarith
    exact OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.lift x p k (L : ℤ) (g : ℤ) hp hx_nd hx0 (by exact_mod_cast hg) ih hgap hS hM

private theorem bootLift_extend {g L capM maxL i b m s t e : ℕ}
    (ok : bootLift g L capM maxL (i + 1) b m s = true) (df : s < 2 * m) (sm : m < capM)
    (mp : 0 < m) (bt : b ≤ t) (tp : t.Prime) (ep : 0 < e) (bl : 13 ≤ b) (hcap : capM ≤ 10^21)
    (cup : t < ceiling m (s / (2 * m - s) + 2) maxL) (sm' : m * t ^ e < capM) :
    bootLift g L capM maxL i (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
  simp only [bootLift, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
  have ok2 := (ok.resolve_left (by omega)).2
  have th : t < capM / m + 1 := by
    have h1 : m * t < capM := (Nat.mul_le_mul_left m (Nat.le_self_pow ep.ne' t)).trans_lt sm'
    have h2 : t ≤ capM / m := (Nat.le_div_iff_mul_le mp).mpr (by rw [mul_comm]; exact h1.le)
    omega
  have step := range_sound ok2 (tp.odd_of_ne_two (by omega)) bt (lt_min th cup)
  simp only [Bool.or_eq_true, rough_sound tp (by omega)] at step
  exact powers_sound (by omega) ep mp hcap sm' (step.resolve_left (by decide))

private theorem bootLift_width {g L capM maxL i b m s t e : ℕ} {xs : Coordinates}
    (hg : 0 < g) (hcap_cube : g * g * 10^21 ≤ (3 * capM / 5 - 2 * L) * (3 * capM / 5 - 2 * L) * capM)
    (hcap_2L : 2 * L ≤ 3 * capM / 5)
    (ok : m < capM → bootLift g L capM maxL (i + 1) b m s = true)
    (h15 : 15 ∣ m) (mp : 0 < m) (df : s < 2 * m)
    (hsig : ArithmeticFunction.sigma 1 m = s)
    (fit : TailFits b ((t, e) :: xs)) (hne : xs ≠ []) (len : xs.length + 1 ≤ maxL)
    (nlt : m * number ((t, e) :: xs) < 10^21)
    (ab : 2 * (m * number ((t, e) :: xs)) < s * divisorSum ((t, e) :: xs)) :
    (t : ℤ) * (g : ℤ) + 2 * (L : ℤ) - 1 ≤ ∑ d ∈ m.properDivisors, (d : ℤ) := by
  have hP_eq : (∑ d ∈ m.properDivisors, (d : ℤ)) = (s : ℤ) - (m : ℤ) := by
    rw [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.sum_prop, hsig]
  rw [hP_eq]
  by_cases hsm : m < capM
  · have hok := ok hsm
    simp only [bootLift, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
    have hw := (hok.resolve_left (by omega)).1
    have hpow := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
    have hcup := ceiling_bound len fit.2.2.1.pos hpow (single_upper fit ab df rfl).1
    have htg : g * t ≤ g * ceiling m (s / (2 * m - s) + 2) maxL := Nat.mul_le_mul_left g hcup.le
    have hgt_cast : (t : ℤ) * (g : ℤ) = ((g * t : ℕ) : ℤ) := by push_cast; ring
    omega
  · have hm_ge : capM ≤ m := by omega
    have hlen2 : 2 ≤ ((t, e) :: xs).length := by cases xs with | nil => exact absurd rfl hne | cons _ _ => simp
    have ht2_le : t ^ 2 ≤ number ((t, e) :: xs) :=
      (Nat.pow_le_pow_right fit.2.2.1.pos hlen2).trans (power_min fit)
    have hmt2 : m * t ^ 2 < 10^21 := (Nat.mul_le_mul_left m ht2_le).trans_lt nlt
    have hp35 := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.p35 m h15 mp
    rw [hP_eq] at hp35
    have hP_ge : (3 * capM / 5 : ℕ) ≤ s - m := by omega
    have hmul : (g * t) * (g * t) * capM < (3 * capM / 5 - 2 * L) * (3 * capM / 5 - 2 * L) * capM := by
      have h1 : (g * t) * (g * t) * capM ≤ g * g * (m * t ^ 2) := by
        have : (g * t) * (g * t) * capM = g * g * (capM * t ^ 2) := by ring
        rw [this]
        exact Nat.mul_le_mul_left (g * g) (Nat.mul_le_mul_right (t ^ 2) hm_ge)
      have h2 : g * g * (m * t ^ 2) < g * g * 10^21 := Nat.mul_lt_mul_of_pos_left hmt2 (by positivity)
      exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) hcap_cube
    have hsq : (g * t) * (g * t) < (3 * capM / 5 - 2 * L) * (3 * capM / 5 - 2 * L) :=
      Nat.lt_of_mul_lt_mul_right hmul
    have hgt_lt : g * t < 3 * capM / 5 - 2 * L := by nlinarith
    have hgt_cast : (t : ℤ) * (g : ℤ) = ((g * t : ℕ) : ℤ) := by push_cast; ring
    omega

private theorem lift_tail_bs {g L capM maxL b m s i q : ℕ} {bs : Coordinates}
    (hL : 1 ≤ L) (hg : 1 ≤ g)
    (hcap_le : capM ≤ 10^21)
    (hcap_2L : 2 * L ≤ 3 * capM / 5)
    (hcap_cube : g * g * 10^21 ≤ (3 * capM / 5 - 2 * L) * (3 * capM / 5 - 2 * L) * capM)
    (h15 : 15 ∣ m) (mp : 0 < m) (hsig : ArithmeticFunction.sigma 1 m = s)
    (pp : Prefix b m s) (bl : 13 ≤ b)
    (hcov : ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ m.properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ m.properDivisors, (∑ d ∈ s, (d : ℤ)) = t)
    (hdown : ∀ j : ℤ, 0 ≤ j → j < (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ m.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - (g : ℤ) < i ∧ i ≤ j)
    (hup : ∀ j : ℤ, 0 < j → j ≤ (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ m.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j ≤ i ∧ i < j + (g : ℤ))
    (fit : TailFits b (bs ++ [(q, 1)])) (len : bs.length + 1 ≤ maxL)
    (fuel : capM ≤ m * 13 ^ i)
    (ok : m < capM → bootLift g L capM maxL i b m s = true)
    (nlt : m * number (bs ++ [(q, 1)]) < 10^21)
    (ab : 2 * (m * number (bs ++ [(q, 1)])) < s * divisorSum (bs ++ [(q, 1)]))
    (prim : ∀ d ∈ (m * number (bs ++ [(q, 1)])).properDivisors, d.Deficient) :
    (∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (m * number bs).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (m * number bs).properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
    (∀ j : ℤ, 0 ≤ j → j < (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ (m * number bs).properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - (g : ℤ) < i ∧ i ≤ j) ∧
    (∀ j : ℤ, 0 < j → j ≤ (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ (m * number bs).properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j ≤ i ∧ i < j + (g : ℤ)) := by
  induction bs generalizing b m s i with
  | nil => simp only [number, List.map_nil, List.prod_nil, mul_one]; exact ⟨hcov, hdown, hup⟩
  | cons x bs ih =>
    obtain ⟨t, e⟩ := x
    simp only [List.cons_append] at fit nlt ab prim
    have ⟨bt, _, tp, _odd, ep, tl⟩ := fit
    have hne : bs ++ [(q, 1)] ≠ [] := by simp
    have hlen' : (bs ++ [(q, 1)]).length + 1 ≤ maxL := by
      simp only [List.length_append, List.length_cons, List.length_nil] at len ⊢; omega
    have hpowL : 13 ≤ t ^ e := (by omega : 13 ≤ t).trans (Nat.le_self_pow ep.ne' t)
    have df : s < 2 * m := pp.small prim (dvd_mul_right ..) (lt_mul_of_one_lt_right mp
      (show 1 < number ((t, e) :: (bs ++ [(q, 1)])) from
        (show 1 < t ^ e by omega).trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))))
    have hi_pos : m < capM → 1 ≤ i := by
      intro hsm
      cases i with
      | zero => simp at fuel; omega
      | succ j => omega
    have hok_succ : m < capM → bootLift g L capM maxL ((i - 1) + 1) b m s = true := by
      intro hsm
      have h1 := hi_pos hsm
      rw [show i - 1 + 1 = i by omega]
      exact ok hsm
    have hS0 := bootLift_width (by omega) hcap_cube hcap_2L hok_succ h15 mp df hsig fit hne hlen' nlt ab
    have hgap := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.gap_of_cov m (L : ℤ) (g : ℤ) (by exact_mod_cast hg) hcov hdown hup
    have hnd : ¬ t ∣ m := fun dv => (pp.lt _ tp dv).not_ge bt
    have hcov' := lift_new_prime_pow tp hnd h15 mp hL hg hcov hgap hS0 (e := e)
    have hmt_pos : 0 < m * t ^ e := Nat.mul_pos mp (pow_pos tp.pos e)
    have hdown' : ∀ j : ℤ, 0 ≤ j → j < (L : ℤ) →
        ∃ i : ℤ, (∃ s ⊆ (m * t ^ e).properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - (g : ℤ) < i ∧ i ≤ j := by
      intro j hj0 hjL
      obtain ⟨r, hr, h1, h2⟩ := hdown j hj0 hjL
      exact ⟨r, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.mono m (m * t ^ e) (dvd_mul_right ..) hmt_pos r hr, h1, h2⟩
    have hup' : ∀ j : ℤ, 0 < j → j ≤ (L : ℤ) →
        ∃ i : ℤ, (∃ s ⊆ (m * t ^ e).properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j ≤ i ∧ i < j + (g : ℤ) := by
      intro j hj0 hjL
      obtain ⟨r, hr, h1, h2⟩ := hup j hj0 hjL
      exact ⟨r, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.mono m (m * t ^ e) (dvd_mul_right ..) hmt_pos r hr, h1, h2⟩
    have hsig' : ArithmeticFunction.sigma 1 (m * t ^ e) = s * powerSum t e := by
      have hcop : Nat.Coprime m (t ^ e) := Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd tp).mpr hnd).symm
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hsig,
        ArithmeticFunction.sigma_one_apply_prime_pow tp, powerSum_eq_sum]
    have more : capM ≤ m * t ^ e * 13 ^ (i - 1) := by
      rcases i with _ | j
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using
          fuel.trans (Nat.mul_le_mul_right (13 ^ 0) (Nat.le_mul_of_pos_right _ (pow_pos tp.pos e)))
      · have h1 := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (13 ^ j) hpowL)
        have h2 : m * (13 * 13 ^ j) = m * 13 ^ (j + 1) := by rw [pow_succ']
        have h3 : m * (t ^ e * 13 ^ j) = m * t ^ e * 13 ^ j := by ring
        simp only [Nat.add_sub_cancel]; omega
    have safe : m * t ^ e < capM → bootLift g L capM maxL (i - 1) (t + 2) (m * t ^ e) (s * powerSum t e) = true := by
      intro sm
      have h := (Nat.le_mul_of_pos_right m (pow_pos tp.pos e)).trans_lt sm
      have hpowLim := (Nat.mul_le_mul_left _ (power_min fit)).trans_lt nlt
      have hcup := ceiling_bound hlen' tp.pos hpowLim (single_upper fit ab df rfl).1
      exact bootLift_extend (hok_succ h) df h mp bt tp ep bl hcap_le hcup sm
    rw [number_cons, ← mul_assoc] at nlt prim ⊢
    exact ih (dvd_mul_of_dvd_left h15 _) hmt_pos hsig' (pp.extend bt tp) (by omega)
      hcov' hdown' hup' tl (by simp only [List.length_cons] at len; omega)
      more safe nlt (by simpa only [number, divisorSum, List.map_cons, List.prod_cons, mul_assoc] using ab) prim

private theorem ok15_sound {a : ℕ} (h : ok15 a = true) :
    ∃ T ⊆ (15 : ℕ).divisors, ∑ x ∈ T, x = a := by
  have hchk : ∀ x ≤ 24, ok15 x = true → ∃ T ⊆ (15 : ℕ).divisors, ∑ d ∈ T, d = x := by decide +kernel
  have hle : a ≤ 24 := by unfold ok15 at h; simp only [Bool.or_eq_true, beq_iff_eq] at h; omega
  exact hchk a hle h

private theorem rep15_sound {n z p : ℕ}
    (hp_pr : p.Prime) (hp17 : 17 ≤ p)
    (h15p_dvd : 15 * p ∣ n) (h15p_lt : 15 * p < n) (hrep : rep15 z p = true) :
    ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  have hp_pos : 0 < p := hp_pr.pos
  have h15_dvd : 15 ∣ n := (dvd_mul_right 15 p).trans h15p_dvd
  unfold rep15 at hrep
  obtain ⟨c, hc_mem, hc_ok⟩ := List.any_eq_true.mp hrep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
  obtain ⟨hcp, hrem⟩ := hc_ok
  have hc15 : ok15 c = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_mem
    unfold ok15; simp only [Bool.or_eq_true, beq_iff_eq]; omega
  obtain ⟨C, hC, eC⟩ := ok15_sound hc15
  obtain ⟨A, hA, eA⟩ := ok15_sound hrem
  let Cp := C.image (· * p)
  have hdisj : Disjoint A Cp := by
    rw [Finset.disjoint_left]
    intro x hxA hxCp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxCp
    have hx15 : u * p ≤ 15 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp (hA hxA)).1
    have hu_pos : 1 ≤ u := Nat.pos_of_mem_divisors (hC hu)
    nlinarith
  refine ⟨A ∪ Cp, Finset.union_subset ?_ ?_, ?_⟩
  · intro x hx
    have hx15 := (Nat.mem_divisors.mp (hA hx)).1
    have hle := Nat.le_of_dvd (by decide) hx15
    exact Nat.mem_properDivisors.mpr ⟨hx15.trans h15_dvd, lt_of_le_of_lt (by omega : x ≤ 15 * p) h15p_lt⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have hu15 := (Nat.mem_divisors.mp (hC hu)).1
    have hle := Nat.le_of_dvd (by decide) hu15
    exact Nat.mem_properDivisors.mpr ⟨(mul_dvd_mul_right hu15 p).trans h15p_dvd,
      (Nat.mul_le_mul_right p hle).trans_lt h15p_lt⟩
  · rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp_pos e),
      ← Finset.sum_mul, eA, eC]
    omega

private theorem walk15_sound {z k minRem b m s t e : ℕ} {xs : Coordinates}
    (h15m : 15 ∣ m) (h15_lt : 15 < m)
    (hnot : ¬ ∃ T ⊆ (m * number ((t, e) :: xs)).properDivisors, ∑ x ∈ T, x = z)
    (ok : walk15 z k minRem b m s = true) (hmin : minRem ≤ xs.length + 1) (lb : 17 ≤ b) (mp : 0 < m)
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
    have h15t_dvd : 15 * t ∣ m * number ((t, e) :: xs) := by
      rw [number_cons, ← mul_assoc]
      exact dvd_mul_of_dvd_left (mul_dvd_mul h15m (dvd_pow_self t (by omega))) _
    have h15t_lt : 15 * t < m * number ((t, e) :: xs) := by
      rw [number_cons, ← mul_assoc]
      have h1 : 15 * t < m * t ^ e := by
        have hte : t ≤ t ^ e := Nat.le_self_pow (by omega) t
        have h15t : 15 * t < m * t := Nat.mul_lt_mul_of_pos_right h15_lt tp
        exact h15t.trans_le (Nat.mul_le_mul_left m hte)
      exact h1.trans_le (Nat.le_mul_of_pos_right _ (tail_pos tl))
    simp only [walk15, step15, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.ble_eq, Nat.blt_eq, beq_false_iff] at ok
    cases xs with
    | nil =>
      have ep1 : e = 1 := rep
      subst e
      simp only [divisorSum, number, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, pow_one, powerSum, zero_add] at eq lt hnot h15t_dvd h15t_lt
      have df : s < 2 * m := by
        by_contra! bad
        nlinarith only [eq, sz, Nat.mul_le_mul_right t bad]
      have prod : s - z = t * (2 * m - s) := by
        have h := congrArg (fun x => t * x) (Nat.sub_add_cancel df.le)
        nlinarith only [eq, h, Nat.sub_add_cancel sz.le]
      have div : (s - z) / (2 * m - s) = t := by rw [prod, Nat.mul_div_cancel _ (by omega : 0 < 2 * m - s)]
      have rem : (s - z) % (2 * m - s) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [prod, mul_comm]⟩
      simp only [List.length_nil] at hmin
      have hok1 := (ok.resolve_left (by omega)).1
      rw [div] at hok1
      rcases hok1 with ((((h1 | h2) | h3) | h4) | h5)
      · omega
      · omega
      · omega
      · omega
      · exact hnot (rep15_sound fit.2.2.1 (by omega) h15t_dvd h15t_lt h5)
    | cons x xs =>
      obtain ⟨p, j⟩ := x
      obtain ⟨df, low⟩ : s < 2 * m ∧ s / (2 * m - s) + 1 ≤ t := by
        cases e with
        | zero => omega
        | succ e => exact first_lower fit (by simp) sz eq
      have us := single_upper fit ab df (r := ((p, j) :: xs).length + 1) rfl
      have many := (ok.resolve_left (by omega)).2
      simp only [List.length_cons] at minpow fuel us
      have ll : max b (s / (2 * m - s) + 1) ≤ t := max_le bt low
      have powlim : m * t ^ (xs.length + 1 + 1) < 10^21 := (Nat.mul_le_mul_left _ minpow).trans_lt lt
      have square : m * (max b (s / (2 * m - s) + 1) * max b (s / (2 * m - s) + 1)) < 10^21 := by
        rw [← sq]
        exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left ll 2).trans
          (Nat.pow_le_pow_right tp (by omega : 2 ≤ xs.length + 1 + 1)))).trans_lt powlim
      rcases many with (bad | inv) | hok_r
      · omega
      · obtain ⟨a, c, top, v, h, hv, he⟩ := sieve_sound inv mp (by omega) lt (dvd_of_mul_right_eq _ eq)
        simp only [noSuffix, Bool.and_eq_true] at h
        have w := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
        simp only [Bool.or_eq_true, Nat.blt_eq, he] at w
        have low2 : (max b (s / (2 * m - s) + 1)) * (max b (s / (2 * m - s) + 1)) ≤ number ((t, e) :: (p, j) :: xs) := by
          rw [← sq]
          exact (Nat.pow_le_pow_left ll 2).trans ((Nat.pow_le_pow_right tp (by omega : 2 ≤ xs.length + 1 + 1)).trans minpow)
        exact hasSmallFactor_sound (w.resolve_left low2.not_gt) (coprime_suffix (b := t) ⟨le_refl _, fit.2⟩ (by omega))
      have up := ceiling_bound fuel tp powlim us.1
      have next := range_sound hok_r fit.2.2.2.1 ll up
      simp only [Bool.or_eq_true, rough_sound fit.2.2.1 (by omega)] at next
      rcases next with (hbad_r | hrep_t) | hpow_t
      · exact absurd hbad_r (by decide)
      · exact hnot (rep15_sound fit.2.2.1 (by omega) h15t_dvd h15t_lt hrep_t)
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
        have h15_lt' : 15 < m * t ^ e := lt_of_lt_of_le h15_lt (Nat.le_mul_of_pos_right m (pow_pos tp e))
        exact ih (dvd_mul_of_dvd_left h15m _) h15_lt' (by rwa [← hne_sub]) hsub_ok
          (by simp only [List.length_cons] at hmin ⊢; omega) (by omega)
          (Nat.mul_pos mp (pow_pos tp e)) hsz_sub tl rep (by omega) (by rwa [← hne_sub]) heq_sub

private theorem number_append (xs ys : Coordinates) :
    number (xs ++ ys) = number xs * number ys := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih => simp only [List.cons_append, number_cons, ih, mul_assoc]

private theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  induction xs with
  | nil => simp [divisorSum]
  | cons x xs ih =>
    have h1 : divisorSum (x :: (xs ++ ys)) = powerSum x.1 x.2 * divisorSum (xs ++ ys) := rfl
    have h2 : divisorSum (x :: xs) = powerSum x.1 x.2 * divisorSum xs := rfl
    rw [List.cons_append, h1, h2, ih, mul_assoc]

private theorem tailFits_mono {a b : ℕ} {xs : Coordinates} (hab : a ≤ b) (h : TailFits b xs) : TailFits a xs := by
  cases xs with
  | nil => trivial
  | cons x rest => exact ⟨hab.trans h.1, h.2⟩

private theorem no_sum_of_no_filter {n : ℕ} {E : ℤ} (hE0 : 0 < E)
    (hgoal : ¬ ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E) :
    ¬ ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = E.toNat := by
  rintro ⟨T, hT, eT⟩
  apply hgoal
  refine ⟨T, fun d hd => Finset.mem_filter.mpr ⟨hT hd, ?_⟩, ?_⟩
  · have hle : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
    omega
  · rw [← Nat.cast_sum, eT]; omega

private theorem split_last_q {xs : Coordinates} {q : ℕ}
    (hsorted : xs.Pairwise (fun x y => x.1 < y.1))
    (hqmem : (q, 1) ∈ xs) (hxmax : ∀ x ∈ xs, x.1 ≤ q) :
    ∃ bs : Coordinates, xs = bs ++ [(q, 1)] := by
  induction xs with
  | nil => simp at hqmem
  | cons x rest ih =>
    rcases rest with _ | ⟨y, rest'⟩
    · simp only [List.mem_singleton] at hqmem
      exact ⟨[], by rw [hqmem]; rfl⟩
    · have hlt : x.1 < y.1 := (List.pairwise_cons.mp hsorted).1 y List.mem_cons_self
      have hyle : y.1 ≤ q := hxmax y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hqrest : (q, 1) ∈ y :: rest' := by
        rcases List.mem_cons.mp hqmem with h | h
        · have := congrArg Prod.fst h; dsimp only at this; omega
        · exact h
      obtain ⟨bs, hbs⟩ := ih (List.pairwise_cons.mp hsorted).2 hqrest (fun a ha => hxmax a (List.mem_cons_of_mem _ ha))
      exact ⟨x :: bs, by rw [hbs]; rfl⟩

private theorem cofactor_facts_15 {b q : ℕ} {xs : Coordinates}
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (largest : ∀ p ∈ b.primeFactors, p < q)
    (h5b : 5 ∣ b) (coords : primeCoordinates (b * q) = (3, 1) :: (5, 1) :: xs) :
    b * q = 15 * number xs ∧
    (∑ d ∈ (b * q).divisors, d) = 24 * divisorSum xs ∧
    ∃ bs : Coordinates, xs = bs ++ [(q, 1)] ∧ b = 15 * number bs ∧
      ArithmeticFunction.sigma 1 b = 24 * divisorSum bs := by
  have bp : b ≠ 0 := by omega
  have np : 0 < b * q := Nat.mul_pos (by omega) hq.pos
  have h15_num : b * q = 15 * number xs := by
    have h := primeCoordinates_prod (n := b * q) np.ne'
    change number (primeCoordinates (b * q)) = b * q at h
    rw [coords, number_cons, number_cons] at h
    dsimp only at h; linarith
  have h24_sig : ∑ d ∈ (b * q).divisors, d = 24 * divisorSum xs := by
    have hvalid : PrimeCoordinates (primeCoordinates (b * q)) :=
      ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise (b * q)⟩
    have h := divisorSum_eq hvalid
    have hprod : number (primeCoordinates (b * q)) = b * q := primeCoordinates_prod np.ne'
    rw [hprod, coords] at h
    have hds : divisorSum ((3, 1) :: (5, 1) :: xs) = powerSum 3 1 * (powerSum 5 1 * divisorSum xs) := rfl
    rw [hds, show powerSum 3 1 = 4 by decide, show powerSum 5 1 = 6 by decide] at h
    linarith
  have hq5 : 5 < q := largest 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5b, bp⟩)
  have hfq : (b * q).factorization q = 1 := by
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have hbq : b.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h => by
      have := largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩); omega)
    simp [hbq]
  have hqmem_all : (q, 1) ∈ primeCoordinates (b * q) := by
    rw [← hfq]
    exact mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q b, np.ne'⟩, rfl⟩
  rw [coords] at hqmem_all
  have hqmem : (q, 1) ∈ xs := by
    rcases List.mem_cons.mp hqmem_all with h | h
    · have := congrArg Prod.fst h; dsimp only at this; omega
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · exact h
  have hsorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise (b * q)
    rw [coords] at h
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2
  have hxmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have hmem : x ∈ primeCoordinates (b * q) := by rw [coords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    have hp := (primeCoordinates_prime_pos hmem).1
    have hdv := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hmem).1
    rcases hp.dvd_mul.mp hdv with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨hp, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).le
  obtain ⟨bs, hbs⟩ := split_last_q hsorted hqmem hxmax
  have hb_eq : b = 15 * number bs := by
    have h1 := h15_num
    rw [hbs, number_append] at h1
    have hq1 : number [(q, 1)] = q := by simp [number]
    rw [hq1] at h1
    have h2 : b * q = (15 * number bs) * q := by linarith
    exact Nat.eq_of_mul_eq_mul_right hq.pos h2
  have hsig_b : ArithmeticFunction.sigma 1 b = 24 * divisorSum bs := by
    have h1 : ArithmeticFunction.sigma 1 (b * q) = 24 * divisorSum xs := by
      rw [ArithmeticFunction.sigma_one_apply]; exact h24_sig
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime hq, hbs, divisorSum_append] at h1
    have hqds : divisorSum [(q, 1)] = q + 1 := by simp [divisorSum, powerSum]; omega
    rw [hqds] at h1
    have h2 : ArithmeticFunction.sigma 1 b * (q + 1) = (24 * divisorSum bs) * (q + 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q + 1) h2
  exact ⟨h15_num, h24_sig, bs, hbs, hb_eq, hsig_b⟩

private theorem extract_15_coords {b q : ℕ}
    (hv3 : b.factorization 3 ≤ 1) (h5b : 5 ∣ b) (hv5 : b.factorization 5 ≤ 1)
    (hb : 1 < b) (hq : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q)
    (hodd : Odd (b * q)) (h3n : 3 ∣ b * q) :
    ∃ xs : Coordinates,
      primeCoordinates (b * q) = (3, 1) :: (5, 1) :: xs ∧
      TailFits 7 xs ∧
      LastSingle xs ∧
      15 ∣ b := by
  have bp : b ≠ 0 := by omega
  have np : 0 < b * q := Nat.mul_pos (by omega) hq.pos
  have hq5 : 5 < q := largest 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5b, bp⟩)
  have h3b : 3 ∣ b := by
    rcases Nat.prime_three.dvd_mul.mp h3n with h | h
    · exact h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have h15b : 15 ∣ b := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3b h5b
  have hv3_eq : (b * q).factorization 3 = 1 := by
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have hb3 : 1 ≤ b.factorization 3 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three bp).mp h3b
    have hq3 : q ≠ 3 := by omega
    simp [hq3]; omega
  have hv5_eq : (b * q).factorization 5 = 1 := by
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have hb5 : 1 ≤ b.factorization 5 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_five bp).mp h5b
    have hq5' : q ≠ 5 := by omega
    simp [hq5']; omega
  obtain ⟨xs0, hcoords0, hfive⟩ := primeCoordinates_three hodd h3n
  rw [hv3_eq] at hcoords0
  have hsorted0 : xs0.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise (b * q)
    rw [hcoords0] at h
    exact (List.pairwise_cons.mp h).2
  have h5mem : (5, 1) ∈ xs0 := by
    have h : (5, (b * q).factorization 5) ∈ primeCoordinates (b * q) :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_five, dvd_mul_of_dvd_left h5b _, np.ne'⟩, rfl⟩
    rw [hv5_eq, hcoords0] at h
    rcases List.mem_cons.mp h with h | h
    · exact absurd (congrArg Prod.fst h) (by simp)
    · exact h
  obtain _ | ⟨⟨p5, v5⟩, xs⟩ := xs0
  · simp at h5mem
  have hp5_eq : p5 = 5 ∧ v5 = 1 := by
    rcases List.mem_cons.mp h5mem with h | h
    · exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    · have hlt : p5 < 5 := (List.pairwise_cons.mp hsorted0).1 _ h
      have hge := hfive (p5, v5) List.mem_cons_self
      dsimp only at hge; omega
  rcases hp5_eq with ⟨rfl, rfl⟩
  have hsorted : xs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp hsorted0).2
  have htail : TailFits 7 xs := tailFits_of_sorted (by decide) (fun x hx => by
    have hlt : 5 < x.1 := (List.pairwise_cons.mp hsorted0).1 x hx
    have hmem : x ∈ primeCoordinates (b * q) := by rw [hcoords0]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    obtain ⟨k, hk⟩ := primeCoordinates_odd hodd hmem
    omega) (fun x hx => by
    have hmem : x ∈ primeCoordinates (b * q) := by rw [hcoords0]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    exact ⟨(primeCoordinates_prime_pos hmem).1, primeCoordinates_odd hodd hmem, (primeCoordinates_prime_pos hmem).2⟩) hsorted
  have hxmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have hmem : x ∈ primeCoordinates (b * q) := by rw [hcoords0]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    have hp := (primeCoordinates_prime_pos hmem).1
    have hdv := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hmem).1
    rcases hp.dvd_mul.mp hdv with h | h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨hp, h, bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).le
  have hfq : (b * q).factorization q = 1 := by
    rw [Nat.factorization_mul bp hq.ne_zero, hq.factorization]
    have hbq : b.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h => by
      have := largest q (Nat.mem_primeFactors.mpr ⟨hq, h, bp⟩); omega)
    simp [hbq]
  have hqmem : (q, 1) ∈ xs := by
    have h : (q, (b * q).factorization q) ∈ primeCoordinates (b * q) :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q b, np.ne'⟩, rfl⟩
    rw [hfq, hcoords0] at h
    rcases List.mem_cons.mp h with h | h
    · have := congrArg Prod.fst h; dsimp only at this; omega
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · exact h
  exact ⟨xs, hcoords0, htail, lastSingle_of_max hsorted hqmem hxmax rfl, h15b⟩

private theorem window1 {A B cap rmax p i a c : ℕ} {xs : Coordinates}
    (hB : 0 < B) (pp : p.Prime) (ip : 0 < i) (len : 1 ≤ xs.length) (lu : xs.length < rmax)
    (pos : 0 < number ((p, i) :: xs)) (capH : number ((p, i) :: xs) ≤ cap)
    (hi : A * number ((p, i) :: xs) < B * divisorSum ((p, i) :: xs))
    (ap : 1 < a) (ac : 1 < c) (pl : a ≤ p) (fit : TailFits c xs) :
    possible1 A B cap rmax a c = true := by
  unfold possible1
  rw [List.any_eq_true]
  refine ⟨xs.length, List.mem_range.mpr lu, decide_eq_true ⟨len, ?_, ?_⟩⟩
  · change p ^ i * number xs ≤ cap at capH
    exact le_trans (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p)) (pMin_le fit)) capH
  · let ys := (p, i) :: xs
    have low : (A : ℚ) / B < (divisorSum ys : ℚ) / number ys := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hB) (by exact_mod_cast pos)]
      exact_mod_cast (by rw [mul_comm _ B]; exact hi : A * number ys < divisorSum ys * B)
    rw [← coordinate_index_eq] at low
    have lim := mul_le_mul ((index_le_limitingIndex (e := i) pp.one_lt).trans (limitingIndex_antitone ap pl))
      (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg ap)
    have bound := lt_of_lt_of_le low lim
    rw [pCeil_eq ac] at bound
    have hp : 0 < (↑(a - 1) : ℚ) * ↑(pDen c xs.length) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < a - 1) (pDen_pos ac xs.length)
    have ub : (A : ℚ) / B < (↑a * ↑(pNum c xs.length)) / (↑(a - 1) * ↑(pDen c xs.length)) := by
      simpa only [limitingIndex, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one, div_mul_div_comm] using bound
    rw [div_lt_div_iff₀ (by exact_mod_cast hB) hp, mul_comm _ (B : ℚ)] at ub
    exact_mod_cast ub

private theorem window2 {A B cap rmax p q i j a b c : ℕ} {xs : Coordinates}
    (hB : 0 < B) (pp : p.Prime) (qp : q.Prime) (ip : 0 < i) (jp : 0 < j)
    (len : 1 ≤ xs.length) (lu : xs.length < rmax)
    (pos : 0 < number ((p, i) :: (q, j) :: xs)) (capH : number ((p, i) :: (q, j) :: xs) ≤ cap)
    (hi : A * number ((p, i) :: (q, j) :: xs) < B * divisorSum ((p, i) :: (q, j) :: xs))
    (ap : 1 < a) (aq : 1 < b) (ac : 1 < c) (pl : a ≤ p) (ql : b ≤ q) (fit : TailFits c xs) :
    possible2 A B cap rmax a b c = true := by
  unfold possible2
  rw [List.any_eq_true]
  refine ⟨xs.length, List.mem_range.mpr lu, decide_eq_true ⟨len, ?_, ?_⟩⟩
  · change p ^ i * (q ^ j * number xs) ≤ cap at capH
    rw [← mul_assoc] at capH
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
      (ql.trans (Nat.le_self_pow jp.ne' q))) (pMin_le fit)) capH
  · let ys := (p, i) :: (q, j) :: xs
    have low : (A : ℚ) / B < (divisorSum ys : ℚ) / number ys := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hB) (by exact_mod_cast pos)]
      exact_mod_cast (by rw [mul_comm _ B]; exact hi : A * number ys < divisorSum ys * B)
    rw [← coordinate_index_eq] at low
    have lim := mul_le_mul ((index_le_limitingIndex (e := i) pp.one_lt).trans (limitingIndex_antitone ap pl))
      (mul_le_mul ((index_le_limitingIndex (e := j) qp.one_lt).trans (limitingIndex_antitone aq ql))
        (prod_le_pCeil ac fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg aq))
      (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg ap)
    have bound := lt_of_lt_of_le low lim
    rw [← mul_assoc, pCeil_eq ac] at bound
    have hp : 0 < (↑(a - 1) : ℚ) * ↑(b - 1) * ↑(pDen c xs.length) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < a - 1) (by omega : 0 < b - 1)) (pDen_pos ac xs.length)
    have ub : (A : ℚ) / B < (↑a * ↑b * ↑(pNum c xs.length)) / (↑(a - 1) * ↑(b - 1) * ↑(pDen c xs.length)) := by
      simpa only [limitingIndex, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b),
        Nat.cast_one, div_mul_div_comm] using bound
    rw [div_lt_div_iff₀ (by exact_mod_cast hB) hp, mul_comm _ (B : ℚ)] at ub
    exact_mod_cast ub

private theorem window3 {A B cap rmax p q r i j k a b c d : ℕ} {xs : Coordinates}
    (hB : 0 < B) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (len : 1 ≤ xs.length) (lu : xs.length < rmax)
    (pos : 0 < number ((p, i) :: (q, j) :: (r, k) :: xs)) (capH : number ((p, i) :: (q, j) :: (r, k) :: xs) ≤ cap)
    (hi : A * number ((p, i) :: (q, j) :: (r, k) :: xs) < B * divisorSum ((p, i) :: (q, j) :: (r, k) :: xs))
    (ap : 1 < a) (aq : 1 < b) (ar : 1 < c) (ad : 1 < d)
    (pl : a ≤ p) (ql : b ≤ q) (rl : c ≤ r) (fit : TailFits d xs) :
    possible3 A B cap rmax a b c d = true := by
  unfold possible3
  rw [List.any_eq_true]
  refine ⟨xs.length, List.mem_range.mpr lu, decide_eq_true ⟨len, ?_, ?_⟩⟩
  · change p ^ i * (q ^ j * (r ^ k * number xs)) ≤ cap at capH
    have hmul : a * b * c * pMin d xs.length ≤ p ^ i * (q ^ j * (r ^ k * number xs)) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ip.ne' p))
        (ql.trans (Nat.le_self_pow jp.ne' q))) (rl.trans (Nat.le_self_pow kp.ne' r))
      have h2 := Nat.mul_le_mul h1 (pMin_le fit)
      linarith [show p ^ i * q ^ j * r ^ k * number xs = p ^ i * (q ^ j * (r ^ k * number xs)) by ring]
    exact hmul.trans capH
  · let ys := (p, i) :: (q, j) :: (r, k) :: xs
    have low : (A : ℚ) / B < (divisorSum ys : ℚ) / number ys := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hB) (by exact_mod_cast pos)]
      exact_mod_cast (by rw [mul_comm _ B]; exact hi : A * number ys < divisorSum ys * B)
    rw [← coordinate_index_eq] at low
    have lim3 := mul_le_mul ((index_le_limitingIndex (e := k) rp.one_lt).trans (limitingIndex_antitone ar rl))
      (prod_le_pCeil ad fit) (coordinate_prod_nonneg xs) (limitingIndex_nonneg ar)
    have lim2 := mul_le_mul ((index_le_limitingIndex (e := j) qp.one_lt).trans (limitingIndex_antitone aq ql))
      lim3 (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs)) (limitingIndex_nonneg aq)
    have lim1 := mul_le_mul ((index_le_limitingIndex (e := i) pp.one_lt).trans (limitingIndex_antitone ap pl))
      lim2 (mul_nonneg (index_nonneg _ _) (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg xs))) (limitingIndex_nonneg ap)
    have bound := lt_of_lt_of_le low lim1
    rw [pCeil_eq ad] at bound
    have hp : 0 < (↑(a - 1) : ℚ) * ↑(b - 1) * ↑(c - 1) * ↑(pDen d xs.length) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega : 0 < a - 1) (by omega : 0 < b - 1)) (by omega : 0 < c - 1)) (pDen_pos ad xs.length)
    have ub : (A : ℚ) / B < (↑a * ↑b * ↑c * ↑(pNum d xs.length)) / (↑(a - 1) * ↑(b - 1) * ↑(c - 1) * ↑(pDen d xs.length)) := by
      simpa only [limitingIndex, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b),
        Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one, div_mul_div_comm, mul_assoc] using bound
    rw [div_lt_div_iff₀ (by exact_mod_cast hB) hp, mul_comm _ (B : ℚ)] at ub
    exact_mod_cast ub

private theorem solve_base2 {b q p3 p4 k3 e3 e4 L g capM maxL M3 M4 : ℕ}
    {bs : Coordinates} {A B A3 A4 : List ℕ}
    (hL : 1 ≤ L) (hg : 1 ≤ g) (hcap_le : capM ≤ 10^21) (hcap_2L : 2 * L ≤ 3 * capM / 5)
    (hcap_cube : g * g * 10^21 ≤ (3 * capM / 5 - 2 * L) * (3 * capM / 5 - 2 * L) * capM)
    (hp3 : p3.Prime) (hp3_7 : 7 ≤ p3) (hp4 : p4.Prime) (h34 : p3 + 2 ≤ p4) (hp4_11 : 11 ≤ p4)
    (hk3 : 1 ≤ k3) (he3 : k3 ≤ e3) (he4 : 1 ≤ e4)
    (hb_pos : 0 < b) (hq : q.Prime) (hcop_q : b.Coprime q)
    (hb_eq : b = 15 * p3 ^ e3 * p4 ^ e4 * number bs)
    (hsig_b : ArithmeticFunction.sigma 1 b = 24 * powerSum p3 e3 * powerSum p4 e4 * divisorSum bs)
    (hfit : TailFits (p4 + 2) (bs ++ [(q, 1)]))
    (hlen : bs.length + 1 ≤ maxL)
    (hfuel : capM ≤ 15 * p3 ^ k3 * p4 * 13 ^ 6)
    (hcert_P : (2 * (g : ℤ) + 1) * (2 * (L : ℤ) + 8 * (g : ℤ) + 8) ≤ (24 * powerSum p3 k3 * (p4 + 1) : ℤ) - (15 * p3 ^ k3 * p4 : ℤ))
    (hML3 : (M3 : ℤ) + (p3 : ℤ) * (L : ℤ) ≤ ((24 * powerSum p3 k3 * (p4 + 1) : ℤ) - (15 * p3 ^ k3 * p4 : ℤ)) - (L : ℤ) + 1)
    (hbig3 : 2 * (p3 : ℤ) * (L : ℤ) + 2 ≤ ((p3 : ℤ) - 1) * ((24 * powerSum p3 k3 * (p4 + 1) : ℤ) - (15 * p3 ^ k3 * p4 : ℤ)))
    (hML4 : (M4 : ℤ) + (p4 : ℤ) * (L : ℤ) ≤ ((24 * powerSum p3 k3 * (p4 + 1) : ℤ) - (15 * p3 ^ k3 * p4 : ℤ)) - (L : ℤ) + 1)
    (hbig4 : 2 * (p4 : ℤ) * (L : ℤ) + 2 ≤ ((p4 : ℤ) - 1) * ((24 * powerSum p3 k3 * (p4 + 1) : ℤ) - (15 * p3 ^ k3 * p4 : ℤ)))
    (hseed : checkSeed (15 * p3 ^ k3 * p4) (24 * powerSum p3 k3 * (p4 + 1)) L g A B = true)
    (hmod3 : checkModRes (15 * p4) p3 M3 A3 = true)
    (hmod4 : checkModRes (15 * p3 ^ k3) p4 M4 A4 = true)
    (hboot : powLoop p3 capM (fun m s => powers p4 capM m s (bootLift g L capM maxL 6 (p4 + 2)))
      30 (15 * p3 ^ (k3 - 1)) (24 * powerSum p3 (k3 - 1)) 24 = true)
    (hnlt : b * q < 10^21) (hab : (b * q).Abundant) (prim : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (h2bP : 2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (hcert : ∀ L' g' : ℤ, 1 ≤ L' → 1 ≤ g' → (2 * g' + 1) * (2 * L' + 8 * g' + 8) ≤ ∑ d ∈ b.properDivisors, (d : ℤ) →
      2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ) →
      (∀ y : ℤ, L' ≤ y → y ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - L' → ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ b.properDivisors, (d : ℤ) →
        ∃ i : ℤ, (∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ k - g' < i ∧ i ≤ k) →
      ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) < L' ∧
      (Nat.gcd (ArithmeticFunction.sigma 1 b) (2 * b) : ℤ) < L') :
    ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) < (L : ℤ) := by
  have hp3_pos := hp3.pos
  have hp4_pos := hp4.pos
  have hp3_nd15 : ¬ p3 ∣ 15 := prime_ge7_not_dvd_15 hp3 hp3_7
  have hp4_nd15 : ¬ p4 ∣ 15 := prime_ge7_not_dvd_15 hp4 (by omega)
  have hp3_nd4 : ¬ p3 ∣ p4 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hp4).mp h; omega
  have hp4_nd3 : ¬ p4 ∣ p3 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp4 hp3).mp h; omega
  have hsig_ps : ∀ (p : ℕ) (hp : p.Prime) (k : ℕ), ArithmeticFunction.sigma 1 (p ^ k) = powerSum p k := by
    intro p hp k
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, powerSum_eq_sum]
  have hsig_y0 : ArithmeticFunction.sigma 1 (15 * p3 ^ k3 * p4) = 24 * powerSum p3 k3 * (p4 + 1) := by
    have hc1 : Nat.Coprime 15 (p3 ^ k3) := Nat.Coprime.pow_right k3 ((Nat.Prime.coprime_iff_not_dvd hp3).mpr hp3_nd15).symm
    have hc2 : Nat.Coprime (15 * p3 ^ k3) p4 := Nat.Coprime.mul_left
      ((Nat.Prime.coprime_iff_not_dvd hp4).mpr hp4_nd15).symm
      (Nat.Coprime.pow_left k3 ((Nat.Prime.coprime_iff_not_dvd hp4).mpr hp4_nd3).symm)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1,
      show ArithmeticFunction.sigma 1 15 = 24 by decide,
      hsig_ps p3 hp3 k3, sigma_one_prime hp4]
  obtain ⟨hcov0, hdn0, hup0⟩ := checkSeed_sound hL hg hsig_y0 hseed
  have hy0_eq : 15 * p3 ^ k3 * p4 = (15 * p4) * p3 ^ k3 := by ring
  have hdvd_b : ∀ d : ℕ, d ∣ b → d.Deficient := fun d hd =>
    prim d (Nat.mem_properDivisors.mpr ⟨hd.trans (dvd_mul_right b q),
      (Nat.le_of_dvd hb_pos hd).trans_lt (lt_mul_of_one_lt_right hb_pos hq.one_lt)⟩)
  have hcov_e3 : ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (15 * p3 ^ e3 * p4).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (15 * p3 ^ e3 * p4).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
    have hnd3 : ¬ p3 ∣ 15 * p4 := fun h => by rcases hp3.dvd_mul.mp h with h | h; exact hp3_nd15 h; exact hp3_nd4 h
    have hx_def : (15 * p4).Deficient := hdvd_b (15 * p4) (by
      rw [hb_eq]
      have h1 : 15 * p4 ∣ 15 * p3 ^ e3 * p4 ^ e4 :=
        mul_dvd_mul (dvd_mul_right 15 _) (dvd_pow_self p4 (by omega))
      exact dvd_mul_of_dvd_left h1 _)
    have hres3 := checkModRes_sound (by positivity) hmod3
    have hP0_eq : (∑ d ∈ ((15 * p4) * p3 ^ k3).properDivisors, (d : ℤ)) =
        (24 * powerSum p3 k3 * (p4 + 1) : ℤ) - (15 * p3 ^ k3 * p4 : ℤ) := by
      rw [← hy0_eq, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.sum_prop, hsig_y0]; push_cast; ring
    have hres := lift_prime_mod_pow (x := 15 * p4) (p := p3) (k0 := k3) (e := e3 - k3)
      hp3 hp3_7 hnd3 (dvd_mul_right 15 p4) (by positivity) hx_def hk3 hL
      (by rwa [← hy0_eq]) hres3 (by rwa [hP0_eq]) (by rwa [hP0_eq])
    have heq : (15 * p4) * p3 ^ (k3 + (e3 - k3)) = 15 * p3 ^ e3 * p4 := by
      rw [Nat.add_sub_of_le he3]; ring
    rwa [heq] at hres
  have hcov_e4 : ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (15 * p3 ^ e3 * p4 ^ e4).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (15 * p3 ^ e3 * p4 ^ e4).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
    have hnd4 : ¬ p4 ∣ 15 * p3 ^ e3 := fun h => by
      rcases hp4.dvd_mul.mp h with h | h; exact hp4_nd15 h; exact hp4_nd3 (hp4.dvd_of_dvd_pow h)
    have hx_def : (15 * p3 ^ e3).Deficient := hdvd_b (15 * p3 ^ e3) (by
      rw [hb_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hres4 : ∀ r < p4, ∃ v ≤ M4, v % p4 = r ∧ ∃ s ⊆ (15 * p3 ^ e3).divisors, ∑ d ∈ s, d = v := by
      intro r hr
      obtain ⟨v, hvM, hvr, s, hs, es⟩ := checkModRes_sound (by positivity) hmod4 r hr
      refine ⟨v, hvM, hvr, s, fun d hd => ?_, es⟩
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans (mul_dvd_mul_left 15 (pow_dvd_pow p3 he3)), by positivity⟩
    have hmono_P : (24 * powerSum p3 k3 * (p4 + 1) : ℤ) - (15 * p3 ^ k3 * p4 : ℤ) ≤
        ∑ d ∈ Nat.properDivisors ((15 * p3 ^ e3) * p4 ^ 1), (d : ℤ) := by
      have h1 : (24 * powerSum p3 k3 * (p4 + 1) : ℤ) - (15 * p3 ^ k3 * p4 : ℤ) =
          ∑ d ∈ (15 * p3 ^ k3 * p4).properDivisors, (d : ℤ) := by
        rw [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.sum_prop, hsig_y0]; push_cast; ring
      rw [h1, pow_one]
      exact OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.psum_mono _ _ (mul_dvd_mul_right (mul_dvd_mul_left 15 (pow_dvd_pow p3 he3)) p4) (by positivity)
    have hbig4' : 2 * (p4 : ℤ) * (L : ℤ) + 2 ≤
        ((p4 : ℤ) - 1) * (∑ d ∈ Nat.properDivisors ((15 * p3 ^ e3) * p4 ^ 1), (d : ℤ)) :=
      hbig4.trans (mul_le_mul_of_nonneg_left hmono_P (by omega))
    have hres := lift_prime_mod_pow (x := 15 * p3 ^ e3) (p := p4) (k0 := 1) (e := e4 - 1)
      hp4 (by omega) hnd4 (dvd_mul_right 15 _) (by positivity) hx_def le_rfl hL
      (by simpa [pow_one] using hcov_e3) hres4 (by omega) hbig4'
    rwa [Nat.add_sub_of_le he4] at hres
  have hdvd_y0_m0 : 15 * p3 ^ k3 * p4 ∣ 15 * p3 ^ e3 * p4 ^ e4 :=
    mul_dvd_mul (mul_dvd_mul_left 15 (pow_dvd_pow p3 he3)) (dvd_pow_self p4 (by omega))
  have hm0_pos : 0 < 15 * p3 ^ e3 * p4 ^ e4 := by positivity
  have hdn_m0 : ∀ j : ℤ, 0 ≤ j → j < (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ (15 * p3 ^ e3 * p4 ^ e4).properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - (g : ℤ) < i ∧ i ≤ j :=
    fun j hj0 hjL => let ⟨i, hi, h1, h2⟩ := hdn0 j hj0 hjL; ⟨i, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.mono _ _ hdvd_y0_m0 hm0_pos i hi, h1, h2⟩
  have hup_m0 : ∀ j : ℤ, 0 < j → j ≤ (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ (15 * p3 ^ e3 * p4 ^ e4).properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j ≤ i ∧ i < j + (g : ℤ) :=
    fun j hj0 hjL => let ⟨i, hi, h1, h2⟩ := hup0 j hj0 hjL; ⟨i, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.mono _ _ hdvd_y0_m0 hm0_pos i hi, h1, h2⟩
  have hpref : Prefix (p4 + 2) (15 * p3 ^ e3 * p4 ^ e4) (24 * powerSum p3 e3 * powerSum p4 e4) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun u _ ud => by have := Nat.eq_one_of_dvd_one ud; omega⟩
    have h3 := h0.extend (j := 1) le_rfl Nat.prime_three
    have h5 := h3.extend (j := 1) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have h3' := h5.extend (j := e3) (by omega : 5 + 2 ≤ p3) hp3
    have h4' := h3'.extend (j := e4) h34 hp4
    simpa only [one_mul, show (3 ^ 1 * 5 ^ 1 : ℕ) = 15 by decide,
      show powerSum 3 1 * powerSum 5 1 = 24 by decide] using h4'
  have hsig_m0 : ArithmeticFunction.sigma 1 (15 * p3 ^ e3 * p4 ^ e4) = 24 * powerSum p3 e3 * powerSum p4 e4 := by
    have hc1 : Nat.Coprime 15 (p3 ^ e3) := Nat.Coprime.pow_right e3 ((Nat.Prime.coprime_iff_not_dvd hp3).mpr hp3_nd15).symm
    have hc2 : Nat.Coprime (15 * p3 ^ e3) (p4 ^ e4) := Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left
      ((Nat.Prime.coprime_iff_not_dvd hp4).mpr hp4_nd15).symm
      (Nat.Coprime.pow_left e3 ((Nat.Prime.coprime_iff_not_dvd hp4).mpr hp4_nd3).symm))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1,
      show ArithmeticFunction.sigma 1 15 = 24 by decide,
      hsig_ps p3 hp3 e3, hsig_ps p4 hp4 e4]
  have hok_m0 : 15 * p3 ^ e3 * p4 ^ e4 < capM →
      bootLift g L capM maxL 6 (p4 + 2) (15 * p3 ^ e3 * p4 ^ e4) (24 * powerSum p3 e3 * powerSum p4 e4) = true := by
    intro hlt
    have hlt3 : 15 * p3 ^ e3 < capM := (Nat.le_mul_of_pos_right _ (pow_pos hp4_pos e4)).trans_lt hlt
    have hstep3 := powLoop_ge_sound (a := k3 - 1) (j := e3) (by omega) (by omega) (by decide) hcap_le hlt3 hboot
    exact powers_sound (by omega) he4 (by positivity) hcap_le hlt hstep3
  have hbq_eq : b * q = (15 * p3 ^ e3 * p4 ^ e4) * number (bs ++ [(q, 1)]) := by
    rw [hb_eq, number_append]
    have hq1 : number [(q, 1)] = q := by simp [number]
    rw [hq1]; ring
  have hsig_bq : ArithmeticFunction.sigma 1 (b * q) = (24 * powerSum p3 e3 * powerSum p4 e4) * divisorSum (bs ++ [(q, 1)]) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_q, hsig_b,
      sigma_one_prime hq, divisorSum_append]
    have hqds : divisorSum [(q, 1)] = q + 1 := by simp [divisorSum, powerSum]; omega
    rw [hqds]; ring
  have hab' : 2 * ((15 * p3 ^ e3 * p4 ^ e4) * number (bs ++ [(q, 1)])) <
      (24 * powerSum p3 e3 * powerSum p4 e4) * divisorSum (bs ++ [(q, 1)]) := by
    rw [← hbq_eq, ← hsig_bq, ArithmeticFunction.sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  have hfuel_m0 : capM ≤ 15 * p3 ^ e3 * p4 ^ e4 * 13 ^ 6 := by
    have h1 := Nat.le_of_dvd hm0_pos hdvd_y0_m0
    exact hfuel.trans (Nat.mul_le_mul_right (13 ^ 6) h1)
  have h15_m0 : 15 ∣ 15 * p3 ^ e3 * p4 ^ e4 := dvd_mul_of_dvd_left (dvd_mul_right 15 _) _
  obtain ⟨hcov_b, hdn_b, hup_b⟩ := lift_tail_bs hL hg hcap_le hcap_2L hcap_cube h15_m0 hm0_pos hsig_m0
    hpref (by omega) hcov_e4 hdn_m0 hup_m0 hfit hlen hfuel_m0 hok_m0
    (by rwa [← hbq_eq]) hab' (by rwa [← hbq_eq])
  rw [← hb_eq] at hcov_b hdn_b hup_b
  have hgap_b := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.gap_of_cov b (L : ℤ) (g : ℤ) (by exact_mod_cast hg) hcov_b hdn_b hup_b
  have hP_ge : (2 * (g : ℤ) + 1) * (2 * (L : ℤ) + 8 * (g : ℤ) + 8) ≤ ∑ d ∈ b.properDivisors, (d : ℤ) := by
    have hmono := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.psum_mono (15 * p3 ^ k3 * p4) b (hdvd_y0_m0.trans (by rw [hb_eq]; exact dvd_mul_right _ _)) hb_pos
    have hPy0 : (∑ d ∈ (15 * p3 ^ k3 * p4).properDivisors, (d : ℤ)) =
        (24 * powerSum p3 k3 * (p4 + 1) : ℤ) - (15 * p3 ^ k3 * p4 : ℤ) := by
      rw [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.sum_prop, hsig_y0]; push_cast; ring
    linarith
  exact (hcert (L : ℤ) (g : ℤ) (by exact_mod_cast hL) (by exact_mod_cast hg) hP_ge h2bP hcov_b hgap_b).1

private theorem solve_base3 {b q p3 p4 p5 e3 e4 e5 L g capM maxL M3 M4 M5 : ℕ}
    {bs : Coordinates} {A B A3 A4 A5 : List ℕ}
    (hL : 1 ≤ L) (hg : 1 ≤ g) (hcap_le : capM ≤ 10^21) (hcap_2L : 2 * L ≤ 3 * capM / 5)
    (hcap_cube : g * g * 10^21 ≤ (3 * capM / 5 - 2 * L) * (3 * capM / 5 - 2 * L) * capM)
    (hp3 : p3.Prime) (hp3_7 : 7 ≤ p3) (hp4 : p4.Prime) (h34 : p3 + 2 ≤ p4)
    (hp5 : p5.Prime) (h45 : p4 + 2 ≤ p5)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hb_pos : 0 < b) (hq : q.Prime) (hcop_q : b.Coprime q)
    (hb_eq : b = 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * number bs)
    (hsig_b : ArithmeticFunction.sigma 1 b = 24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * divisorSum bs)
    (hfit : TailFits (p5 + 2) (bs ++ [(q, 1)]))
    (hlen : bs.length + 1 ≤ maxL)
    (hfuel : capM ≤ 15 * p3 * p4 * p5 * 13 ^ 6)
    (hcert_P : (2 * (g : ℤ) + 1) * (2 * (L : ℤ) + 8 * (g : ℤ) + 8) ≤ (24 * (p3 + 1) * (p4 + 1) * (p5 + 1) : ℤ) - (15 * p3 * p4 * p5 : ℤ))
    (hML3 : (M3 : ℤ) + (p3 : ℤ) * (L : ℤ) ≤ ((24 * (p3 + 1) * (p4 + 1) * (p5 + 1) : ℤ) - (15 * p3 * p4 * p5 : ℤ)) - (L : ℤ) + 1)
    (hbig3 : 2 * (p3 : ℤ) * (L : ℤ) + 2 ≤ ((p3 : ℤ) - 1) * ((24 * (p3 + 1) * (p4 + 1) * (p5 + 1) : ℤ) - (15 * p3 * p4 * p5 : ℤ)))
    (hML4 : (M4 : ℤ) + (p4 : ℤ) * (L : ℤ) ≤ ((24 * (p3 + 1) * (p4 + 1) * (p5 + 1) : ℤ) - (15 * p3 * p4 * p5 : ℤ)) - (L : ℤ) + 1)
    (hbig4 : 2 * (p4 : ℤ) * (L : ℤ) + 2 ≤ ((p4 : ℤ) - 1) * ((24 * (p3 + 1) * (p4 + 1) * (p5 + 1) : ℤ) - (15 * p3 * p4 * p5 : ℤ)))
    (hML5 : (M5 : ℤ) + (p5 : ℤ) * (L : ℤ) ≤ ((24 * (p3 + 1) * (p4 + 1) * (p5 + 1) : ℤ) - (15 * p3 * p4 * p5 : ℤ)) - (L : ℤ) + 1)
    (hbig5 : 2 * (p5 : ℤ) * (L : ℤ) + 2 ≤ ((p5 : ℤ) - 1) * ((24 * (p3 + 1) * (p4 + 1) * (p5 + 1) : ℤ) - (15 * p3 * p4 * p5 : ℤ)))
    (hseed : checkSeed (15 * p3 * p4 * p5) (24 * (p3 + 1) * (p4 + 1) * (p5 + 1)) L g A B = true)
    (hmod3 : checkModRes (15 * p4 * p5) p3 M3 A3 = true)
    (hmod4 : checkModRes (15 * p3 * p5) p4 M4 A4 = true)
    (hmod5 : checkModRes (15 * p3 * p4) p5 M5 A5 = true)
    (hboot : powers p3 capM 15 24 (fun m s => powers p4 capM m s (fun m s => powers p5 capM m s (bootLift g L capM maxL 6 (p5 + 2)))) = true)
    (hnlt : b * q < 10^21) (hab : (b * q).Abundant) (prim : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (h2bP : 2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (hcert : ∀ L' g' : ℤ, 1 ≤ L' → 1 ≤ g' → (2 * g' + 1) * (2 * L' + 8 * g' + 8) ≤ ∑ d ∈ b.properDivisors, (d : ℤ) →
      2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ) →
      (∀ y : ℤ, L' ≤ y → y ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - L' → ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ b.properDivisors, (d : ℤ) →
        ∃ i : ℤ, (∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ k - g' < i ∧ i ≤ k) →
      ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) < L' ∧
      (Nat.gcd (ArithmeticFunction.sigma 1 b) (2 * b) : ℤ) < L') :
    ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) < (L : ℤ) := by
  have hp3_pos := hp3.pos
  have hp4_pos := hp4.pos
  have hp5_pos := hp5.pos
  have hp3_nd15 : ¬ p3 ∣ 15 := prime_ge7_not_dvd_15 hp3 hp3_7
  have hp4_nd15 : ¬ p4 ∣ 15 := prime_ge7_not_dvd_15 hp4 (by omega)
  have hp5_nd15 : ¬ p5 ∣ 15 := prime_ge7_not_dvd_15 hp5 (by omega)
  have hp3_nd4 : ¬ p3 ∣ p4 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hp4).mp h; omega
  have hp3_nd5 : ¬ p3 ∣ p5 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hp5).mp h; omega
  have hp4_nd3 : ¬ p4 ∣ p3 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp4 hp3).mp h; omega
  have hp4_nd5 : ¬ p4 ∣ p5 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp4 hp5).mp h; omega
  have hp5_nd3 : ¬ p5 ∣ p3 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp5 hp3).mp h; omega
  have hp5_nd4 : ¬ p5 ∣ p4 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp5 hp4).mp h; omega
  have hsig_ps : ∀ (p : ℕ) (hp : p.Prime) (k : ℕ), ArithmeticFunction.sigma 1 (p ^ k) = powerSum p k := by
    intro p hp k
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, powerSum_eq_sum]
  have hsig_y0 : ArithmeticFunction.sigma 1 (15 * p3 * p4 * p5) = 24 * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    have hc1 : Nat.Coprime 15 p3 := ((Nat.Prime.coprime_iff_not_dvd hp3).mpr hp3_nd15).symm
    have hc2 : Nat.Coprime (15 * p3) p4 := Nat.Coprime.mul_left
      ((Nat.Prime.coprime_iff_not_dvd hp4).mpr hp4_nd15).symm
      ((Nat.Prime.coprime_iff_not_dvd hp4).mpr hp4_nd3).symm
    have hc3 : Nat.Coprime (15 * p3 * p4) p5 := Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((Nat.Prime.coprime_iff_not_dvd hp5).mpr hp5_nd15).symm
      ((Nat.Prime.coprime_iff_not_dvd hp5).mpr hp5_nd3).symm)
      ((Nat.Prime.coprime_iff_not_dvd hp5).mpr hp5_nd4).symm
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc3,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1,
      show ArithmeticFunction.sigma 1 15 = 24 by decide,
      sigma_one_prime hp3, sigma_one_prime hp4, sigma_one_prime hp5]
  obtain ⟨hcov0, hdn0, hup0⟩ := checkSeed_sound hL hg hsig_y0 hseed
  have hPy0_eq : (∑ d ∈ (15 * p3 * p4 * p5).properDivisors, (d : ℤ)) =
      (24 * (p3 + 1) * (p4 + 1) * (p5 + 1) : ℤ) - (15 * p3 * p4 * p5 : ℤ) := by
    rw [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.sum_prop, hsig_y0]; push_cast; ring
  have hdvd_b : ∀ d : ℕ, d ∣ b → d.Deficient := fun d hd =>
    prim d (Nat.mem_properDivisors.mpr ⟨hd.trans (dvd_mul_right b q),
      (Nat.le_of_dvd hb_pos hd).trans_lt (lt_mul_of_one_lt_right hb_pos hq.one_lt)⟩)
  -- Step 1: lift p3 (1 -> e3)
  have hcov_e3 : ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (15 * p3 ^ e3 * p4 * p5).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (15 * p3 ^ e3 * p4 * p5).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
    have hnd3 : ¬ p3 ∣ 15 * p4 * p5 := fun h => by
      rcases hp3.dvd_mul.mp h with h | h
      · rcases hp3.dvd_mul.mp h with h | h; exact hp3_nd15 h; exact hp3_nd4 h
      · exact hp3_nd5 h
    have hx_def : (15 * p4 * p5).Deficient := hdvd_b (15 * p4 * p5) (by
      rw [hb_eq]
      have h1 : 15 * p4 * p5 ∣ 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
        mul_dvd_mul (mul_dvd_mul (dvd_mul_right 15 _) (dvd_pow_self p4 (by omega))) (dvd_pow_self p5 (by omega))
      exact dvd_mul_of_dvd_left h1 _)
    have heq0 : (15 * p4 * p5) * p3 ^ 1 = 15 * p3 * p4 * p5 := by ring
    have hres := lift_prime_mod_pow (x := 15 * p4 * p5) (p := p3) (k0 := 1) (e := e3 - 1)
      hp3 hp3_7 hnd3 (dvd_mul_of_dvd_left (dvd_mul_right 15 p4) p5) (by positivity) hx_def le_rfl hL
      (by rwa [heq0]) (checkModRes_sound (by positivity) hmod3) (by rwa [heq0, hPy0_eq]) (by rwa [heq0, hPy0_eq])
    have heq1 : (15 * p4 * p5) * p3 ^ (1 + (e3 - 1)) = 15 * p3 ^ e3 * p4 * p5 := by
      rw [Nat.add_sub_of_le he3]; ring
    rwa [heq1] at hres
  -- Step 2: lift p4 (1 -> e4)
  have hcov_e4 : ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (15 * p3 ^ e3 * p4 ^ e4 * p5).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (15 * p3 ^ e3 * p4 ^ e4 * p5).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
    have hnd4 : ¬ p4 ∣ 15 * p3 ^ e3 * p5 := fun h => by
      rcases hp4.dvd_mul.mp h with h | h
      · rcases hp4.dvd_mul.mp h with h | h; exact hp4_nd15 h; exact hp4_nd3 (hp4.dvd_of_dvd_pow h)
      · exact hp4_nd5 h
    have hx_def : (15 * p3 ^ e3 * p5).Deficient := hdvd_b (15 * p3 ^ e3 * p5) (by
      rw [hb_eq]
      have h1 : 15 * p3 ^ e3 * p5 ∣ 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
        mul_dvd_mul (dvd_mul_right _ _) (dvd_pow_self p5 (by omega))
      exact dvd_mul_of_dvd_left h1 _)
    have hres4 : ∀ r < p4, ∃ v ≤ M4, v % p4 = r ∧ ∃ s ⊆ (15 * p3 ^ e3 * p5).divisors, ∑ d ∈ s, d = v := by
      intro r hr
      obtain ⟨v, hvM, hvr, s, hs, es⟩ := checkModRes_sound (by positivity) hmod4 r hr
      refine ⟨v, hvM, hvr, s, fun d hd => ?_, es⟩
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans
        (mul_dvd_mul_right (mul_dvd_mul_left 15 (dvd_pow_self p3 (by omega))) p5), by positivity⟩
    have heq0 : (15 * p3 ^ e3 * p5) * p4 ^ 1 = 15 * p3 ^ e3 * p4 * p5 := by ring
    have hmono : (∑ d ∈ (15 * p3 * p4 * p5).properDivisors, (d : ℤ)) ≤
        ∑ d ∈ Nat.properDivisors ((15 * p3 ^ e3 * p5) * p4 ^ 1), (d : ℤ) := by
      rw [heq0]
      exact OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.psum_mono _ _ (mul_dvd_mul_right (mul_dvd_mul_right (mul_dvd_mul_left 15 (dvd_pow_self p3 (by omega))) p4) p5) (by positivity)
    have hbig4' : 2 * (p4 : ℤ) * (L : ℤ) + 2 ≤
        ((p4 : ℤ) - 1) * (∑ d ∈ Nat.properDivisors ((15 * p3 ^ e3 * p5) * p4 ^ 1), (d : ℤ)) :=
      hbig4.trans (mul_le_mul_of_nonneg_left (hPy0_eq ▸ hmono) (by omega))
    have hres := lift_prime_mod_pow (x := 15 * p3 ^ e3 * p5) (p := p4) (k0 := 1) (e := e4 - 1)
      hp4 (by omega) hnd4 (dvd_mul_of_dvd_left (dvd_mul_right 15 _) p5) (by positivity) hx_def le_rfl hL
      (by rwa [heq0]) hres4 (by linarith) hbig4'
    have heq1 : (15 * p3 ^ e3 * p5) * p4 ^ (1 + (e4 - 1)) = 15 * p3 ^ e3 * p4 ^ e4 * p5 := by
      rw [Nat.add_sub_of_le he4]; ring
    rwa [heq1] at hres
  -- Step 3: lift p5 (1 -> e5)
  have hcov_e5 : ∀ t : ℤ, (L : ℤ) ≤ t → t ≤ (∑ d ∈ (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, (d : ℤ)) - (L : ℤ) →
      ∃ s ⊆ (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
    have hnd5 : ¬ p5 ∣ 15 * p3 ^ e3 * p4 ^ e4 := fun h => by
      rcases hp5.dvd_mul.mp h with h | h
      · rcases hp5.dvd_mul.mp h with h | h; exact hp5_nd15 h; exact hp5_nd3 (hp5.dvd_of_dvd_pow h)
      · exact hp5_nd4 (hp5.dvd_of_dvd_pow h)
    have hx_def : (15 * p3 ^ e3 * p4 ^ e4).Deficient := hdvd_b (15 * p3 ^ e3 * p4 ^ e4) (by
      rw [hb_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hres5 : ∀ r < p5, ∃ v ≤ M5, v % p5 = r ∧ ∃ s ⊆ (15 * p3 ^ e3 * p4 ^ e4).divisors, ∑ d ∈ s, d = v := by
      intro r hr
      obtain ⟨v, hvM, hvr, s, hs, es⟩ := checkModRes_sound (by positivity) hmod5 r hr
      refine ⟨v, hvM, hvr, s, fun d hd => ?_, es⟩
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans
        (mul_dvd_mul (mul_dvd_mul_left 15 (dvd_pow_self p3 (by omega))) (dvd_pow_self p4 (by omega))), by positivity⟩
    have hmono : (∑ d ∈ (15 * p3 * p4 * p5).properDivisors, (d : ℤ)) ≤
        ∑ d ∈ Nat.properDivisors ((15 * p3 ^ e3 * p4 ^ e4) * p5 ^ 1), (d : ℤ) := by
      rw [pow_one]
      exact OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.psum_mono _ _ (mul_dvd_mul_right (mul_dvd_mul (mul_dvd_mul_left 15 (dvd_pow_self p3 (by omega))) (dvd_pow_self p4 (by omega))) p5) (by positivity)
    have hbig5' : 2 * (p5 : ℤ) * (L : ℤ) + 2 ≤
        ((p5 : ℤ) - 1) * (∑ d ∈ Nat.properDivisors ((15 * p3 ^ e3 * p4 ^ e4) * p5 ^ 1), (d : ℤ)) :=
      hbig5.trans (mul_le_mul_of_nonneg_left (hPy0_eq ▸ hmono) (by omega))
    have hres := lift_prime_mod_pow (x := 15 * p3 ^ e3 * p4 ^ e4) (p := p5) (k0 := 1) (e := e5 - 1)
      hp5 (by omega) hnd5 (dvd_mul_of_dvd_left (dvd_mul_right 15 _) _) (by positivity) hx_def le_rfl hL
      (by simpa [pow_one] using hcov_e4) hres5 (by linarith) hbig5'
    rwa [Nat.add_sub_of_le he5] at hres
  have hdvd_y0_m0 : 15 * p3 * p4 * p5 ∣ 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
    mul_dvd_mul (mul_dvd_mul (mul_dvd_mul_left 15 (dvd_pow_self p3 (by omega))) (dvd_pow_self p4 (by omega))) (dvd_pow_self p5 (by omega))
  have hm0_pos : 0 < 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by positivity
  have hdn_m0 : ∀ j : ℤ, 0 ≤ j → j < (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - (g : ℤ) < i ∧ i ≤ j :=
    fun j hj0 hjL => let ⟨i, hi, h1, h2⟩ := hdn0 j hj0 hjL; ⟨i, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.mono _ _ hdvd_y0_m0 hm0_pos i hi, h1, h2⟩
  have hup_m0 : ∀ j : ℤ, 0 < j → j ≤ (L : ℤ) →
      ∃ i : ℤ, (∃ s ⊆ (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j ≤ i ∧ i < j + (g : ℤ) :=
    fun j hj0 hjL => let ⟨i, hi, h1, h2⟩ := hup0 j hj0 hjL; ⟨i, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.mono _ _ hdvd_y0_m0 hm0_pos i hi, h1, h2⟩
  have hpref : Prefix (p5 + 2) (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) (24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5) := by
    have h0 : Prefix 3 1 1 := ⟨by decide, fun u _ ud => by have := Nat.eq_one_of_dvd_one ud; omega⟩
    have h3 := h0.extend (j := 1) le_rfl Nat.prime_three
    have h5 := h3.extend (j := 1) (by decide : 3 + 2 ≤ 5) Nat.prime_five
    have h3' := h5.extend (j := e3) (by omega : 5 + 2 ≤ p3) hp3
    have h4' := h3'.extend (j := e4) h34 hp4
    have h5' := h4'.extend (j := e5) h45 hp5
    simpa only [one_mul, show (3 ^ 1 * 5 ^ 1 : ℕ) = 15 by decide,
      show powerSum 3 1 * powerSum 5 1 = 24 by decide] using h5'
  have hsig_m0 : ArithmeticFunction.sigma 1 (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) =
      24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 := by
    have hc1 : Nat.Coprime 15 (p3 ^ e3) := Nat.Coprime.pow_right e3 ((Nat.Prime.coprime_iff_not_dvd hp3).mpr hp3_nd15).symm
    have hc2 : Nat.Coprime (15 * p3 ^ e3) (p4 ^ e4) := Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left
      ((Nat.Prime.coprime_iff_not_dvd hp4).mpr hp4_nd15).symm
      (Nat.Coprime.pow_left e3 ((Nat.Prime.coprime_iff_not_dvd hp4).mpr hp4_nd3).symm))
    have hc3 : Nat.Coprime (15 * p3 ^ e3 * p4 ^ e4) (p5 ^ e5) := Nat.Coprime.pow_right e5 (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((Nat.Prime.coprime_iff_not_dvd hp5).mpr hp5_nd15).symm
      (Nat.Coprime.pow_left e3 ((Nat.Prime.coprime_iff_not_dvd hp5).mpr hp5_nd3).symm))
      (Nat.Coprime.pow_left e4 ((Nat.Prime.coprime_iff_not_dvd hp5).mpr hp5_nd4).symm))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc3,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1,
      show ArithmeticFunction.sigma 1 15 = 24 by decide,
      hsig_ps p3 hp3 e3, hsig_ps p4 hp4 e4, hsig_ps p5 hp5 e5]
  have hok_m0 : 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < capM →
      bootLift g L capM maxL 6 (p5 + 2) (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
        (24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5) = true := by
    intro hlt
    have hlt4 : 15 * p3 ^ e3 * p4 ^ e4 < capM := (Nat.le_mul_of_pos_right _ (pow_pos hp5_pos e5)).trans_lt hlt
    have hlt3 : 15 * p3 ^ e3 < capM := (Nat.le_mul_of_pos_right _ (pow_pos hp4_pos e4)).trans_lt hlt4
    have h3 := powers_sound (by omega) he3 (by decide) hcap_le hlt3 hboot
    have h4 := powers_sound (by omega) he4 (by positivity) hcap_le hlt4 h3
    exact powers_sound (by omega) he5 (by positivity) hcap_le hlt h4
  have hbq_eq : b * q = (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * number (bs ++ [(q, 1)]) := by
    rw [hb_eq, number_append]
    have hq1 : number [(q, 1)] = q := by simp [number]
    rw [hq1]; ring
  have hsig_bq : ArithmeticFunction.sigma 1 (b * q) =
      (24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5) * divisorSum (bs ++ [(q, 1)]) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_q, hsig_b,
      sigma_one_prime hq, divisorSum_append]
    have hqds : divisorSum [(q, 1)] = q + 1 := by simp [divisorSum, powerSum]; omega
    rw [hqds]; ring
  have hab' : 2 * ((15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * number (bs ++ [(q, 1)])) <
      (24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5) * divisorSum (bs ++ [(q, 1)]) := by
    rw [← hbq_eq, ← hsig_bq, ArithmeticFunction.sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  have hfuel_m0 : capM ≤ 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * 13 ^ 6 :=
    hfuel.trans (Nat.mul_le_mul_right (13 ^ 6) (Nat.le_of_dvd hm0_pos hdvd_y0_m0))
  have h15_m0 : 15 ∣ 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 15 _) _) _
  obtain ⟨hcov_b, hdn_b, hup_b⟩ := lift_tail_bs hL hg hcap_le hcap_2L hcap_cube h15_m0 hm0_pos hsig_m0
    hpref (by omega) hcov_e5 hdn_m0 hup_m0 hfit hlen hfuel_m0 hok_m0
    (by rwa [← hbq_eq]) hab' (by rwa [← hbq_eq])
  rw [← hb_eq] at hcov_b hdn_b hup_b
  have hgap_b := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.gap_of_cov b (L : ℤ) (g : ℤ) (by exact_mod_cast hg) hcov_b hdn_b hup_b
  have hP_ge : (2 * (g : ℤ) + 1) * (2 * (L : ℤ) + 8 * (g : ℤ) + 8) ≤ ∑ d ∈ b.properDivisors, (d : ℤ) := by
    have hmono := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.psum_mono (15 * p3 * p4 * p5) b (hdvd_y0_m0.trans (by rw [hb_eq]; exact dvd_mul_right _ _)) hb_pos
    linarith
  exact (hcert (L : ℤ) (g : ℤ) (by exact_mod_cast hL) (by exact_mod_cast hg) hP_ge h2bP hcov_b hgap_b).1

private theorem checkBase2_sound {b q e3 e4 L g capM maxL : ℕ} {c : Base2Case} {bs : Coordinates}
    (hok : checkBase2 L g capM maxL c = true)
    (hL : 1 ≤ L) (hg : 1 ≤ g) (hcap_le : capM ≤ 10^21) (hcap_2L : 2 * L ≤ 3 * capM / 5)
    (hcap_cube : g * g * 10^21 ≤ (3 * capM / 5 - 2 * L) * (3 * capM / 5 - 2 * L) * capM)
    (hp3 : c.p3.Prime) (hp3_7 : 7 ≤ c.p3) (hp4 : c.p4.Prime) (h34 : c.p3 + 2 ≤ c.p4) (hp4_11 : 11 ≤ c.p4)
    (hk3 : 1 ≤ c.k3) (he3 : c.k3 ≤ e3) (he4 : 1 ≤ e4)
    (hb_pos : 0 < b) (hq : q.Prime) (hcop_q : b.Coprime q)
    (hb_eq : b = 15 * c.p3 ^ e3 * c.p4 ^ e4 * number bs)
    (hsig_b : ArithmeticFunction.sigma 1 b = 24 * powerSum c.p3 e3 * powerSum c.p4 e4 * divisorSum bs)
    (hfit : TailFits (c.p4 + 2) (bs ++ [(q, 1)])) (hlen : bs.length + 1 ≤ maxL)
    (hnlt : b * q < 10^21) (hab : (b * q).Abundant) (prim : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (h2bP : 2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (hcert : ∀ L' g' : ℤ, 1 ≤ L' → 1 ≤ g' → (2 * g' + 1) * (2 * L' + 8 * g' + 8) ≤ ∑ d ∈ b.properDivisors, (d : ℤ) →
      2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ) →
      (∀ y : ℤ, L' ≤ y → y ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - L' → ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ b.properDivisors, (d : ℤ) →
        ∃ i : ℤ, (∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ k - g' < i ∧ i ≤ k) →
      ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) < L' ∧
      (Nat.gcd (ArithmeticFunction.sigma 1 b) (2 * b) : ℤ) < L') :
    ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) < (L : ℤ) := by
  unfold checkBase2 at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt_s, hcP⟩, hM3⟩, hb3⟩, hM4⟩, hb4⟩, hfuel⟩, hseed⟩, hm3⟩, hm4⟩, hboot⟩ := hok
  have hP_cast : (((24 * powerSum c.p3 c.k3 * (c.p4 + 1) - 15 * c.p3 ^ c.k3 * c.p4 : ℕ) : ℤ)) =
      (24 * powerSum c.p3 c.k3 * (c.p4 + 1) : ℤ) - (15 * c.p3 ^ c.k3 * c.p4 : ℤ) := by
    rw [Nat.cast_sub hlt_s.le]; push_cast; ring
  have hcert_P' : (2 * (g : ℤ) + 1) * (2 * (L : ℤ) + 8 * (g : ℤ) + 8) ≤
      (24 * powerSum c.p3 c.k3 * (c.p4 + 1) : ℤ) - (15 * c.p3 ^ c.k3 * c.p4 : ℤ) := by
    rw [← hP_cast]; exact_mod_cast hcP
  have hML3' : (c.M3 : ℤ) + (c.p3 : ℤ) * (L : ℤ) ≤
      ((24 * powerSum c.p3 c.k3 * (c.p4 + 1) : ℤ) - (15 * c.p3 ^ c.k3 * c.p4 : ℤ)) - (L : ℤ) + 1 := by
    have : (c.M3 : ℤ) + (c.p3 : ℤ) * (L : ℤ) + (L : ℤ) ≤ ((24 * powerSum c.p3 c.k3 * (c.p4 + 1) - 15 * c.p3 ^ c.k3 * c.p4 : ℕ) : ℤ) + 1 := by exact_mod_cast hM3
    omega
  have hbig3' : 2 * (c.p3 : ℤ) * (L : ℤ) + 2 ≤
      ((c.p3 : ℤ) - 1) * ((24 * powerSum c.p3 c.k3 * (c.p4 + 1) : ℤ) - (15 * c.p3 ^ c.k3 * c.p4 : ℤ)) := by
    rw [← hP_cast]
    have h1 : (2 * c.p3 * L + 2 : ℤ) ≤ ((c.p3 - 1 : ℕ) : ℤ) * ((24 * powerSum c.p3 c.k3 * (c.p4 + 1) - 15 * c.p3 ^ c.k3 * c.p4 : ℕ) : ℤ) := by exact_mod_cast hb3
    rw [Nat.cast_sub (by omega : 1 ≤ c.p3), Nat.cast_one] at h1
    exact h1
  have hML4' : (c.M4 : ℤ) + (c.p4 : ℤ) * (L : ℤ) ≤
      ((24 * powerSum c.p3 c.k3 * (c.p4 + 1) : ℤ) - (15 * c.p3 ^ c.k3 * c.p4 : ℤ)) - (L : ℤ) + 1 := by
    have : (c.M4 : ℤ) + (c.p4 : ℤ) * (L : ℤ) + (L : ℤ) ≤ ((24 * powerSum c.p3 c.k3 * (c.p4 + 1) - 15 * c.p3 ^ c.k3 * c.p4 : ℕ) : ℤ) + 1 := by exact_mod_cast hM4
    omega
  have hbig4' : 2 * (c.p4 : ℤ) * (L : ℤ) + 2 ≤
      ((c.p4 : ℤ) - 1) * ((24 * powerSum c.p3 c.k3 * (c.p4 + 1) : ℤ) - (15 * c.p3 ^ c.k3 * c.p4 : ℤ)) := by
    rw [← hP_cast]
    have h1 : (2 * c.p4 * L + 2 : ℤ) ≤ ((c.p4 - 1 : ℕ) : ℤ) * ((24 * powerSum c.p3 c.k3 * (c.p4 + 1) - 15 * c.p3 ^ c.k3 * c.p4 : ℕ) : ℤ) := by exact_mod_cast hb4
    rw [Nat.cast_sub (by omega : 1 ≤ c.p4), Nat.cast_one] at h1
    exact h1
  exact solve_base2 hL hg hcap_le hcap_2L hcap_cube hp3 hp3_7 hp4 h34 hp4_11 hk3 he3 he4 hb_pos hq hcop_q
    hb_eq hsig_b hfit hlen hfuel hcert_P' hML3' hbig3' hML4' hbig4' hseed hm3 hm4 hboot hnlt hab prim h2bP hcert

private theorem checkBase3_sound {b q e3 e4 e5 L g capM maxL : ℕ} {c : Base3Case} {bs : Coordinates}
    (hok : checkBase3 L g capM maxL c = true)
    (hL : 1 ≤ L) (hg : 1 ≤ g) (hcap_le : capM ≤ 10^21) (hcap_2L : 2 * L ≤ 3 * capM / 5)
    (hcap_cube : g * g * 10^21 ≤ (3 * capM / 5 - 2 * L) * (3 * capM / 5 - 2 * L) * capM)
    (hp3 : c.p3.Prime) (hp3_7 : 7 ≤ c.p3) (hp4 : c.p4.Prime) (h34 : c.p3 + 2 ≤ c.p4)
    (hp5 : c.p5.Prime) (h45 : c.p4 + 2 ≤ c.p5)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hb_pos : 0 < b) (hq : q.Prime) (hcop_q : b.Coprime q)
    (hb_eq : b = 15 * c.p3 ^ e3 * c.p4 ^ e4 * c.p5 ^ e5 * number bs)
    (hsig_b : ArithmeticFunction.sigma 1 b = 24 * powerSum c.p3 e3 * powerSum c.p4 e4 * powerSum c.p5 e5 * divisorSum bs)
    (hfit : TailFits (c.p5 + 2) (bs ++ [(q, 1)])) (hlen : bs.length + 1 ≤ maxL)
    (hnlt : b * q < 10^21) (hab : (b * q).Abundant) (prim : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (h2bP : 2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (hnot : ¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = (ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ))
    (h30 : 30 ≤ (ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ))
    (hmod12 : ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) % 12 = 6)
    (hcert : ∀ L' g' : ℤ, 1 ≤ L' → 1 ≤ g' → (2 * g' + 1) * (2 * L' + 8 * g' + 8) ≤ ∑ d ∈ b.properDivisors, (d : ℤ) →
      2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ) →
      (∀ y : ℤ, L' ≤ y → y ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - L' → ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ b.properDivisors, (d : ℤ) →
        ∃ i : ℤ, (∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ k - g' < i ∧ i ≤ k) →
      ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) < L' ∧
      (Nat.gcd (ArithmeticFunction.sigma 1 b) (2 * b) : ℤ) < L') :
    ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)).toNat ∈ c.g6 := by
  unfold checkBase3 at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt_s, hcP⟩, hM3⟩, hb3⟩, hM4⟩, hb4⟩, hM5⟩, hb5⟩, hfuel⟩, hseed⟩, hm3⟩, hm4⟩, hm5⟩, hmod12c⟩, hboot⟩ := hok
  have hP_cast : (((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) - 15 * c.p3 * c.p4 * c.p5 : ℕ) : ℤ)) =
      (24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) : ℤ) - (15 * c.p3 * c.p4 * c.p5 : ℤ) := by
    rw [Nat.cast_sub hlt_s.le]; push_cast; ring
  have hcert_P' : (2 * (g : ℤ) + 1) * (2 * (L : ℤ) + 8 * (g : ℤ) + 8) ≤
      (24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) : ℤ) - (15 * c.p3 * c.p4 * c.p5 : ℤ) := by
    rw [← hP_cast]; exact_mod_cast hcP
  have hML3' : (c.M3 : ℤ) + (c.p3 : ℤ) * (L : ℤ) ≤
      ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) : ℤ) - (15 * c.p3 * c.p4 * c.p5 : ℤ)) - (L : ℤ) + 1 := by
    have : (c.M3 : ℤ) + (c.p3 : ℤ) * (L : ℤ) + (L : ℤ) ≤ ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) - 15 * c.p3 * c.p4 * c.p5 : ℕ) : ℤ) + 1 := by exact_mod_cast hM3
    omega
  have hbig3' : 2 * (c.p3 : ℤ) * (L : ℤ) + 2 ≤
      ((c.p3 : ℤ) - 1) * ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) : ℤ) - (15 * c.p3 * c.p4 * c.p5 : ℤ)) := by
    rw [← hP_cast]
    have h1 : (2 * c.p3 * L + 2 : ℤ) ≤ ((c.p3 - 1 : ℕ) : ℤ) * ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) - 15 * c.p3 * c.p4 * c.p5 : ℕ) : ℤ) := by exact_mod_cast hb3
    rw [Nat.cast_sub (by omega : 1 ≤ c.p3), Nat.cast_one] at h1; exact h1
  have hML4' : (c.M4 : ℤ) + (c.p4 : ℤ) * (L : ℤ) ≤
      ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) : ℤ) - (15 * c.p3 * c.p4 * c.p5 : ℤ)) - (L : ℤ) + 1 := by
    have : (c.M4 : ℤ) + (c.p4 : ℤ) * (L : ℤ) + (L : ℤ) ≤ ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) - 15 * c.p3 * c.p4 * c.p5 : ℕ) : ℤ) + 1 := by exact_mod_cast hM4
    omega
  have hbig4' : 2 * (c.p4 : ℤ) * (L : ℤ) + 2 ≤
      ((c.p4 : ℤ) - 1) * ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) : ℤ) - (15 * c.p3 * c.p4 * c.p5 : ℤ)) := by
    rw [← hP_cast]
    have h1 : (2 * c.p4 * L + 2 : ℤ) ≤ ((c.p4 - 1 : ℕ) : ℤ) * ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) - 15 * c.p3 * c.p4 * c.p5 : ℕ) : ℤ) := by exact_mod_cast hb4
    rw [Nat.cast_sub (by omega : 1 ≤ c.p4), Nat.cast_one] at h1; exact h1
  have hML5' : (c.M5 : ℤ) + (c.p5 : ℤ) * (L : ℤ) ≤
      ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) : ℤ) - (15 * c.p3 * c.p4 * c.p5 : ℤ)) - (L : ℤ) + 1 := by
    have : (c.M5 : ℤ) + (c.p5 : ℤ) * (L : ℤ) + (L : ℤ) ≤ ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) - 15 * c.p3 * c.p4 * c.p5 : ℕ) : ℤ) + 1 := by exact_mod_cast hM5
    omega
  have hbig5' : 2 * (c.p5 : ℤ) * (L : ℤ) + 2 ≤
      ((c.p5 : ℤ) - 1) * ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) : ℤ) - (15 * c.p3 * c.p4 * c.p5 : ℤ)) := by
    rw [← hP_cast]
    have h1 : (2 * c.p5 * L + 2 : ℤ) ≤ ((c.p5 - 1 : ℕ) : ℤ) * ((24 * (c.p3 + 1) * (c.p4 + 1) * (c.p5 + 1) - 15 * c.p3 * c.p4 * c.p5 : ℕ) : ℤ) := by exact_mod_cast hb5
    rw [Nat.cast_sub (by omega : 1 ≤ c.p5), Nat.cast_one] at h1; exact h1
  have hEL := solve_base3 hL hg hcap_le hcap_2L hcap_cube hp3 hp3_7 hp4 h34 hp5 h45 he3 he4 he5
    hb_pos hq hcop_q hb_eq hsig_b hfit hlen hfuel hcert_P' hML3' hbig3' hML4' hbig4' hML5' hbig5'
    hseed hm3 hm4 hm5 hboot hnlt hab prim h2bP hcert
  by_contra hnin
  have hy0_pos : 0 < 15 * c.p3 * c.p4 * c.p5 := by have := hp3.pos; have := hp4.pos; have := hp5.pos; positivity
  have hy0_dvd : 15 * c.p3 * c.p4 * c.p5 ∣ b := by
    rw [hb_eq]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul_left 15 (dvd_pow_self c.p3 (by omega)))
      (dvd_pow_self c.p4 (by omega))) (dvd_pow_self c.p5 (by omega))) _
  obtain ⟨s, hs, es⟩ := checkMod12Excl_sound hy0_pos hmod12c _ (by omega) (by omega) (by omega) hnin
  apply hnot
  refine ⟨s, fun d hd => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans hy0_dvd, hb_pos.ne'⟩, ?_⟩
  rw [← Nat.cast_sum, es]; omega


private theorem excess_toNat_eq {n : ℕ}
    (h : 0 < (ArithmeticFunction.sigma 1 n : ℤ) - 2 * (n : ℤ)) :
    ((ArithmeticFunction.sigma 1 n : ℤ) - 2 * (n : ℤ)).toNat = (∑ d ∈ n.divisors, d) - 2 * n := by
  rw [ArithmeticFunction.sigma_one_apply] at h ⊢
  omega

private theorem powerSum_ge_succ {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ powerSum p e := by
  have hpos : ∀ k, 1 ≤ powerSum p k := fun k => by
    induction k with
    | zero => simp [powerSum]
    | succ k ih => rw [powerSum]; exact Nat.le_add_right_of_le ih
  cases e with
  | zero => omega
  | succ k =>
    rw [powerSum_mul_step]
    have h1 := Nat.mul_le_mul_right p (hpos k)
    omega

private theorem finish_walk3 {b q p3 p4 p5 e3 e4 e5 k minRem qmin : ℕ} {bs3 : Coordinates}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_13 : 13 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (hqmin : p5 + 2 ≤ qmin)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (h15_num : b * q = 15 * number ((p3, e3) :: (p4, e4) :: (p5, e5) :: (bs3 ++ [(q, 1)])))
    (h24_sig : ∑ d ∈ (b * q).divisors, d = 24 * divisorSum ((p3, e3) :: (p4, e4) :: (p5, e5) :: (bs3 ++ [(q, 1)])))
    (hfit_after5 : TailFits qmin (bs3 ++ [(q, 1)]))
    (hsingle : LastSingle ((p3, e3) :: (p4, e4) :: (p5, e5) :: (bs3 ++ [(q, 1)])))
    (hnlt : b * q < 10^21)
    (h30 : 30 ≤ (ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ))
    (hz_lt : ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)).toNat < 200)
    (hE_eq : ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)).toNat =
      (∑ d ∈ (b * q).divisors, d) - 2 * (b * q))
    (hnot_n : ¬ ∃ T ⊆ (b * q).properDivisors, ∑ x ∈ T, x = ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)).toNat)
    (hlen : bs3.length + 1 ≤ k) (hmin : minRem ≤ (bs3 ++ [(q, 1)]).length)
    (hw_ok : powers p3 ((10^21 - 1) / p5 + 1) 15 24 (fun m s =>
      powers p4 ((10^21 - 1) / p5 + 1) m s (fun m s =>
        powers p5 ((10^21 - 1) / p5 + 1) m s (walk15 (((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)).toNat) k minRem qmin))) = true) :
    False := by
  have hp3_pos := hp3.pos; have hp4_pos := hp4.pos; have hp5_pos := hp5.pos
  have hm_eq : b * q = (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * number (bs3 ++ [(q, 1)]) := by
    rw [h15_num, number_cons, number_cons, number_cons]; ring
  have hs_eq : ∑ d ∈ (b * q).divisors, d = (24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5) * divisorSum (bs3 ++ [(q, 1)]) := by
    rw [h24_sig]
    have hds : divisorSum ((p3, e3) :: (p4, e4) :: (p5, e5) :: (bs3 ++ [(q, 1)])) =
        powerSum p3 e3 * (powerSum p4 e4 * (powerSum p5 e5 * divisorSum (bs3 ++ [(q, 1)]))) := rfl
    rw [hds]; ring
  have hprod_lt : 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p5 < 10^21 := by
    have hrem_ge : p5 ≤ number (bs3 ++ [(q, 1)]) := by
      cases hrem : bs3 ++ [(q, 1)] with
      | nil => simp at hrem
      | cons y ys =>
        rw [hrem] at hfit_after5; rw [number_cons]
        have hy_ge : p5 ≤ y.1 ^ y.2 := (by have := hfit_after5.1; omega : p5 ≤ y.1).trans (Nat.le_self_pow (by have := hfit_after5.2.2.2.2.1; omega) y.1)
        exact hy_ge.trans (Nat.le_mul_of_pos_right _ (tail_pos hfit_after5.2.2.2.2.2))
    have h1 := Nat.mul_le_mul_left (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) hrem_ge
    rw [← hm_eq] at h1; exact h1.trans_lt hnlt
  have hcap_le : (10^21 - 1) / p5 + 1 ≤ 10^21 := by have := Nat.div_le_self (10^21 - 1) p5; omega
  have hlt5 : 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < (10^21 - 1) / p5 + 1 := by
    have h1 : 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 ≤ (10^21 - 1) / p5 := (Nat.le_div_iff_mul_le hp5_pos).mpr (by omega)
    omega
  have hlt4 : 15 * p3 ^ e3 * p4 ^ e4 < (10^21 - 1) / p5 + 1 := (Nat.le_mul_of_pos_right _ (pow_pos hp5_pos e5)).trans_lt hlt5
  have hlt3 : 15 * p3 ^ e3 < (10^21 - 1) / p5 + 1 := (Nat.le_mul_of_pos_right _ (pow_pos hp4_pos e4)).trans_lt hlt4
  have hw3 := powers_sound (by omega) he3 (by decide) hcap_le hlt3 hw_ok
  have hw4 := powers_sound (by omega) he4 (by positivity) hcap_le hlt4 hw3
  have hw5 := powers_sound (by omega) he5 (by positivity) hcap_le hlt5 hw4
  have hsingle' : LastSingle (bs3 ++ [(q, 1)]) := by
    cases hrem : bs3 ++ [(q, 1)] with
    | nil => simp at hrem
    | cons _ _ => rw [hrem] at hsingle; exact hsingle
  cases hrem : bs3 ++ [(q, 1)] with
  | nil => simp at hrem
  | cons u us =>
    obtain ⟨t, et⟩ := u
    rw [hrem] at hm_eq hs_eq hfit_after5 hsingle' hmin
    have hlen_us : us.length + 1 ≤ k := by
      have h1 : (bs3 ++ [(q, 1)]).length = us.length + 1 := by rw [hrem]; simp
      simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega
    have h15_lt : 15 < 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
      have h1 : 13 ≤ p3 ^ e3 := hp3_13.trans (Nat.le_self_pow (by omega) p3)
      have h2 : 1 ≤ p4 ^ e4 := Nat.one_le_pow _ _ hp4_pos
      have h3 : 1 ≤ p5 ^ e5 := Nat.one_le_pow _ _ hp5_pos
      have h123 : 13 ≤ p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        simpa using this
      have h15 := Nat.mul_le_mul_left 15 h123
      rw [show 15 * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) = 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 by ring] at h15
      omega
    have h15_dvd : 15 ∣ 15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 15 _) _) _
    have hsz : ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)).toNat <
        24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 := by
      have h1 : 14 ≤ powerSum p3 e3 := (by omega : 14 ≤ p3 + 1).trans (powerSum_ge_succ he3)
      have h2 : 1 ≤ powerSum p4 e4 := (by omega : 1 ≤ p4 + 1).trans (powerSum_ge_succ he4)
      have h3 : 1 ≤ powerSum p5 e5 := (by omega : 1 ≤ p5 + 1).trans (powerSum_ge_succ he5)
      have h123 : 14 ≤ powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        simpa using this
      have h24 := Nat.mul_le_mul_left 24 h123
      rw [show 24 * (powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5) = 24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 by ring] at h24
      omega
    have heq_w : (24 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5) * divisorSum ((t, et) :: us) =
        2 * ((15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * number ((t, et) :: us)) +
        ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)).toNat := by
      rw [← hs_eq, ← hm_eq, hE_eq]
      have hsig_eq : ∑ d ∈ (b * q).divisors, d = ArithmeticFunction.sigma 1 (b * q) :=
        (ArithmeticFunction.sigma_one_apply _).symm
      rw [← hsig_eq] at h30
      omega
    exact walk15_sound h15_dvd h15_lt (by rwa [← hm_eq]) hw5 (by simp only [List.length_cons] at hmin; omega)
      (by omega) (by positivity) hsz (by omega) hfit_after5 hsingle' hlen_us (by rwa [← hm_eq]) heq_w


private def casesH3_c0 : List Base3Case := [
  ⟨13, 17, 19, 25, 29, 31, [1, 3, 5, 13, 15, 17, 19, 39, 51, 57, 65], [85, 95, 195, 221, 247, 255, 285, 323, 663, 741, 969, 1105, 1235, 1615, 3315, 3705, 4199, 4845, 12597, 20995], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 19], [1, 3, 5, 13, 15, 17], [], [1, 3, 5, 13, 15, 17, 19, 39, 51, 57, 65, 85, 95]⟩,
  ⟨13, 17, 23, 25, 29, 35, [1, 3, 5, 13, 15, 17, 23, 39, 51, 65, 69], [85, 115, 195, 221, 255, 299, 345, 391, 663, 897, 1105, 1173, 1495, 1955, 3315, 4485, 5083, 5865, 15249, 25415], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 23], [1, 3, 5, 13, 15, 17], [], [1, 3, 5, 13, 15, 17, 23, 39, 51, 65, 69, 85]⟩,
  ⟨13, 17, 29, 25, 44, 56, [1, 3, 5, 13, 15, 17, 29, 39, 51, 65, 85], [87, 145, 195, 221, 255, 377, 435, 493, 663, 1105, 1131, 1479, 1885, 2465, 3315, 5655, 6409, 7395, 19227, 32045], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 29], [1, 3, 5, 13, 15, 17, 39], [], [1, 3, 5, 13, 15, 17, 29, 39, 51, 65, 85, 87]⟩,
  ⟨13, 17, 31, 25, 44, 58, [1, 3, 5, 13, 15, 17, 31, 39, 51, 65, 85], [93, 155, 195, 221, 255, 403, 465, 527, 663, 1105, 1209, 1581, 2015, 2635, 3315, 6045, 6851, 7905, 20553, 34255], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 31], [1, 3, 5, 13, 15, 17, 39], [], [1, 3, 5, 13, 15, 17, 31, 39, 51, 65, 85, 93]⟩,
  ⟨13, 17, 37, 25, 61, 64, [1, 3, 5, 13, 15, 17, 37, 39, 51, 65, 85], [111, 185, 195, 221, 255, 481, 555, 629, 663, 1105, 1443, 1887, 2405, 3145, 3315, 7215, 8177, 9435, 24531, 40885], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 37], [1, 3, 5, 13, 15, 17, 39], [], [1, 3, 5, 13, 15, 17, 37, 39, 51, 65, 85]⟩,
  ⟨13, 17, 41, 25, 44, 68, [1, 3, 5, 13, 15, 17, 39, 41, 51, 65, 85], [123, 195, 205, 221, 255, 533, 615, 663, 697, 1105, 1599, 2091, 2665, 3315, 3485, 7995, 9061, 10455, 27183, 45305], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39], [], [1, 3, 5, 13, 15, 17, 39, 41, 51, 65, 85]⟩,
  ⟨13, 17, 43, 25, 44, 70, [1, 3, 5, 13, 15, 17, 39, 43, 51, 65, 85], [129, 195, 215, 221, 255, 559, 645, 663, 731, 1105, 1677, 2193, 2795, 3315, 3655, 8385, 9503, 10965, 28509, 47515], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39], [], [1, 3, 5, 13, 15, 17, 39, 43, 51, 65, 85]⟩,
  ⟨13, 17, 47, 25, 44, 74, [1, 3, 5, 13, 15, 17, 39, 47, 51, 65, 85], [141, 195, 221, 235, 255, 611, 663, 705, 799, 1105, 1833, 2397, 3055, 3315, 3995, 9165, 10387, 11985, 31161, 51935], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39], [], [1, 3, 5, 13, 15, 17, 39, 47, 51, 65, 85]⟩,
  ⟨13, 17, 53, 25, 44, 80, [1, 3, 5, 13, 15, 17, 39, 51, 53, 65, 85, 159], [195, 221, 255, 265, 663, 689, 795, 901, 1105, 2067, 2703, 3315, 3445, 4505, 10335, 11713, 13515, 35139, 58565], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39], [], [1, 3, 5, 13, 15, 17, 39, 51, 53, 65, 85]⟩,
  ⟨13, 17, 59, 25, 44, 86, [1, 3, 5, 13, 15, 17, 39, 51, 59, 65, 85, 177], [195, 221, 255, 295, 663, 767, 885, 1003, 1105, 2301, 3009, 3315, 3835, 5015, 11505, 13039, 15045, 39117, 65195], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39, 51], [], [1, 3, 5, 13, 15, 17, 39, 51, 59, 65, 85]⟩,
  ⟨13, 17, 61, 25, 44, 88, [1, 3, 5, 13, 15, 17, 39, 51, 61, 65, 85, 183], [195, 221, 255, 305, 663, 793, 915, 1037, 1105, 2379, 3111, 3315, 3965, 5185, 11895, 13481, 15555, 40443, 67405], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39], [], [1, 3, 5, 13, 15, 17, 39, 51, 61, 65, 85]⟩,
  ⟨13, 17, 67, 25, 44, 94, [1, 3, 5, 13, 15, 17, 39, 51, 65, 67, 85, 195], [201, 221, 255, 335, 663, 871, 1005, 1105, 1139, 2613, 3315, 3417, 4355, 5695, 13065, 14807, 17085, 44421, 74035], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39, 51], [], [1, 3, 5, 13, 15, 17, 39, 51, 65, 67, 85]⟩,
  ⟨13, 17, 71, 25, 44, 98, [1, 3, 5, 13, 15, 17, 39, 51, 65, 71, 85, 195], [213, 221, 255, 355, 663, 923, 1065, 1105, 1207, 2769, 3315, 3621, 4615, 6035, 13845, 15691, 18105, 47073, 78455], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39, 51], [], [1, 3, 5, 13, 15, 17, 39, 51, 65, 71, 85]⟩,
  ⟨13, 17, 73, 25, 44, 100, [1, 3, 5, 13, 15, 17, 39, 51, 65, 73, 85, 195], [219, 221, 255, 365, 663, 949, 1095, 1105, 1241, 2847, 3315, 3723, 4745, 6205, 14235, 16133, 18615, 48399, 80665], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39, 51], [], [1, 3, 5, 13, 15, 17, 39, 51, 65, 73, 85]⟩,
  ⟨13, 17, 79, 25, 44, 106, [1, 3, 5, 13, 15, 17, 39, 51, 65, 79, 85, 195], [221, 237, 255, 395, 663, 1027, 1105, 1185, 1343, 3081, 3315, 4029, 5135, 6715, 15405, 17459, 20145, 52377, 87295], [1, 3, 5, 15, 17], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 17, 39, 51], [], [1, 3, 5, 13, 15, 17, 39, 51, 65, 79, 85]⟩,
  ⟨13, 23, 29, 38, 48, 54, [1, 3, 5, 13, 15, 23, 29, 39, 65, 69, 87], [115, 145, 195, 299, 345, 377, 435, 667, 897, 1131, 1495, 1885, 2001, 3335, 4485, 5655, 8671, 10005, 26013, 43355], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 29], [1, 3, 5, 13, 15, 23], [], [1, 3, 5, 13, 15, 23, 29, 39, 65, 69, 87]⟩,
  ⟨13, 23, 31, 38, 53, 61, [1, 3, 5, 13, 15, 23, 31, 39, 65, 69, 93], [115, 155, 195, 299, 345, 403, 465, 713, 897, 1209, 1495, 2015, 2139, 3565, 4485, 6045, 9269, 10695, 27807, 46345], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 31], [1, 3, 5, 13, 15, 23, 39], [30], [1, 3, 5, 13, 15, 23, 31, 39, 65, 69, 93]⟩,
  ⟨13, 23, 37, 38, 71, 86, [1, 3, 5, 13, 15, 23, 37, 39, 65, 69, 111], [115, 185, 195, 299, 345, 481, 555, 851, 897, 1443, 1495, 2405, 2553, 4255, 4485, 7215, 11063, 12765, 33189, 55315], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 37], [1, 3, 5, 13, 15, 23, 39], [30], [1, 3, 5, 13, 15, 23, 37, 39, 65, 69]⟩,
  ⟨13, 23, 41, 38, 58, 76, [1, 3, 5, 13, 15, 23, 39, 41, 65, 69, 115], [123, 195, 205, 299, 345, 533, 615, 897, 943, 1495, 1599, 2665, 2829, 4485, 4715, 7995, 12259, 14145, 36777, 61295], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 23, 39], [30], [1, 3, 5, 13, 15, 23, 39, 41, 65, 69]⟩,
  ⟨13, 23, 43, 38, 58, 93, [1, 3, 5, 13, 15, 23, 39, 43, 65, 69, 115], [129, 195, 215, 299, 345, 559, 645, 897, 989, 1495, 1677, 2795, 2967, 4485, 4945, 8385, 12857, 14835, 38571, 64285], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 23, 39], [30], [1, 3, 5, 13, 15, 23, 39, 43, 65, 69]⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def casesH3_ok0_pl : PLift (casesH3_c0.all (checkBase3 100 4 36000000 10) = true) := ⟨by decide +kernel⟩
theorem casesH3_ok0 : casesH3_c0.all (checkBase3 100 4 36000000 10) = true := casesH3_ok0_pl.down

private def casesH3_c1 : List Base3Case := [
  ⟨13, 23, 47, 38, 58, 96, [1, 3, 5, 13, 15, 23, 39, 47, 65, 69, 115], [141, 195, 235, 299, 345, 611, 705, 897, 1081, 1495, 1833, 3055, 3243, 4485, 5405, 9165, 14053, 16215, 42159, 70265], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 23, 39], [30], [1, 3, 5, 13, 15, 23, 39, 47, 65, 69]⟩,
  ⟨13, 23, 53, 38, 58, 117, [1, 3, 5, 13, 15, 23, 39, 53, 65, 69, 115], [159, 195, 265, 299, 345, 689, 795, 897, 1219, 1495, 2067, 3445, 3657, 4485, 6095, 10335, 15847, 18285, 47541, 79235], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 23, 39, 65], [30], [1, 3, 5, 13, 15, 23, 39, 53, 65, 69]⟩,
  ⟨13, 23, 59, 38, 58, 109, [1, 3, 5, 13, 15, 23, 39, 59, 65, 69, 115], [177, 195, 295, 299, 345, 767, 885, 897, 1357, 1495, 2301, 3835, 4071, 4485, 6785, 11505, 17641, 20355, 52923, 88205], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 23, 39, 65], [30], [1, 3, 5, 13, 15, 23, 39, 59, 65, 69]⟩,
  ⟨13, 23, 61, 38, 58, 111, [1, 3, 5, 13, 15, 23, 39, 61, 65, 69, 115], [183, 195, 299, 305, 345, 793, 897, 915, 1403, 1495, 2379, 3965, 4209, 4485, 7015, 11895, 18239, 21045, 54717, 91195], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 23, 39, 65], [30], [1, 3, 5, 13, 15, 23, 39, 61, 65, 69]⟩,
  ⟨13, 23, 67, 38, 58, 131, [1, 3, 5, 13, 15, 23, 39, 65, 67, 69, 115], [195, 201, 299, 335, 345, 871, 897, 1005, 1495, 1541, 2613, 4355, 4485, 4623, 7705, 13065, 20033, 23115, 60099, 100165], [1, 3, 5, 15, 23], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 23, 39, 65], [30], [1, 3, 5, 13, 15, 23, 39, 65, 67, 69]⟩,
  ⟨13, 29, 31, 38, 70, 72, [1, 3, 5, 13, 15, 29, 31, 39, 65, 87, 93], [145, 155, 195, 377, 403, 435, 465, 899, 1131, 1209, 1885, 2015, 2697, 4495, 5655, 6045, 11687, 13485, 35061, 58435], [1, 3, 5, 15, 29], [1, 3, 5, 13, 15, 31, 39], [1, 3, 5, 13, 15, 29, 39], [], [1, 3, 5, 13, 15, 29, 31, 39, 65, 87, 93]⟩,
  ⟨13, 29, 37, 38, 68, 101, [1, 3, 5, 13, 15, 29, 37, 39, 65, 87, 111], [145, 185, 195, 377, 435, 481, 555, 1073, 1131, 1443, 1885, 2405, 3219, 5365, 5655, 7215, 13949, 16095, 41847, 69745], [1, 3, 5, 15, 29], [1, 3, 5, 13, 15, 37], [1, 3, 5, 13, 15, 29, 39], [], [1, 3, 5, 13, 15, 29, 37, 39, 65, 87]⟩,
  ⟨13, 29, 41, 38, 70, 68, [1, 3, 5, 13, 15, 29, 39, 41, 65, 87, 123], [145, 195, 205, 377, 435, 533, 615, 1131, 1189, 1599, 1885, 2665, 3567, 5655, 5945, 7995, 15457, 17835, 46371, 77285], [1, 3, 5, 15, 29], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 29, 39], [], [1, 3, 5, 13, 15, 29, 39, 41, 65, 87]⟩,
  ⟨13, 29, 43, 38, 70, 84, [1, 3, 5, 13, 15, 29, 39, 43, 65, 87, 129], [145, 195, 215, 377, 435, 559, 645, 1131, 1247, 1677, 1885, 2795, 3741, 5655, 6235, 8385, 16211, 18705, 48633, 81055], [1, 3, 5, 15, 29], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 29, 39], [], [1, 3, 5, 13, 15, 29, 39, 43, 65, 87]⟩,
  ⟨13, 29, 47, 38, 70, 88, [1, 3, 5, 13, 15, 29, 39, 47, 65, 87, 141], [145, 195, 235, 377, 435, 611, 705, 1131, 1363, 1833, 1885, 3055, 4089, 5655, 6815, 9165, 17719, 20445, 53157, 88595], [1, 3, 5, 15, 29], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 29, 39], [], [1, 3, 5, 13, 15, 29, 39, 47, 65, 87]⟩,
  ⟨13, 29, 53, 38, 70, 117, [1, 3, 5, 13, 15, 29, 39, 53, 65, 87, 145], [159, 195, 265, 377, 435, 689, 795, 1131, 1537, 1885, 2067, 3445, 4611, 5655, 7685, 10335, 19981, 23055, 59943, 99905], [1, 3, 5, 15, 29], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 29, 39, 65], [], [1, 3, 5, 13, 15, 29, 39, 53, 65, 87]⟩,
  ⟨13, 29, 59, 38, 70, 100, [1, 3, 5, 13, 15, 29, 39, 59, 65, 87, 145], [177, 195, 295, 377, 435, 767, 885, 1131, 1711, 1885, 2301, 3835, 5133, 5655, 8555, 11505, 22243, 25665, 66729, 111215], [1, 3, 5, 15, 29], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 29, 39], [], [1, 3, 5, 13, 15, 29, 39, 59, 65, 87]⟩,
  ⟨13, 29, 61, 38, 70, 102, [1, 3, 5, 13, 15, 29, 39, 61, 65, 87, 145], [183, 195, 305, 377, 435, 793, 915, 1131, 1769, 1885, 2379, 3965, 5307, 5655, 8845, 11895, 22997, 26535, 68991, 114985], [1, 3, 5, 15, 29], [1, 3, 5, 13, 15, 39], [1, 3, 5, 13, 15, 29, 39], [], [1, 3, 5, 13, 15, 29, 39, 61, 65, 87]⟩,
  ⟨13, 31, 37, 51, 61, 67, [1, 3, 5, 13, 15, 31, 37, 39, 65, 93, 111], [155, 185, 195, 403, 465, 481, 555, 1147, 1209, 1443, 2015, 2405, 3441, 5735, 6045, 7215, 14911, 17205, 44733, 74555], [1, 3, 5, 15, 31], [1, 3, 5, 13, 15, 37], [1, 3, 5, 13, 15, 31], [30], [1, 3, 5, 13, 15, 31, 37, 39, 65, 93]⟩,
  ⟨13, 31, 41, 51, 69, 107, [1, 3, 5, 13, 15, 31, 39, 41, 65, 93, 123], [155, 195, 205, 403, 465, 533, 615, 1209, 1271, 1599, 2015, 2665, 3813, 6045, 6355, 7995, 16523, 19065, 49569, 82615], [1, 3, 5, 15, 31], [1, 3, 5, 13, 15, 39, 41], [1, 3, 5, 13, 15, 31, 39], [30], [1, 3, 5, 13, 15, 31, 39, 41, 65, 93]⟩,
  ⟨13, 31, 43, 51, 100, 84, [1, 3, 5, 13, 15, 31, 39, 43, 65, 93, 129], [155, 195, 215, 403, 465, 559, 645, 1209, 1333, 1677, 2015, 2795, 3999, 6045, 6665, 8385, 17329, 19995, 51987, 86645], [1, 3, 5, 15, 31], [1, 3, 5, 13, 15, 39, 43], [1, 3, 5, 13, 15, 31, 39, 65], [30], [1, 3, 5, 13, 15, 31, 39, 43, 65, 93]⟩,
  ⟨13, 31, 47, 51, 72, 124, [1, 3, 5, 13, 15, 31, 39, 47, 65, 93, 141], [155, 195, 235, 403, 465, 611, 705, 1209, 1457, 1833, 2015, 3055, 4371, 6045, 7285, 9165, 18941, 21855, 56823, 94705], [1, 3, 5, 15, 31], [1, 3, 5, 13, 15, 39, 47], [1, 3, 5, 13, 15, 31, 39, 65], [30], [1, 3, 5, 13, 15, 31, 39, 47, 65, 93]⟩,
  ⟨13, 31, 53, 51, 72, 94, [1, 3, 5, 13, 15, 31, 39, 53, 65, 93, 155], [159, 195, 265, 403, 465, 689, 795, 1209, 1643, 2015, 2067, 3445, 4929, 6045, 8215, 10335, 21359, 24645, 64077, 106795], [1, 3, 5, 15, 31], [1, 3, 5, 13, 15, 39, 53], [1, 3, 5, 13, 15, 31, 39, 65], [30], [1, 3, 5, 13, 15, 31, 39, 53, 65, 93]⟩,
  ⟨13, 31, 59, 51, 131, 100, [1, 3, 5, 13, 15, 31, 39, 59, 65, 93, 155], [177, 195, 295, 403, 465, 767, 885, 1209, 1829, 2015, 2301, 3835, 5487, 6045, 9145, 11505, 23777, 27435, 71331, 118885], [1, 3, 5, 15, 31], [1, 3, 5, 13, 15, 39, 59], [1, 3, 5, 13, 15, 31, 39, 65], [30], [1, 3, 5, 13, 15, 31, 39, 59, 65, 93]⟩,
  ⟨13, 31, 61, 51, 72, 102, [1, 3, 5, 13, 15, 31, 39, 61, 65, 93, 155], [183, 195, 305, 403, 465, 793, 915, 1209, 1891, 2015, 2379, 3965, 5673, 6045, 9455, 11895, 24583, 28365, 73749, 122915], [1, 3, 5, 15, 31], [1, 3, 5, 13, 15, 39, 61], [1, 3, 5, 13, 15, 31, 39], [30], [1, 3, 5, 13, 15, 31, 39, 61, 65, 93]⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def casesH3_ok1_pl : PLift (casesH3_c1.all (checkBase3 100 4 36000000 10) = true) := ⟨by decide +kernel⟩
theorem casesH3_ok1 : casesH3_c1.all (checkBase3 100 4 36000000 10) = true := casesH3_ok1_pl.down

private def casesH3_c2 : List Base3Case := [
  ⟨13, 37, 41, 38, 72, 76, [1, 3, 5, 13, 15, 37, 39, 41, 65, 111], [123, 185, 195, 205, 481, 533, 555, 615, 1443, 1517, 1599, 2405, 2665, 4551, 7215, 7585, 7995, 19721, 22755, 59163, 98605], [1, 3, 5, 15, 37], [1, 3, 5, 13, 15, 39, 41], [1, 3, 5, 13, 15, 37, 39], [30], [1, 3, 5, 13, 15, 37, 39, 41, 65]⟩,
  ⟨13, 37, 43, 38, 72, 78, [1, 3, 5, 13, 15, 37, 39, 43, 65, 111], [129, 185, 195, 215, 481, 555, 559, 645, 1443, 1591, 1677, 2405, 2795, 4773, 7215, 7955, 8385, 20683, 23865, 62049, 103415], [1, 3, 5, 15, 37], [1, 3, 5, 13, 15, 39, 43], [1, 3, 5, 13, 15, 37, 39, 65], [30], [1, 3, 5, 13, 15, 37, 39, 43, 65]⟩,
  ⟨13, 37, 47, 38, 86, 96, [1, 3, 5, 13, 15, 37, 39, 47, 65, 111, 141], [185, 195, 235, 481, 555, 611, 705, 1443, 1739, 1833, 2405, 3055, 5217, 7215, 8695, 9165, 22607, 26085, 67821, 113035], [1, 3, 5, 15, 37], [1, 3, 5, 13, 15, 39, 47], [1, 3, 5, 13, 15, 37, 39], [30], [1, 3, 5, 13, 15, 37, 39, 47, 65]⟩,
  ⟨13, 37, 53, 38, 101, 117, [1, 3, 5, 13, 15, 37, 39, 53, 65, 111, 159], [185, 195, 265, 481, 555, 689, 795, 1443, 1961, 2067, 2405, 3445, 5883, 7215, 9805, 10335, 25493, 29415, 76479, 127465], [1, 3, 5, 15, 37], [1, 3, 5, 13, 15, 39, 53], [1, 3, 5, 13, 15, 37, 39, 65], [30], [1, 3, 5, 13, 15, 37, 39, 53, 65]⟩,
  ⟨13, 37, 59, 38, 86, 108, [1, 3, 5, 13, 15, 37, 39, 59, 65, 111, 177], [185, 195, 295, 481, 555, 767, 885, 1443, 2183, 2301, 2405, 3835, 6549, 7215, 10915, 11505, 28379, 32745, 85137, 141895], [1, 3, 5, 15, 37], [1, 3, 5, 13, 15, 39, 59, 65], [1, 3, 5, 13, 15, 37, 39, 65], [30], [1, 3, 5, 13, 15, 37, 39, 59, 65]⟩,
  ⟨13, 37, 61, 38, 123, 110, [1, 3, 5, 13, 15, 37, 39, 61, 65, 111, 183], [185, 195, 305, 481, 555, 793, 915, 1443, 2257, 2379, 2405, 3965, 6771, 7215, 11285, 11895, 29341, 33855, 88023, 146705], [1, 3, 5, 15, 37], [1, 3, 5, 13, 15, 39, 61], [1, 3, 5, 13, 15, 37, 39, 65], [30], [1, 3, 5, 13, 15, 37, 39, 61, 65]⟩,
  ⟨13, 41, 43, 64, 79, 81, [1, 3, 5, 13, 15, 39, 41, 43, 65, 123], [129, 195, 205, 215, 533, 559, 615, 645, 1599, 1677, 1763, 2665, 2795, 5289, 7995, 8385, 8815, 22919, 26445, 68757, 114595], [1, 3, 5, 15, 41], [1, 3, 5, 13, 15, 39, 43], [1, 3, 5, 13, 15, 39, 41], [30], [1, 3, 5, 13, 15, 39, 41, 43, 65]⟩,
  ⟨13, 41, 47, 64, 79, 85, [1, 3, 5, 13, 15, 39, 41, 47, 65, 123], [141, 195, 205, 235, 533, 611, 615, 705, 1599, 1833, 1927, 2665, 3055, 5781, 7995, 9165, 9635, 25051, 28905, 75153, 125255], [1, 3, 5, 15, 41], [1, 3, 5, 13, 15, 39, 47], [1, 3, 5, 13, 15, 39, 41, 65], [30], [1, 3, 5, 13, 15, 39, 41, 47, 65]⟩,
  ⟨13, 41, 53, 64, 120, 144, [1, 3, 5, 13, 15, 39, 41, 53, 65, 123], [159, 195, 205, 265, 533, 615, 689, 795, 1599, 2067, 2173, 2665, 3445, 6519, 7995, 10335, 10865, 28249, 32595, 84747, 141245], [1, 3, 5, 15, 41], [1, 3, 5, 13, 15, 39, 53], [1, 3, 5, 13, 15, 39, 41, 65, 123], [30], [1, 3, 5, 13, 15, 39, 41, 53, 65]⟩,
  ⟨13, 41, 59, 64, 107, 110, [1, 3, 5, 13, 15, 39, 41, 59, 65, 123, 177], [195, 205, 295, 533, 615, 767, 885, 1599, 2301, 2419, 2665, 3835, 7257, 7995, 11505, 12095, 31447, 36285, 94341, 157235], [1, 3, 5, 15, 41], [1, 3, 5, 13, 15, 39, 59], [1, 3, 5, 13, 15, 39, 41, 65], [30], [1, 3, 5, 13, 15, 39, 41, 59, 65]⟩,
  ⟨13, 43, 47, 51, 84, 88, [1, 3, 5, 13, 15, 39, 43, 47, 65, 129], [141, 195, 215, 235, 559, 611, 645, 705, 1677, 1833, 2021, 2795, 3055, 6063, 8385, 9165, 10105, 26273, 30315, 78819, 131365], [1, 3, 5, 15, 43], [1, 3, 5, 13, 15, 39, 47], [1, 3, 5, 13, 15, 39, 43], [30], [1, 3, 5, 13, 15, 39, 43, 47, 65]⟩,
  ⟨13, 43, 53, 51, 121, 103, [1, 3, 5, 13, 15, 39, 43, 53, 65, 129], [159, 195, 215, 265, 559, 645, 689, 795, 1677, 2067, 2279, 2795, 3445, 6837, 8385, 10335, 11395, 29627, 34185, 88881, 148135], [1, 3, 5, 15, 43], [1, 3, 5, 13, 15, 39, 53], [1, 3, 5, 13, 15, 39, 43, 65], [30], [1, 3, 5, 13, 15, 39, 43, 53, 65]⟩,
  ⟨13, 43, 59, 51, 127, 109, [1, 3, 5, 13, 15, 39, 43, 59, 65, 129, 177], [195, 215, 295, 559, 645, 767, 885, 1677, 2301, 2537, 2795, 3835, 7611, 8385, 11505, 12685, 32981, 38055, 98943, 164905], [1, 3, 5, 15, 43], [1, 3, 5, 13, 15, 39, 59], [1, 3, 5, 13, 15, 39, 43, 65], [30], [1, 3, 5, 13, 15, 39, 43, 59, 65]⟩,
  ⟨13, 47, 53, 51, 96, 102, [1, 3, 5, 13, 15, 39, 47, 53, 65, 141], [159, 195, 235, 265, 611, 689, 705, 795, 1833, 2067, 2491, 3055, 3445, 7473, 9165, 10335, 12455, 32383, 37365, 97149, 161915], [1, 3, 5, 15, 47], [1, 3, 5, 13, 15, 39, 53, 65], [1, 3, 5, 13, 15, 39, 47, 65], [30], [1, 3, 5, 13, 15, 39, 47, 53, 65]⟩,
  ⟨13, 47, 59, 51, 132, 108, [1, 3, 5, 13, 15, 39, 47, 59, 65, 141], [177, 195, 235, 295, 611, 705, 767, 885, 1833, 2301, 2773, 3055, 3835, 8319, 9165, 11505, 13865, 36049, 41595, 108147, 180245], [1, 3, 5, 15, 47], [1, 3, 5, 13, 15, 39, 59], [1, 3, 5, 13, 15, 39, 47, 65], [30], [1, 3, 5, 13, 15, 39, 47, 59, 65]⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def casesH3_ok2_pl : PLift (casesH3_c2.all (checkBase3 100 4 36000000 10) = true) := ⟨by decide +kernel⟩
theorem casesH3_ok2 : casesH3_c2.all (checkBase3 100 4 36000000 10) = true := casesH3_ok2_pl.down

private def casesH3 : List Base3Case := casesH3_c0 ++ casesH3_c1 ++ casesH3_c2

private theorem casesH3_ok : casesH3.all (checkBase3 100 4 36000000 10) = true := by

  unfold casesH3

  simp only [List.all_append, Bool.and_eq_true]

  exact ⟨⟨casesH3_ok0, casesH3_ok1⟩, casesH3_ok2⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pmin_h3_len_pl : PLift (1000000000000000000000 ≤ 15 * 13 * 17 * 19 * pMin 21 11) := ⟨by decide +kernel⟩
theorem pmin_h3_len : 1000000000000000000000 ≤ 15 * 13 * 17 * 19 * pMin 21 11 := pmin_h3_len_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def no_p4_ge53_pl : PLift (possible2 5 4 66666666666666666666 12 13 53 55 = false) := ⟨by decide +kernel⟩
theorem no_p4_ge53 : possible2 5 4 66666666666666666666 12 13 53 55 = false := no_p4_ge53_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def no_p5_ge83_pl : PLift (possible3 5 4 66666666666666666666 11 13 17 83 85 = false) := ⟨by decide +kernel⟩
theorem no_p5_ge83 : possible3 5 4 66666666666666666666 11 13 17 83 85 = false := no_p5_ge83_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cand_h3_ok_pl : PLift (((List.range 53).all fun p => !(decide (17 ≤ p ∧ (p = 17 ∨ p ≠ 19)) && isPrimeSmall p) || (List.range 83).all fun r => !(decide (p + 2 ≤ r) && isPrimeSmall r && possible3 5 4 66666666666666666666 11 13 p r (r + 2)) || (casesH3.map (fun c => (c.p4, c.p5))).contains (p, r)) = true) := ⟨by decide +kernel⟩
theorem cand_h3_ok : ((List.range 53).all fun p => !(decide (17 ≤ p ∧ (p = 17 ∨ p ≠ 19)) && isPrimeSmall p) || (List.range 83).all fun r => !(decide (p + 2 ≤ r) && isPrimeSmall r && possible3 5 4 66666666666666666666 11 13 p r (r + 2)) || (casesH3.map (fun c => (c.p4, c.p5))).contains (p, r)) = true := cand_h3_ok_pl.down

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 139035 258048) 2 33 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 139035 258048) 2 33 = true := w15_13_23_31_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_5_pl : PLift (testOdd (walk15Step 30 8 0 5144295 9805824) 1 39 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_5 : testOdd (walk15Step 30 8 0 5144295 9805824) 1 39 = true := w15_13_23_31_30_h_3_wo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_9_pl : PLift (testOdd (walk15Step 30 7 0 210916095 411844608) 29 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_9 : testOdd (walk15Step 30 7 0 210916095 411844608) 29 43 = true := w15_13_23_31_30_h_3_wo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_10_pl : PLift (testOdd (walk15Step 30 7 0 210916095 411844608) 57 101 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_10 : testOdd (walk15Step 30 7 0 210916095 411844608) 57 101 = true := w15_13_23_31_30_h_3_wo_10_pl.down
private theorem w15_13_23_31_30_h_3_wc_11 : testOdd (walk15Step 30 7 0 210916095 411844608) 86 43 = true :=
  testOdd_split_eq (a := 29) (b := 57) rfl rfl w15_13_23_31_30_h_3_wo_9 w15_13_23_31_30_h_3_wo_10
private theorem w15_13_23_31_30_h_3_ph_8 : walk15 30 8 0 43 210916095 411844608 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_3_wc_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_pt_12_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 8 (0 - 1) (41 + 2)) 29 210916095 411844608 9805824 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_pt_12 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 8 (0 - 1) (41 + 2)) 29 210916095 411844608 9805824 = true := w15_13_23_31_30_h_3_pt_12_pl.down
private theorem w15_13_23_31_30_h_3_wp41_7 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 8 (0 - 1) (41 + 2)) 30 5144295 9805824 9805824 = true :=
  powLoop_split_eq (k := 29) (m1 := 210916095) (s1 := 411844608) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_3_ph_8) w15_13_23_31_30_h_3_pt_12
private theorem w15_13_23_31_30_h_3_wo_6 : testOdd (walk15Step 30 8 0 5144295 9805824) 1 41 = true := testOdd_one (or_right_true w15_13_23_31_30_h_3_wp41_7)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_16_pl : PLift (testOdd (walk15Step 30 7 0 221204685 431456256) 61 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_16 : testOdd (walk15Step 30 7 0 221204685 431456256) 61 45 = true := w15_13_23_31_30_h_3_wo_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_17_pl : PLift (testOdd (walk15Step 30 7 0 221204685 431456256) 19 167 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_17 : testOdd (walk15Step 30 7 0 221204685 431456256) 19 167 = true := w15_13_23_31_30_h_3_wo_17_pl.down
private theorem w15_13_23_31_30_h_3_wc_18 : testOdd (walk15Step 30 7 0 221204685 431456256) 80 45 = true :=
  testOdd_split_eq (a := 61) (b := 19) rfl rfl w15_13_23_31_30_h_3_wo_16 w15_13_23_31_30_h_3_wo_17
private theorem w15_13_23_31_30_h_3_ph_15 : walk15 30 8 0 45 221204685 431456256 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_3_wc_18
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_pt_19_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 8 (0 - 1) (43 + 2)) 29 221204685 431456256 9805824 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_pt_19 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 8 (0 - 1) (43 + 2)) 29 221204685 431456256 9805824 = true := w15_13_23_31_30_h_3_pt_19_pl.down
private theorem w15_13_23_31_30_h_3_wp43_14 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 8 (0 - 1) (43 + 2)) 30 5144295 9805824 9805824 = true :=
  powLoop_split_eq (k := 29) (m1 := 221204685) (s1 := 431456256) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_3_ph_15) w15_13_23_31_30_h_3_pt_19
private theorem w15_13_23_31_30_h_3_wo_13 : testOdd (walk15Step 30 8 0 5144295 9805824) 1 43 = true := testOdd_one (or_right_true w15_13_23_31_30_h_3_wp43_14)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_20_pl : PLift (testOdd (walk15Step 30 8 0 5144295 9805824) 4 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_20 : testOdd (walk15Step 30 8 0 5144295 9805824) 4 45 = true := w15_13_23_31_30_h_3_wo_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_21_pl : PLift (testOdd (walk15Step 30 8 0 5144295 9805824) 3 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_21 : testOdd (walk15Step 30 8 0 5144295 9805824) 3 53 = true := w15_13_23_31_30_h_3_wo_21_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_22_pl : PLift (testOdd (walk15Step 30 8 0 5144295 9805824) 10 59 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_22 : testOdd (walk15Step 30 8 0 5144295 9805824) 10 59 = true := w15_13_23_31_30_h_3_wo_22_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_23_pl : PLift (testOdd (walk15Step 30 8 0 5144295 9805824) 27 79 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_23 : testOdd (walk15Step 30 8 0 5144295 9805824) 27 79 = true := w15_13_23_31_30_h_3_wo_23_pl.down
private theorem w15_13_23_31_30_h_3_wc_24 : testOdd (walk15Step 30 8 0 5144295 9805824) 2 39 = true :=
  testOdd_split_eq (a := 1) (b := 1) rfl rfl w15_13_23_31_30_h_3_wo_5 w15_13_23_31_30_h_3_wo_6
private theorem w15_13_23_31_30_h_3_wc_25 : testOdd (walk15Step 30 8 0 5144295 9805824) 3 39 = true :=
  testOdd_split_eq (a := 2) (b := 1) rfl rfl w15_13_23_31_30_h_3_wc_24 w15_13_23_31_30_h_3_wo_13
private theorem w15_13_23_31_30_h_3_wc_26 : testOdd (walk15Step 30 8 0 5144295 9805824) 7 39 = true :=
  testOdd_split_eq (a := 3) (b := 4) rfl rfl w15_13_23_31_30_h_3_wc_25 w15_13_23_31_30_h_3_wo_20
private theorem w15_13_23_31_30_h_3_wc_27 : testOdd (walk15Step 30 8 0 5144295 9805824) 10 39 = true :=
  testOdd_split_eq (a := 7) (b := 3) rfl rfl w15_13_23_31_30_h_3_wc_26 w15_13_23_31_30_h_3_wo_21
private theorem w15_13_23_31_30_h_3_wc_28 : testOdd (walk15Step 30 8 0 5144295 9805824) 20 39 = true :=
  testOdd_split_eq (a := 10) (b := 10) rfl rfl w15_13_23_31_30_h_3_wc_27 w15_13_23_31_30_h_3_wo_22
private theorem w15_13_23_31_30_h_3_wc_29 : testOdd (walk15Step 30 8 0 5144295 9805824) 47 39 = true :=
  testOdd_split_eq (a := 20) (b := 27) rfl rfl w15_13_23_31_30_h_3_wc_28 w15_13_23_31_30_h_3_wo_23
private theorem w15_13_23_31_30_h_3_ph_4 : walk15 30 9 0 39 5144295 9805824 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_3_wc_29
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_pt_30_pl : PLift (powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 9 (1 - 1) (37 + 2)) 29 5144295 9805824 258048 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_pt_30 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 9 (1 - 1) (37 + 2)) 29 5144295 9805824 258048 = true := w15_13_23_31_30_h_3_pt_30_pl.down
private theorem w15_13_23_31_30_h_3_wp37_3 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 9 (1 - 1) (37 + 2)) 30 139035 258048 258048 = true :=
  powLoop_split_eq (k := 29) (m1 := 5144295) (s1 := 9805824) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_3_ph_4) w15_13_23_31_30_h_3_pt_30
private theorem w15_13_23_31_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 139035 258048) 1 37 = true := testOdd_one (or_right_true w15_13_23_31_30_h_3_wp37_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_31_pl : PLift (testOdd (walk15Step 30 9 1 139035 258048) 1 39 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_31 : testOdd (walk15Step 30 9 1 139035 258048) 1 39 = true := w15_13_23_31_30_h_3_wo_31_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_35_pl : PLift (testOdd (walk15Step 30 8 0 5700435 10838016) 2 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_35 : testOdd (walk15Step 30 8 0 5700435 10838016) 2 43 = true := w15_13_23_31_30_h_3_wo_35_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_36_pl : PLift (testOdd (walk15Step 30 8 0 5700435 10838016) 3 47 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_36 : testOdd (walk15Step 30 8 0 5700435 10838016) 3 47 = true := w15_13_23_31_30_h_3_wo_36_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_37_pl : PLift (testOdd (walk15Step 30 8 0 5700435 10838016) 7 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_37 : testOdd (walk15Step 30 8 0 5700435 10838016) 7 53 = true := w15_13_23_31_30_h_3_wo_37_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_38_pl : PLift (testOdd (walk15Step 30 8 0 5700435 10838016) 18 67 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_38 : testOdd (walk15Step 30 8 0 5700435 10838016) 18 67 = true := w15_13_23_31_30_h_3_wo_38_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_39_pl : PLift (testOdd (walk15Step 30 8 0 5700435 10838016) 12 103 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_39 : testOdd (walk15Step 30 8 0 5700435 10838016) 12 103 = true := w15_13_23_31_30_h_3_wo_39_pl.down
private theorem w15_13_23_31_30_h_3_wc_40 : testOdd (walk15Step 30 8 0 5700435 10838016) 5 43 = true :=
  testOdd_split_eq (a := 2) (b := 3) rfl rfl w15_13_23_31_30_h_3_wo_35 w15_13_23_31_30_h_3_wo_36
private theorem w15_13_23_31_30_h_3_wc_41 : testOdd (walk15Step 30 8 0 5700435 10838016) 12 43 = true :=
  testOdd_split_eq (a := 5) (b := 7) rfl rfl w15_13_23_31_30_h_3_wc_40 w15_13_23_31_30_h_3_wo_37
private theorem w15_13_23_31_30_h_3_wc_42 : testOdd (walk15Step 30 8 0 5700435 10838016) 30 43 = true :=
  testOdd_split_eq (a := 12) (b := 18) rfl rfl w15_13_23_31_30_h_3_wc_41 w15_13_23_31_30_h_3_wo_38
private theorem w15_13_23_31_30_h_3_wc_43 : testOdd (walk15Step 30 8 0 5700435 10838016) 42 43 = true :=
  testOdd_split_eq (a := 30) (b := 12) rfl rfl w15_13_23_31_30_h_3_wc_42 w15_13_23_31_30_h_3_wo_39
private theorem w15_13_23_31_30_h_3_ph_34 : walk15 30 9 0 43 5700435 10838016 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_3_wc_43
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_pt_44_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 9 (1 - 1) (41 + 2)) 29 5700435 10838016 258048 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_pt_44 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 9 (1 - 1) (41 + 2)) 29 5700435 10838016 258048 = true := w15_13_23_31_30_h_3_pt_44_pl.down
private theorem w15_13_23_31_30_h_3_wp41_33 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 9 (1 - 1) (41 + 2)) 30 139035 258048 258048 = true :=
  powLoop_split_eq (k := 29) (m1 := 5700435) (s1 := 10838016) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_3_ph_34) w15_13_23_31_30_h_3_pt_44
private theorem w15_13_23_31_30_h_3_wo_32 : testOdd (walk15Step 30 9 1 139035 258048) 1 41 = true := testOdd_one (or_right_true w15_13_23_31_30_h_3_wp41_33)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_48_pl : PLift (testOdd (walk15Step 30 8 0 5978505 11354112) 4 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_48 : testOdd (walk15Step 30 8 0 5978505 11354112) 4 45 = true := w15_13_23_31_30_h_3_wo_48_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_49_pl : PLift (testOdd (walk15Step 30 8 0 5978505 11354112) 7 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_49 : testOdd (walk15Step 30 8 0 5978505 11354112) 7 53 = true := w15_13_23_31_30_h_3_wo_49_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_50_pl : PLift (testOdd (walk15Step 30 8 0 5978505 11354112) 27 67 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_50 : testOdd (walk15Step 30 8 0 5978505 11354112) 27 67 = true := w15_13_23_31_30_h_3_wo_50_pl.down
private theorem w15_13_23_31_30_h_3_wc_51 : testOdd (walk15Step 30 8 0 5978505 11354112) 11 45 = true :=
  testOdd_split_eq (a := 4) (b := 7) rfl rfl w15_13_23_31_30_h_3_wo_48 w15_13_23_31_30_h_3_wo_49
private theorem w15_13_23_31_30_h_3_wc_52 : testOdd (walk15Step 30 8 0 5978505 11354112) 38 45 = true :=
  testOdd_split_eq (a := 11) (b := 27) rfl rfl w15_13_23_31_30_h_3_wc_51 w15_13_23_31_30_h_3_wo_50
private theorem w15_13_23_31_30_h_3_ph_47 : walk15 30 9 0 45 5978505 11354112 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_3_wc_52
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_pt_53_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 5978505 11354112 258048 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_pt_53 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 5978505 11354112 258048 = true := w15_13_23_31_30_h_3_pt_53_pl.down
private theorem w15_13_23_31_30_h_3_wp43_46 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 30 139035 258048 258048 = true :=
  powLoop_split_eq (k := 29) (m1 := 5978505) (s1 := 11354112) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_3_ph_47) w15_13_23_31_30_h_3_pt_53
private theorem w15_13_23_31_30_h_3_wo_45 : testOdd (walk15Step 30 9 1 139035 258048) 1 43 = true := testOdd_one (or_right_true w15_13_23_31_30_h_3_wp43_46)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_54_pl : PLift (testOdd (walk15Step 30 9 1 139035 258048) 1 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_54 : testOdd (walk15Step 30 9 1 139035 258048) 1 45 = true := w15_13_23_31_30_h_3_wo_54_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_58_pl : PLift (testOdd (walk15Step 30 8 0 6534645 12386304) 11 49 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_58 : testOdd (walk15Step 30 8 0 6534645 12386304) 11 49 = true := w15_13_23_31_30_h_3_wo_58_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_59_pl : PLift (testOdd (walk15Step 30 8 0 6534645 12386304) 25 71 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_59 : testOdd (walk15Step 30 8 0 6534645 12386304) 25 71 = true := w15_13_23_31_30_h_3_wo_59_pl.down
private theorem w15_13_23_31_30_h_3_wc_60 : testOdd (walk15Step 30 8 0 6534645 12386304) 36 49 = true :=
  testOdd_split_eq (a := 11) (b := 25) rfl rfl w15_13_23_31_30_h_3_wo_58 w15_13_23_31_30_h_3_wo_59
private theorem w15_13_23_31_30_h_3_ph_57 : walk15 30 9 0 49 6534645 12386304 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_3_wc_60
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_pt_61_pl : PLift (powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 29 6534645 12386304 258048 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_pt_61 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 29 6534645 12386304 258048 = true := w15_13_23_31_30_h_3_pt_61_pl.down
private theorem w15_13_23_31_30_h_3_wp47_56 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 30 139035 258048 258048 = true :=
  powLoop_split_eq (k := 29) (m1 := 6534645) (s1 := 12386304) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_3_ph_57) w15_13_23_31_30_h_3_pt_61
private theorem w15_13_23_31_30_h_3_wo_55 : testOdd (walk15Step 30 9 1 139035 258048) 1 47 = true := testOdd_one (or_right_true w15_13_23_31_30_h_3_wp47_56)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_62_pl : PLift (testOdd (walk15Step 30 9 1 139035 258048) 2 49 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_62 : testOdd (walk15Step 30 9 1 139035 258048) 2 49 = true := w15_13_23_31_30_h_3_wo_62_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_ph_65_pl : PLift (walk15 30 9 0 55 7368855 13934592 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_ph_65 : walk15 30 9 0 55 7368855 13934592 = true := w15_13_23_31_30_h_3_ph_65_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_pt_66_pl : PLift (powLoop 53 ((10^21 - 1) / 53 + 1) (walk15 30 9 (1 - 1) (53 + 2)) 29 7368855 13934592 258048 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_pt_66 : powLoop 53 ((10^21 - 1) / 53 + 1) (walk15 30 9 (1 - 1) (53 + 2)) 29 7368855 13934592 258048 = true := w15_13_23_31_30_h_3_pt_66_pl.down
private theorem w15_13_23_31_30_h_3_wp53_64 : powLoop 53 ((10^21 - 1) / 53 + 1) (walk15 30 9 (1 - 1) (53 + 2)) 30 139035 258048 258048 = true :=
  powLoop_split_eq (k := 29) (m1 := 7368855) (s1 := 13934592) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_3_ph_65) w15_13_23_31_30_h_3_pt_66
private theorem w15_13_23_31_30_h_3_wo_63 : testOdd (walk15Step 30 9 1 139035 258048) 1 53 = true := testOdd_one (or_right_true w15_13_23_31_30_h_3_wp53_64)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_67_pl : PLift (testOdd (walk15Step 30 9 1 139035 258048) 6 55 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_67 : testOdd (walk15Step 30 9 1 139035 258048) 6 55 = true := w15_13_23_31_30_h_3_wo_67_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_3_wo_68_pl : PLift (testOdd (walk15Step 30 9 1 139035 258048) 16 67 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_3_wo_68 : testOdd (walk15Step 30 9 1 139035 258048) 16 67 = true := w15_13_23_31_30_h_3_wo_68_pl.down
private theorem w15_13_23_31_30_h_3_wc_69 : testOdd (walk15Step 30 9 1 139035 258048) 3 33 = true :=
  testOdd_split_eq (a := 2) (b := 1) rfl rfl w15_13_23_31_30_h_3_wo_1 w15_13_23_31_30_h_3_wo_2
private theorem w15_13_23_31_30_h_3_wc_70 : testOdd (walk15Step 30 9 1 139035 258048) 4 33 = true :=
  testOdd_split_eq (a := 3) (b := 1) rfl rfl w15_13_23_31_30_h_3_wc_69 w15_13_23_31_30_h_3_wo_31
private theorem w15_13_23_31_30_h_3_wc_71 : testOdd (walk15Step 30 9 1 139035 258048) 5 33 = true :=
  testOdd_split_eq (a := 4) (b := 1) rfl rfl w15_13_23_31_30_h_3_wc_70 w15_13_23_31_30_h_3_wo_32
private theorem w15_13_23_31_30_h_3_wc_72 : testOdd (walk15Step 30 9 1 139035 258048) 6 33 = true :=
  testOdd_split_eq (a := 5) (b := 1) rfl rfl w15_13_23_31_30_h_3_wc_71 w15_13_23_31_30_h_3_wo_45
private theorem w15_13_23_31_30_h_3_wc_73 : testOdd (walk15Step 30 9 1 139035 258048) 7 33 = true :=
  testOdd_split_eq (a := 6) (b := 1) rfl rfl w15_13_23_31_30_h_3_wc_72 w15_13_23_31_30_h_3_wo_54
private theorem w15_13_23_31_30_h_3_wc_74 : testOdd (walk15Step 30 9 1 139035 258048) 8 33 = true :=
  testOdd_split_eq (a := 7) (b := 1) rfl rfl w15_13_23_31_30_h_3_wc_73 w15_13_23_31_30_h_3_wo_55
private theorem w15_13_23_31_30_h_3_wc_75 : testOdd (walk15Step 30 9 1 139035 258048) 10 33 = true :=
  testOdd_split_eq (a := 8) (b := 2) rfl rfl w15_13_23_31_30_h_3_wc_74 w15_13_23_31_30_h_3_wo_62
private theorem w15_13_23_31_30_h_3_wc_76 : testOdd (walk15Step 30 9 1 139035 258048) 11 33 = true :=
  testOdd_split_eq (a := 10) (b := 1) rfl rfl w15_13_23_31_30_h_3_wc_75 w15_13_23_31_30_h_3_wo_63
private theorem w15_13_23_31_30_h_3_wc_77 : testOdd (walk15Step 30 9 1 139035 258048) 17 33 = true :=
  testOdd_split_eq (a := 11) (b := 6) rfl rfl w15_13_23_31_30_h_3_wc_76 w15_13_23_31_30_h_3_wo_67
private theorem w15_13_23_31_30_h_3_wc_78 : testOdd (walk15Step 30 9 1 139035 258048) 33 33 = true :=
  testOdd_split_eq (a := 17) (b := 16) rfl rfl w15_13_23_31_30_h_3_wc_77 w15_13_23_31_30_h_3_wo_68
private theorem w15_13_23_31_30_h_3 : walk15 30 10 1 33 139035 258048 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_3_wc_78
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_5_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 4310085 8007552) 4 33 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_5_wo_1 : testOdd (walk15Step 30 9 1 4310085 8007552) 4 33 = true := w15_13_23_31_30_h_5_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_5_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 4310085 8007552) 3 41 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_5_wo_2 : testOdd (walk15Step 30 9 1 4310085 8007552) 3 41 = true := w15_13_23_31_30_h_5_wo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_5_wo_3_pl : PLift (testOdd (walk15Step 30 9 1 4310085 8007552) 13 47 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_5_wo_3 : testOdd (walk15Step 30 9 1 4310085 8007552) 13 47 = true := w15_13_23_31_30_h_5_wo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_5_wo_4_pl : PLift (testOdd (walk15Step 30 9 1 4310085 8007552) 16 73 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_5_wo_4 : testOdd (walk15Step 30 9 1 4310085 8007552) 16 73 = true := w15_13_23_31_30_h_5_wo_4_pl.down
private theorem w15_13_23_31_30_h_5_wc_5 : testOdd (walk15Step 30 9 1 4310085 8007552) 7 33 = true :=
  testOdd_split_eq (a := 4) (b := 3) rfl rfl w15_13_23_31_30_h_5_wo_1 w15_13_23_31_30_h_5_wo_2
private theorem w15_13_23_31_30_h_5_wc_6 : testOdd (walk15Step 30 9 1 4310085 8007552) 20 33 = true :=
  testOdd_split_eq (a := 7) (b := 13) rfl rfl w15_13_23_31_30_h_5_wc_5 w15_13_23_31_30_h_5_wo_3
private theorem w15_13_23_31_30_h_5_wc_7 : testOdd (walk15Step 30 9 1 4310085 8007552) 36 33 = true :=
  testOdd_split_eq (a := 20) (b := 16) rfl rfl w15_13_23_31_30_h_5_wc_6 w15_13_23_31_30_h_5_wo_4
private theorem w15_13_23_31_30_h_5 : walk15 30 10 1 33 4310085 8007552 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_5_wc_7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_t_6_pl : PLift (powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 28 4310085 8007552 8064 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_t_6 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 28 4310085 8007552 8064 = true := w15_13_23_31_30_t_6_pl.down
private theorem w15_13_23_31_30_t_4 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 29 139035 258048 8064 = true :=
  powLoop_split_eq (k := 28) (m1 := 4310085) (s1 := 8007552) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_5) w15_13_23_31_30_t_6
private theorem w15_13_23_31_30_h_2 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 30 4485 8064 8064 = true :=
  powLoop_split_eq (k := 29) (m1 := 139035) (s1 := 258048) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_3) w15_13_23_31_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_9_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 3197805 5945856) 4 33 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_9_wo_1 : testOdd (walk15Step 30 9 1 3197805 5945856) 4 33 = true := w15_13_23_31_30_h_9_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_9_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 3197805 5945856) 3 41 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_9_wo_2 : testOdd (walk15Step 30 9 1 3197805 5945856) 3 41 = true := w15_13_23_31_30_h_9_wo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_9_wo_3_pl : PLift (testOdd (walk15Step 30 9 1 3197805 5945856) 25 47 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_9_wo_3 : testOdd (walk15Step 30 9 1 3197805 5945856) 25 47 = true := w15_13_23_31_30_h_9_wo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_9_wo_4_pl : PLift (testOdd (walk15Step 30 9 1 3197805 5945856) 4 97 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_9_wo_4 : testOdd (walk15Step 30 9 1 3197805 5945856) 4 97 = true := w15_13_23_31_30_h_9_wo_4_pl.down
private theorem w15_13_23_31_30_h_9_wc_5 : testOdd (walk15Step 30 9 1 3197805 5945856) 7 33 = true :=
  testOdd_split_eq (a := 4) (b := 3) rfl rfl w15_13_23_31_30_h_9_wo_1 w15_13_23_31_30_h_9_wo_2
private theorem w15_13_23_31_30_h_9_wc_6 : testOdd (walk15Step 30 9 1 3197805 5945856) 32 33 = true :=
  testOdd_split_eq (a := 7) (b := 25) rfl rfl w15_13_23_31_30_h_9_wc_5 w15_13_23_31_30_h_9_wo_3
private theorem w15_13_23_31_30_h_9_wc_7 : testOdd (walk15Step 30 9 1 3197805 5945856) 36 33 = true :=
  testOdd_split_eq (a := 32) (b := 4) rfl rfl w15_13_23_31_30_h_9_wc_6 w15_13_23_31_30_h_9_wo_4
private theorem w15_13_23_31_30_h_9 : walk15 30 10 1 33 3197805 5945856 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_9_wc_7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_t_10_pl : PLift (powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 29 3197805 5945856 185808 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_t_10 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 29 3197805 5945856 185808 = true := w15_13_23_31_30_t_10_pl.down
private theorem w15_13_23_31_30_h_8 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 30 103155 185808 185808 = true :=
  powLoop_split_eq (k := 29) (m1 := 3197805) (s1 := 5945856) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_9) w15_13_23_31_30_t_10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_t_11_pl : PLift (powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 28 103155 185808 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_t_11 : powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 28 103155 185808 336 = true := w15_13_23_31_30_t_11_pl.down
private theorem w15_13_23_31_30_t_7 : powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 29 4485 8064 336 = true :=
  powLoop_split_eq (k := 28) (m1 := 103155) (s1 := 185808) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_8) w15_13_23_31_30_t_11
private theorem w15_13_23_31_30_h_1 : powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 4485) (s1 := 8064) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_2) w15_13_23_31_30_t_7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_15_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 1807455 3373056) 4 33 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_15_wo_1 : testOdd (walk15Step 30 9 1 1807455 3373056) 4 33 = true := w15_13_23_31_30_h_15_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_15_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 1807455 3373056) 1 41 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_15_wo_2 : testOdd (walk15Step 30 9 1 1807455 3373056) 1 41 = true := w15_13_23_31_30_h_15_wo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_15_wo_3_pl : PLift (testOdd (walk15Step 30 9 1 1807455 3373056) 2 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_15_wo_3 : testOdd (walk15Step 30 9 1 1807455 3373056) 2 43 = true := w15_13_23_31_30_h_15_wo_3_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_15_wo_4_pl : PLift (testOdd (walk15Step 30 9 1 1807455 3373056) 3 47 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_15_wo_4 : testOdd (walk15Step 30 9 1 1807455 3373056) 3 47 = true := w15_13_23_31_30_h_15_wo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_15_wo_5_pl : PLift (testOdd (walk15Step 30 9 1 1807455 3373056) 15 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_15_wo_5 : testOdd (walk15Step 30 9 1 1807455 3373056) 15 53 = true := w15_13_23_31_30_h_15_wo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_15_wo_6_pl : PLift (testOdd (walk15Step 30 9 1 1807455 3373056) 11 83 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_15_wo_6 : testOdd (walk15Step 30 9 1 1807455 3373056) 11 83 = true := w15_13_23_31_30_h_15_wo_6_pl.down
private theorem w15_13_23_31_30_h_15_wc_7 : testOdd (walk15Step 30 9 1 1807455 3373056) 5 33 = true :=
  testOdd_split_eq (a := 4) (b := 1) rfl rfl w15_13_23_31_30_h_15_wo_1 w15_13_23_31_30_h_15_wo_2
private theorem w15_13_23_31_30_h_15_wc_8 : testOdd (walk15Step 30 9 1 1807455 3373056) 7 33 = true :=
  testOdd_split_eq (a := 5) (b := 2) rfl rfl w15_13_23_31_30_h_15_wc_7 w15_13_23_31_30_h_15_wo_3
private theorem w15_13_23_31_30_h_15_wc_9 : testOdd (walk15Step 30 9 1 1807455 3373056) 10 33 = true :=
  testOdd_split_eq (a := 7) (b := 3) rfl rfl w15_13_23_31_30_h_15_wc_8 w15_13_23_31_30_h_15_wo_4
private theorem w15_13_23_31_30_h_15_wc_10 : testOdd (walk15Step 30 9 1 1807455 3373056) 25 33 = true :=
  testOdd_split_eq (a := 10) (b := 15) rfl rfl w15_13_23_31_30_h_15_wc_9 w15_13_23_31_30_h_15_wo_5
private theorem w15_13_23_31_30_h_15_wc_11 : testOdd (walk15Step 30 9 1 1807455 3373056) 36 33 = true :=
  testOdd_split_eq (a := 25) (b := 11) rfl rfl w15_13_23_31_30_h_15_wc_10 w15_13_23_31_30_h_15_wo_6
private theorem w15_13_23_31_30_h_15 : walk15 30 10 1 33 1807455 3373056 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_15_wc_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_t_16_pl : PLift (powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 29 1807455 3373056 105408 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_t_16 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 29 1807455 3373056 105408 = true := w15_13_23_31_30_t_16_pl.down
private theorem w15_13_23_31_30_h_14 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 30 58305 105408 105408 = true :=
  powLoop_split_eq (k := 29) (m1 := 1807455) (s1 := 3373056) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_15) w15_13_23_31_30_t_16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_18_pl : PLift (powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 30 1341015 2428776 2428776 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_18 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 30 1341015 2428776 2428776 = true := w15_13_23_31_30_h_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_t_19_pl : PLift (powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 28 1341015 2428776 4392 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_t_19 : powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 28 1341015 2428776 4392 = true := w15_13_23_31_30_t_19_pl.down
private theorem w15_13_23_31_30_t_17 : powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 29 58305 105408 4392 = true :=
  powLoop_split_eq (k := 28) (m1 := 1341015) (s1 := 2428776) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_18) w15_13_23_31_30_t_19
private theorem w15_13_23_31_30_h_13 : powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 30 2535 4392 4392 = true :=
  powLoop_split_eq (k := 29) (m1 := 58305) (s1 := 105408) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_14) w15_13_23_31_30_t_17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_23_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 23496915 43868160) 5 33 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_23_wo_1 : testOdd (walk15Step 30 9 1 23496915 43868160) 5 33 = true := w15_13_23_31_30_h_23_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_h_23_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 23496915 43868160) 27 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_h_23_wo_2 : testOdd (walk15Step 30 9 1 23496915 43868160) 27 43 = true := w15_13_23_31_30_h_23_wo_2_pl.down
private theorem w15_13_23_31_30_h_23_wc_3 : testOdd (walk15Step 30 9 1 23496915 43868160) 32 33 = true :=
  testOdd_split_eq (a := 5) (b := 27) rfl rfl w15_13_23_31_30_h_23_wo_1 w15_13_23_31_30_h_23_wo_2
private theorem w15_13_23_31_30_h_23 : walk15 30 10 1 33 23496915 43868160 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_31_30_h_23_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_t_24_pl : PLift (powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 29 23496915 43868160 1370880 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_t_24 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 29 23496915 43868160 1370880 = true := w15_13_23_31_30_t_24_pl.down
private theorem w15_13_23_31_30_h_22 : powLoop 31 ((10^21 - 1) / 31 + 1) (walk15 30 10 1 33) 30 757965 1370880 1370880 = true :=
  powLoop_split_eq (k := 29) (m1 := 23496915) (s1 := 43868160) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_23) w15_13_23_31_30_t_24
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_t_25_pl : PLift (powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 29 757965 1370880 57120 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_t_25 : powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 29 757965 1370880 57120 = true := w15_13_23_31_30_t_25_pl.down
private theorem w15_13_23_31_30_h_21 : powLoop 23 ((10^21 - 1) / 31 + 1) (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33)) 30 32955 57120 57120 = true :=
  powLoop_split_eq (k := 29) (m1 := 757965) (s1 := 1370880) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_22) w15_13_23_31_30_t_25
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_31_30_t_26_pl : PLift (powLoop 13 ((10^21 - 1) / 31 + 1) (fun m s => powers 23 ((10^21 - 1) / 31 + 1) m s (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33))) 27 32955 57120 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_31_30_t_26 : powLoop 13 ((10^21 - 1) / 31 + 1) (fun m s => powers 23 ((10^21 - 1) / 31 + 1) m s (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33))) 27 32955 57120 24 = true := w15_13_23_31_30_t_26_pl.down
private theorem w15_13_23_31_30_t_20 : powLoop 13 ((10^21 - 1) / 31 + 1) (fun m s => powers 23 ((10^21 - 1) / 31 + 1) m s (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33))) 28 2535 4392 24 = true :=
  powLoop_split_eq (k := 27) (m1 := 32955) (s1 := 57120) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_21) w15_13_23_31_30_t_26
private theorem w15_13_23_31_30_t_12 : powLoop 13 ((10^21 - 1) / 31 + 1) (fun m s => powers 23 ((10^21 - 1) / 31 + 1) m s (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33))) 29 195 336 24 = true :=
  powLoop_split_eq (k := 28) (m1 := 2535) (s1 := 4392) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_13) w15_13_23_31_30_t_20
private theorem w15_13_23_31_30 : powLoop 13 ((10^21 - 1) / 31 + 1) (fun m s => powers 23 ((10^21 - 1) / 31 + 1) m s (fun m s => powers 31 ((10^21 - 1) / 31 + 1) m s (walk15 30 10 1 33))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_23_31_30_h_1) w15_13_23_31_30_t_12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 165945 306432) 1 39 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 165945 306432) 1 39 = true := w15_13_23_37_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_5_pl : PLift (testOdd (walk15Step 30 8 0 6803745 12870144) 2 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_5 : testOdd (walk15Step 30 8 0 6803745 12870144) 2 43 = true := w15_13_23_37_30_h_3_wo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_6_pl : PLift (testOdd (walk15Step 30 8 0 6803745 12870144) 6 47 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_6 : testOdd (walk15Step 30 8 0 6803745 12870144) 6 47 = true := w15_13_23_37_30_h_3_wo_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_7_pl : PLift (testOdd (walk15Step 30 8 0 6803745 12870144) 24 59 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_7 : testOdd (walk15Step 30 8 0 6803745 12870144) 24 59 = true := w15_13_23_37_30_h_3_wo_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_8_pl : PLift (testOdd (walk15Step 30 8 0 6803745 12870144) 4 107 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_8 : testOdd (walk15Step 30 8 0 6803745 12870144) 4 107 = true := w15_13_23_37_30_h_3_wo_8_pl.down
private theorem w15_13_23_37_30_h_3_wc_9 : testOdd (walk15Step 30 8 0 6803745 12870144) 8 43 = true :=
  testOdd_split_eq (a := 2) (b := 6) rfl rfl w15_13_23_37_30_h_3_wo_5 w15_13_23_37_30_h_3_wo_6
private theorem w15_13_23_37_30_h_3_wc_10 : testOdd (walk15Step 30 8 0 6803745 12870144) 32 43 = true :=
  testOdd_split_eq (a := 8) (b := 24) rfl rfl w15_13_23_37_30_h_3_wc_9 w15_13_23_37_30_h_3_wo_7
private theorem w15_13_23_37_30_h_3_wc_11 : testOdd (walk15Step 30 8 0 6803745 12870144) 36 43 = true :=
  testOdd_split_eq (a := 32) (b := 4) rfl rfl w15_13_23_37_30_h_3_wc_10 w15_13_23_37_30_h_3_wo_8
private theorem w15_13_23_37_30_h_3_ph_4 : walk15 30 9 0 43 6803745 12870144 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_37_30_h_3_wc_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_pt_12_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 9 (1 - 1) (41 + 2)) 29 6803745 12870144 306432 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_pt_12 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 9 (1 - 1) (41 + 2)) 29 6803745 12870144 306432 = true := w15_13_23_37_30_h_3_pt_12_pl.down
private theorem w15_13_23_37_30_h_3_wp41_3 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 9 (1 - 1) (41 + 2)) 30 165945 306432 306432 = true :=
  powLoop_split_eq (k := 29) (m1 := 6803745) (s1 := 12870144) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_3_ph_4) w15_13_23_37_30_h_3_pt_12
private theorem w15_13_23_37_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 165945 306432) 1 41 = true := testOdd_one (or_right_true w15_13_23_37_30_h_3_wp41_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_16_pl : PLift (testOdd (walk15Step 30 8 0 7135635 13483008) 7 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_16 : testOdd (walk15Step 30 8 0 7135635 13483008) 7 45 = true := w15_13_23_37_30_h_3_wo_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_17_pl : PLift (testOdd (walk15Step 30 8 0 7135635 13483008) 28 59 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_17 : testOdd (walk15Step 30 8 0 7135635 13483008) 28 59 = true := w15_13_23_37_30_h_3_wo_17_pl.down
private theorem w15_13_23_37_30_h_3_wc_18 : testOdd (walk15Step 30 8 0 7135635 13483008) 35 45 = true :=
  testOdd_split_eq (a := 7) (b := 28) rfl rfl w15_13_23_37_30_h_3_wo_16 w15_13_23_37_30_h_3_wo_17
private theorem w15_13_23_37_30_h_3_ph_15 : walk15 30 9 0 45 7135635 13483008 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_37_30_h_3_wc_18
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_pt_19_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 7135635 13483008 306432 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_pt_19 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 7135635 13483008 306432 = true := w15_13_23_37_30_h_3_pt_19_pl.down
private theorem w15_13_23_37_30_h_3_wp43_14 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 30 165945 306432 306432 = true :=
  powLoop_split_eq (k := 29) (m1 := 7135635) (s1 := 13483008) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_3_ph_15) w15_13_23_37_30_h_3_pt_19
private theorem w15_13_23_37_30_h_3_wo_13 : testOdd (walk15Step 30 9 1 165945 306432) 1 43 = true := testOdd_one (or_right_true w15_13_23_37_30_h_3_wp43_14)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_20_pl : PLift (testOdd (walk15Step 30 9 1 165945 306432) 1 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_20 : testOdd (walk15Step 30 9 1 165945 306432) 1 45 = true := w15_13_23_37_30_h_3_wo_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_24_pl : PLift (testOdd (walk15Step 30 8 0 7799415 14708736) 17 49 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_24 : testOdd (walk15Step 30 8 0 7799415 14708736) 17 49 = true := w15_13_23_37_30_h_3_wo_24_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_25_pl : PLift (testOdd (walk15Step 30 8 0 7799415 14708736) 13 83 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_25 : testOdd (walk15Step 30 8 0 7799415 14708736) 13 83 = true := w15_13_23_37_30_h_3_wo_25_pl.down
private theorem w15_13_23_37_30_h_3_wc_26 : testOdd (walk15Step 30 8 0 7799415 14708736) 30 49 = true :=
  testOdd_split_eq (a := 17) (b := 13) rfl rfl w15_13_23_37_30_h_3_wo_24 w15_13_23_37_30_h_3_wo_25
private theorem w15_13_23_37_30_h_3_ph_23 : walk15 30 9 0 49 7799415 14708736 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_37_30_h_3_wc_26
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_pt_27_pl : PLift (powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 29 7799415 14708736 306432 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_pt_27 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 29 7799415 14708736 306432 = true := w15_13_23_37_30_h_3_pt_27_pl.down
private theorem w15_13_23_37_30_h_3_wp47_22 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 30 165945 306432 306432 = true :=
  powLoop_split_eq (k := 29) (m1 := 7799415) (s1 := 14708736) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_3_ph_23) w15_13_23_37_30_h_3_pt_27
private theorem w15_13_23_37_30_h_3_wo_21 : testOdd (walk15Step 30 9 1 165945 306432) 1 47 = true := testOdd_one (or_right_true w15_13_23_37_30_h_3_wp47_22)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_28_pl : PLift (testOdd (walk15Step 30 9 1 165945 306432) 5 49 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_28 : testOdd (walk15Step 30 9 1 165945 306432) 5 49 = true := w15_13_23_37_30_h_3_wo_28_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_29_pl : PLift (testOdd (walk15Step 30 9 1 165945 306432) 1 59 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_29 : testOdd (walk15Step 30 9 1 165945 306432) 1 59 = true := w15_13_23_37_30_h_3_wo_29_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_30_pl : PLift (testOdd (walk15Step 30 9 1 165945 306432) 9 61 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_30 : testOdd (walk15Step 30 9 1 165945 306432) 9 61 = true := w15_13_23_37_30_h_3_wo_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_3_wo_31_pl : PLift (testOdd (walk15Step 30 9 1 165945 306432) 10 79 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_3_wo_31 : testOdd (walk15Step 30 9 1 165945 306432) 10 79 = true := w15_13_23_37_30_h_3_wo_31_pl.down
private theorem w15_13_23_37_30_h_3_wc_32 : testOdd (walk15Step 30 9 1 165945 306432) 2 39 = true :=
  testOdd_split_eq (a := 1) (b := 1) rfl rfl w15_13_23_37_30_h_3_wo_1 w15_13_23_37_30_h_3_wo_2
private theorem w15_13_23_37_30_h_3_wc_33 : testOdd (walk15Step 30 9 1 165945 306432) 3 39 = true :=
  testOdd_split_eq (a := 2) (b := 1) rfl rfl w15_13_23_37_30_h_3_wc_32 w15_13_23_37_30_h_3_wo_13
private theorem w15_13_23_37_30_h_3_wc_34 : testOdd (walk15Step 30 9 1 165945 306432) 4 39 = true :=
  testOdd_split_eq (a := 3) (b := 1) rfl rfl w15_13_23_37_30_h_3_wc_33 w15_13_23_37_30_h_3_wo_20
private theorem w15_13_23_37_30_h_3_wc_35 : testOdd (walk15Step 30 9 1 165945 306432) 5 39 = true :=
  testOdd_split_eq (a := 4) (b := 1) rfl rfl w15_13_23_37_30_h_3_wc_34 w15_13_23_37_30_h_3_wo_21
private theorem w15_13_23_37_30_h_3_wc_36 : testOdd (walk15Step 30 9 1 165945 306432) 10 39 = true :=
  testOdd_split_eq (a := 5) (b := 5) rfl rfl w15_13_23_37_30_h_3_wc_35 w15_13_23_37_30_h_3_wo_28
private theorem w15_13_23_37_30_h_3_wc_37 : testOdd (walk15Step 30 9 1 165945 306432) 11 39 = true :=
  testOdd_split_eq (a := 10) (b := 1) rfl rfl w15_13_23_37_30_h_3_wc_36 w15_13_23_37_30_h_3_wo_29
private theorem w15_13_23_37_30_h_3_wc_38 : testOdd (walk15Step 30 9 1 165945 306432) 20 39 = true :=
  testOdd_split_eq (a := 11) (b := 9) rfl rfl w15_13_23_37_30_h_3_wc_37 w15_13_23_37_30_h_3_wo_30
private theorem w15_13_23_37_30_h_3_wc_39 : testOdd (walk15Step 30 9 1 165945 306432) 30 39 = true :=
  testOdd_split_eq (a := 20) (b := 10) rfl rfl w15_13_23_37_30_h_3_wc_38 w15_13_23_37_30_h_3_wo_31
private theorem w15_13_23_37_30_h_3 : walk15 30 10 1 39 165945 306432 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_37_30_h_3_wc_39
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_5_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 6139965 11346048) 7 39 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_5_wo_1 : testOdd (walk15Step 30 9 1 6139965 11346048) 7 39 = true := w15_13_23_37_30_h_5_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_5_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 6139965 11346048) 23 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_5_wo_2 : testOdd (walk15Step 30 9 1 6139965 11346048) 23 53 = true := w15_13_23_37_30_h_5_wo_2_pl.down
private theorem w15_13_23_37_30_h_5_wc_3 : testOdd (walk15Step 30 9 1 6139965 11346048) 30 39 = true :=
  testOdd_split_eq (a := 7) (b := 23) rfl rfl w15_13_23_37_30_h_5_wo_1 w15_13_23_37_30_h_5_wo_2
private theorem w15_13_23_37_30_h_5 : walk15 30 10 1 39 6139965 11346048 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_37_30_h_5_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_t_6_pl : PLift (powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 28 6139965 11346048 8064 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_t_6 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 28 6139965 11346048 8064 = true := w15_13_23_37_30_t_6_pl.down
private theorem w15_13_23_37_30_t_4 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 165945 306432 8064 = true :=
  powLoop_split_eq (k := 28) (m1 := 6139965) (s1 := 11346048) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_5) w15_13_23_37_30_t_6
private theorem w15_13_23_37_30_h_2 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 30 4485 8064 8064 = true :=
  powLoop_split_eq (k := 29) (m1 := 165945) (s1 := 306432) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_3) w15_13_23_37_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_9_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 3816735 7060704) 7 39 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_9_wo_1 : testOdd (walk15Step 30 9 1 3816735 7060704) 7 39 = true := w15_13_23_37_30_h_9_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_9_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 3816735 7060704) 23 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_9_wo_2 : testOdd (walk15Step 30 9 1 3816735 7060704) 23 53 = true := w15_13_23_37_30_h_9_wo_2_pl.down
private theorem w15_13_23_37_30_h_9_wc_3 : testOdd (walk15Step 30 9 1 3816735 7060704) 30 39 = true :=
  testOdd_split_eq (a := 7) (b := 23) rfl rfl w15_13_23_37_30_h_9_wo_1 w15_13_23_37_30_h_9_wo_2
private theorem w15_13_23_37_30_h_9 : walk15 30 10 1 39 3816735 7060704 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_37_30_h_9_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_t_10_pl : PLift (powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 3816735 7060704 185808 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_t_10 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 3816735 7060704 185808 = true := w15_13_23_37_30_t_10_pl.down
private theorem w15_13_23_37_30_h_8 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 30 103155 185808 185808 = true :=
  powLoop_split_eq (k := 29) (m1 := 3816735) (s1 := 7060704) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_9) w15_13_23_37_30_t_10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_t_11_pl : PLift (powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 28 103155 185808 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_t_11 : powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 28 103155 185808 336 = true := w15_13_23_37_30_t_11_pl.down
private theorem w15_13_23_37_30_t_7 : powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 29 4485 8064 336 = true :=
  powLoop_split_eq (k := 28) (m1 := 103155) (s1 := 185808) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_8) w15_13_23_37_30_t_11
private theorem w15_13_23_37_30_h_1 : powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 4485) (s1 := 8064) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_2) w15_13_23_37_30_t_7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_15_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 2157285 4005504) 4 39 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_15_wo_1 : testOdd (walk15Step 30 9 1 2157285 4005504) 4 39 = true := w15_13_23_37_30_h_15_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_15_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 2157285 4005504) 10 47 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_15_wo_2 : testOdd (walk15Step 30 9 1 2157285 4005504) 10 47 = true := w15_13_23_37_30_h_15_wo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_15_wo_3_pl : PLift (testOdd (walk15Step 30 9 1 2157285 4005504) 16 67 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_15_wo_3 : testOdd (walk15Step 30 9 1 2157285 4005504) 16 67 = true := w15_13_23_37_30_h_15_wo_3_pl.down
private theorem w15_13_23_37_30_h_15_wc_4 : testOdd (walk15Step 30 9 1 2157285 4005504) 14 39 = true :=
  testOdd_split_eq (a := 4) (b := 10) rfl rfl w15_13_23_37_30_h_15_wo_1 w15_13_23_37_30_h_15_wo_2
private theorem w15_13_23_37_30_h_15_wc_5 : testOdd (walk15Step 30 9 1 2157285 4005504) 30 39 = true :=
  testOdd_split_eq (a := 14) (b := 16) rfl rfl w15_13_23_37_30_h_15_wc_4 w15_13_23_37_30_h_15_wo_3
private theorem w15_13_23_37_30_h_15 : walk15 30 10 1 39 2157285 4005504 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_37_30_h_15_wc_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_t_16_pl : PLift (powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 2157285 4005504 105408 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_t_16 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 2157285 4005504 105408 = true := w15_13_23_37_30_t_16_pl.down
private theorem w15_13_23_37_30_h_14 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 30 58305 105408 105408 = true :=
  powLoop_split_eq (k := 29) (m1 := 2157285) (s1 := 4005504) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_15) w15_13_23_37_30_t_16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_t_17_pl : PLift (powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 29 58305 105408 4392 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_t_17 : powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 29 58305 105408 4392 = true := w15_13_23_37_30_t_17_pl.down
private theorem w15_13_23_37_30_h_13 : powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 30 2535 4392 4392 = true :=
  powLoop_split_eq (k := 29) (m1 := 58305) (s1 := 105408) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_14) w15_13_23_37_30_t_17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_21_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 28044705 52093440) 20 39 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_21_wo_1 : testOdd (walk15Step 30 9 1 28044705 52093440) 20 39 = true := w15_13_23_37_30_h_21_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_h_21_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 28044705 52093440) 6 79 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_h_21_wo_2 : testOdd (walk15Step 30 9 1 28044705 52093440) 6 79 = true := w15_13_23_37_30_h_21_wo_2_pl.down
private theorem w15_13_23_37_30_h_21_wc_3 : testOdd (walk15Step 30 9 1 28044705 52093440) 26 39 = true :=
  testOdd_split_eq (a := 20) (b := 6) rfl rfl w15_13_23_37_30_h_21_wo_1 w15_13_23_37_30_h_21_wo_2
private theorem w15_13_23_37_30_h_21 : walk15 30 10 1 39 28044705 52093440 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_37_30_h_21_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_t_22_pl : PLift (powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 28044705 52093440 1370880 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_t_22 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 28044705 52093440 1370880 = true := w15_13_23_37_30_t_22_pl.down
private theorem w15_13_23_37_30_h_20 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 30 757965 1370880 1370880 = true :=
  powLoop_split_eq (k := 29) (m1 := 28044705) (s1 := 52093440) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_21) w15_13_23_37_30_t_22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_t_23_pl : PLift (powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 29 757965 1370880 57120 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_t_23 : powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 29 757965 1370880 57120 = true := w15_13_23_37_30_t_23_pl.down
private theorem w15_13_23_37_30_h_19 : powLoop 23 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 30 32955 57120 57120 = true :=
  powLoop_split_eq (k := 29) (m1 := 757965) (s1 := 1370880) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_20) w15_13_23_37_30_t_23
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_37_30_t_24_pl : PLift (powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 23 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 27 32955 57120 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_37_30_t_24 : powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 23 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 27 32955 57120 24 = true := w15_13_23_37_30_t_24_pl.down
private theorem w15_13_23_37_30_t_18 : powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 23 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 28 2535 4392 24 = true :=
  powLoop_split_eq (k := 27) (m1 := 32955) (s1 := 57120) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_19) w15_13_23_37_30_t_24
private theorem w15_13_23_37_30_t_12 : powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 23 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 29 195 336 24 = true :=
  powLoop_split_eq (k := 28) (m1 := 2535) (s1 := 4392) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_13) w15_13_23_37_30_t_18
private theorem w15_13_23_37_30 : powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 23 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_23_37_30_h_1) w15_13_23_37_30_t_12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_wo_4_pl : PLift (testOdd (walk15Step 30 8 0 7907055 14902272) 7 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_wo_4 : testOdd (walk15Step 30 8 0 7907055 14902272) 7 45 = true := w15_13_23_41_30_h_3_wo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_wo_5_pl : PLift (testOdd (walk15Step 30 8 0 7907055 14902272) 25 59 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_wo_5 : testOdd (walk15Step 30 8 0 7907055 14902272) 25 59 = true := w15_13_23_41_30_h_3_wo_5_pl.down
private theorem w15_13_23_41_30_h_3_wc_6 : testOdd (walk15Step 30 8 0 7907055 14902272) 32 45 = true :=
  testOdd_split_eq (a := 7) (b := 25) rfl rfl w15_13_23_41_30_h_3_wo_4 w15_13_23_41_30_h_3_wo_5
private theorem w15_13_23_41_30_h_3_ph_3 : walk15 30 9 0 45 7907055 14902272 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_41_30_h_3_wc_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_pt_7_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 7907055 14902272 338688 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_pt_7 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 7907055 14902272 338688 = true := w15_13_23_41_30_h_3_pt_7_pl.down
private theorem w15_13_23_41_30_h_3_wp43_2 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 30 183885 338688 338688 = true :=
  powLoop_split_eq (k := 29) (m1 := 7907055) (s1 := 14902272) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_3_ph_3) w15_13_23_41_30_h_3_pt_7
private theorem w15_13_23_41_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 183885 338688) 1 43 = true := testOdd_one (or_right_true w15_13_23_41_30_h_3_wp43_2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_wo_8_pl : PLift (testOdd (walk15Step 30 9 1 183885 338688) 1 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_wo_8 : testOdd (walk15Step 30 9 1 183885 338688) 1 45 = true := w15_13_23_41_30_h_3_wo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_wo_12_pl : PLift (testOdd (walk15Step 30 8 0 8642595 16257024) 17 49 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_wo_12 : testOdd (walk15Step 30 8 0 8642595 16257024) 17 49 = true := w15_13_23_41_30_h_3_wo_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_wo_13_pl : PLift (testOdd (walk15Step 30 8 0 8642595 16257024) 18 83 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_wo_13 : testOdd (walk15Step 30 8 0 8642595 16257024) 18 83 = true := w15_13_23_41_30_h_3_wo_13_pl.down
private theorem w15_13_23_41_30_h_3_wc_14 : testOdd (walk15Step 30 8 0 8642595 16257024) 35 49 = true :=
  testOdd_split_eq (a := 17) (b := 18) rfl rfl w15_13_23_41_30_h_3_wo_12 w15_13_23_41_30_h_3_wo_13
private theorem w15_13_23_41_30_h_3_ph_11 : walk15 30 9 0 49 8642595 16257024 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_41_30_h_3_wc_14
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_pt_15_pl : PLift (powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 29 8642595 16257024 338688 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_pt_15 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 29 8642595 16257024 338688 = true := w15_13_23_41_30_h_3_pt_15_pl.down
private theorem w15_13_23_41_30_h_3_wp47_10 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 30 183885 338688 338688 = true :=
  powLoop_split_eq (k := 29) (m1 := 8642595) (s1 := 16257024) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_3_ph_11) w15_13_23_41_30_h_3_pt_15
private theorem w15_13_23_41_30_h_3_wo_9 : testOdd (walk15Step 30 9 1 183885 338688) 1 47 = true := testOdd_one (or_right_true w15_13_23_41_30_h_3_wp47_10)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_wo_16_pl : PLift (testOdd (walk15Step 30 9 1 183885 338688) 5 49 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_wo_16 : testOdd (walk15Step 30 9 1 183885 338688) 5 49 = true := w15_13_23_41_30_h_3_wo_16_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_wo_17_pl : PLift (testOdd (walk15Step 30 9 1 183885 338688) 1 59 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_wo_17 : testOdd (walk15Step 30 9 1 183885 338688) 1 59 = true := w15_13_23_41_30_h_3_wo_17_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_wo_18_pl : PLift (testOdd (walk15Step 30 9 1 183885 338688) 6 61 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_wo_18 : testOdd (walk15Step 30 9 1 183885 338688) 6 61 = true := w15_13_23_41_30_h_3_wo_18_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_3_wo_19_pl : PLift (testOdd (walk15Step 30 9 1 183885 338688) 16 73 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_3_wo_19 : testOdd (walk15Step 30 9 1 183885 338688) 16 73 = true := w15_13_23_41_30_h_3_wo_19_pl.down
private theorem w15_13_23_41_30_h_3_wc_20 : testOdd (walk15Step 30 9 1 183885 338688) 2 43 = true :=
  testOdd_split_eq (a := 1) (b := 1) rfl rfl w15_13_23_41_30_h_3_wo_1 w15_13_23_41_30_h_3_wo_8
private theorem w15_13_23_41_30_h_3_wc_21 : testOdd (walk15Step 30 9 1 183885 338688) 3 43 = true :=
  testOdd_split_eq (a := 2) (b := 1) rfl rfl w15_13_23_41_30_h_3_wc_20 w15_13_23_41_30_h_3_wo_9
private theorem w15_13_23_41_30_h_3_wc_22 : testOdd (walk15Step 30 9 1 183885 338688) 8 43 = true :=
  testOdd_split_eq (a := 3) (b := 5) rfl rfl w15_13_23_41_30_h_3_wc_21 w15_13_23_41_30_h_3_wo_16
private theorem w15_13_23_41_30_h_3_wc_23 : testOdd (walk15Step 30 9 1 183885 338688) 9 43 = true :=
  testOdd_split_eq (a := 8) (b := 1) rfl rfl w15_13_23_41_30_h_3_wc_22 w15_13_23_41_30_h_3_wo_17
private theorem w15_13_23_41_30_h_3_wc_24 : testOdd (walk15Step 30 9 1 183885 338688) 15 43 = true :=
  testOdd_split_eq (a := 9) (b := 6) rfl rfl w15_13_23_41_30_h_3_wc_23 w15_13_23_41_30_h_3_wo_18
private theorem w15_13_23_41_30_h_3_wc_25 : testOdd (walk15Step 30 9 1 183885 338688) 31 43 = true :=
  testOdd_split_eq (a := 15) (b := 16) rfl rfl w15_13_23_41_30_h_3_wc_24 w15_13_23_41_30_h_3_wo_19
private theorem w15_13_23_41_30_h_3 : walk15 30 10 1 43 183885 338688 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_41_30_h_3_wc_25
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_5_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 7539285 13894272) 14 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_5_wo_1 : testOdd (walk15Step 30 9 1 7539285 13894272) 14 43 = true := w15_13_23_41_30_h_5_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_5_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 7539285 13894272) 10 71 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_5_wo_2 : testOdd (walk15Step 30 9 1 7539285 13894272) 10 71 = true := w15_13_23_41_30_h_5_wo_2_pl.down
private theorem w15_13_23_41_30_h_5_wc_3 : testOdd (walk15Step 30 9 1 7539285 13894272) 24 43 = true :=
  testOdd_split_eq (a := 14) (b := 10) rfl rfl w15_13_23_41_30_h_5_wo_1 w15_13_23_41_30_h_5_wo_2
private theorem w15_13_23_41_30_h_5 : walk15 30 10 1 43 7539285 13894272 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_41_30_h_5_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_t_6_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 28 7539285 13894272 8064 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_t_6 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 28 7539285 13894272 8064 = true := w15_13_23_41_30_t_6_pl.down
private theorem w15_13_23_41_30_t_4 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 29 183885 338688 8064 = true :=
  powLoop_split_eq (k := 28) (m1 := 7539285) (s1 := 13894272) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_5) w15_13_23_41_30_t_6
private theorem w15_13_23_41_30_h_2 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 30 4485 8064 8064 = true :=
  powLoop_split_eq (k := 29) (m1 := 183885) (s1 := 338688) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_3) w15_13_23_41_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_9_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 4229355 7803936) 12 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_9_wo_1 : testOdd (walk15Step 30 9 1 4229355 7803936) 12 43 = true := w15_13_23_41_30_h_9_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_9_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 4229355 7803936) 12 67 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_9_wo_2 : testOdd (walk15Step 30 9 1 4229355 7803936) 12 67 = true := w15_13_23_41_30_h_9_wo_2_pl.down
private theorem w15_13_23_41_30_h_9_wc_3 : testOdd (walk15Step 30 9 1 4229355 7803936) 24 43 = true :=
  testOdd_split_eq (a := 12) (b := 12) rfl rfl w15_13_23_41_30_h_9_wo_1 w15_13_23_41_30_h_9_wo_2
private theorem w15_13_23_41_30_h_9 : walk15 30 10 1 43 4229355 7803936 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_41_30_h_9_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_t_10_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 29 4229355 7803936 185808 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_t_10 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 29 4229355 7803936 185808 = true := w15_13_23_41_30_t_10_pl.down
private theorem w15_13_23_41_30_h_8 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 30 103155 185808 185808 = true :=
  powLoop_split_eq (k := 29) (m1 := 4229355) (s1 := 7803936) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_9) w15_13_23_41_30_t_10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_t_11_pl : PLift (powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 28 103155 185808 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_t_11 : powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 28 103155 185808 336 = true := w15_13_23_41_30_t_11_pl.down
private theorem w15_13_23_41_30_t_7 : powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 29 4485 8064 336 = true :=
  powLoop_split_eq (k := 28) (m1 := 103155) (s1 := 185808) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_8) w15_13_23_41_30_t_11
private theorem w15_13_23_41_30_h_1 : powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 4485) (s1 := 8064) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_2) w15_13_23_41_30_t_7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_15_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 2390505 4427136) 8 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_15_wo_1 : testOdd (walk15Step 30 9 1 2390505 4427136) 8 43 = true := w15_13_23_41_30_h_15_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_15_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 2390505 4427136) 20 59 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_15_wo_2 : testOdd (walk15Step 30 9 1 2390505 4427136) 20 59 = true := w15_13_23_41_30_h_15_wo_2_pl.down
private theorem w15_13_23_41_30_h_15_wc_3 : testOdd (walk15Step 30 9 1 2390505 4427136) 28 43 = true :=
  testOdd_split_eq (a := 8) (b := 20) rfl rfl w15_13_23_41_30_h_15_wo_1 w15_13_23_41_30_h_15_wo_2
private theorem w15_13_23_41_30_h_15 : walk15 30 10 1 43 2390505 4427136 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_41_30_h_15_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_t_16_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 29 2390505 4427136 105408 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_t_16 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 29 2390505 4427136 105408 = true := w15_13_23_41_30_t_16_pl.down
private theorem w15_13_23_41_30_h_14 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 30 58305 105408 105408 = true :=
  powLoop_split_eq (k := 29) (m1 := 2390505) (s1 := 4427136) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_15) w15_13_23_41_30_t_16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_t_17_pl : PLift (powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 29 58305 105408 4392 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_t_17 : powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 29 58305 105408 4392 = true := w15_13_23_41_30_t_17_pl.down
private theorem w15_13_23_41_30_h_13 : powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 30 2535 4392 4392 = true :=
  powLoop_split_eq (k := 29) (m1 := 58305) (s1 := 105408) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_14) w15_13_23_41_30_t_17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_h_20_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 30 757965 1370880 1370880 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_h_20 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 30 757965 1370880 1370880 = true := w15_13_23_41_30_h_20_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_t_21_pl : PLift (powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 29 757965 1370880 57120 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_t_21 : powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 29 757965 1370880 57120 = true := w15_13_23_41_30_t_21_pl.down
private theorem w15_13_23_41_30_h_19 : powLoop 23 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 30 32955 57120 57120 = true :=
  powLoop_split_eq (k := 29) (m1 := 757965) (s1 := 1370880) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_20) w15_13_23_41_30_t_21
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_41_30_t_22_pl : PLift (powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 23 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 27 32955 57120 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_41_30_t_22 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 23 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 27 32955 57120 24 = true := w15_13_23_41_30_t_22_pl.down
private theorem w15_13_23_41_30_t_18 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 23 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 28 2535 4392 24 = true :=
  powLoop_split_eq (k := 27) (m1 := 32955) (s1 := 57120) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_19) w15_13_23_41_30_t_22
private theorem w15_13_23_41_30_t_12 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 23 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 29 195 336 24 = true :=
  powLoop_split_eq (k := 28) (m1 := 2535) (s1 := 4392) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_13) w15_13_23_41_30_t_18
private theorem w15_13_23_41_30 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 23 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_23_41_30_h_1) w15_13_23_41_30_t_12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 192855 354816) 1 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 192855 354816) 1 45 = true := w15_13_23_43_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_wo_5_pl : PLift (testOdd (walk15Step 30 8 0 9064185 17031168) 17 49 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_wo_5 : testOdd (walk15Step 30 8 0 9064185 17031168) 17 49 = true := w15_13_23_43_30_h_3_wo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_wo_6_pl : PLift (testOdd (walk15Step 30 8 0 9064185 17031168) 10 83 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_wo_6 : testOdd (walk15Step 30 8 0 9064185 17031168) 10 83 = true := w15_13_23_43_30_h_3_wo_6_pl.down
private theorem w15_13_23_43_30_h_3_wc_7 : testOdd (walk15Step 30 8 0 9064185 17031168) 27 49 = true :=
  testOdd_split_eq (a := 17) (b := 10) rfl rfl w15_13_23_43_30_h_3_wo_5 w15_13_23_43_30_h_3_wo_6
private theorem w15_13_23_43_30_h_3_ph_4 : walk15 30 9 0 49 9064185 17031168 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_43_30_h_3_wc_7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_pt_8_pl : PLift (powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 29 9064185 17031168 354816 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_pt_8 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 29 9064185 17031168 354816 = true := w15_13_23_43_30_h_3_pt_8_pl.down
private theorem w15_13_23_43_30_h_3_wp47_3 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 9 (1 - 1) (47 + 2)) 30 192855 354816 354816 = true :=
  powLoop_split_eq (k := 29) (m1 := 9064185) (s1 := 17031168) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_3_ph_4) w15_13_23_43_30_h_3_pt_8
private theorem w15_13_23_43_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 192855 354816) 1 47 = true := testOdd_one (or_right_true w15_13_23_43_30_h_3_wp47_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_wo_9_pl : PLift (testOdd (walk15Step 30 9 1 192855 354816) 2 49 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_wo_9 : testOdd (walk15Step 30 9 1 192855 354816) 2 49 = true := w15_13_23_43_30_h_3_wo_9_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_ph_12_pl : PLift (walk15 30 9 0 55 10221315 19160064 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_ph_12 : walk15 30 9 0 55 10221315 19160064 = true := w15_13_23_43_30_h_3_ph_12_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_pt_13_pl : PLift (powLoop 53 ((10^21 - 1) / 53 + 1) (walk15 30 9 (1 - 1) (53 + 2)) 29 10221315 19160064 354816 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_pt_13 : powLoop 53 ((10^21 - 1) / 53 + 1) (walk15 30 9 (1 - 1) (53 + 2)) 29 10221315 19160064 354816 = true := w15_13_23_43_30_h_3_pt_13_pl.down
private theorem w15_13_23_43_30_h_3_wp53_11 : powLoop 53 ((10^21 - 1) / 53 + 1) (walk15 30 9 (1 - 1) (53 + 2)) 30 192855 354816 354816 = true :=
  powLoop_split_eq (k := 29) (m1 := 10221315) (s1 := 19160064) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_3_ph_12) w15_13_23_43_30_h_3_pt_13
private theorem w15_13_23_43_30_h_3_wo_10 : testOdd (walk15Step 30 9 1 192855 354816) 1 53 = true := testOdd_one (or_right_true w15_13_23_43_30_h_3_wp53_11)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_wo_14_pl : PLift (testOdd (walk15Step 30 9 1 192855 354816) 3 55 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_wo_14 : testOdd (walk15Step 30 9 1 192855 354816) 3 55 = true := w15_13_23_43_30_h_3_wo_14_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_wo_15_pl : PLift (testOdd (walk15Step 30 9 1 192855 354816) 11 61 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_wo_15 : testOdd (walk15Step 30 9 1 192855 354816) 11 61 = true := w15_13_23_43_30_h_3_wo_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_3_wo_16_pl : PLift (testOdd (walk15Step 30 9 1 192855 354816) 11 83 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_3_wo_16 : testOdd (walk15Step 30 9 1 192855 354816) 11 83 = true := w15_13_23_43_30_h_3_wo_16_pl.down
private theorem w15_13_23_43_30_h_3_wc_17 : testOdd (walk15Step 30 9 1 192855 354816) 2 45 = true :=
  testOdd_split_eq (a := 1) (b := 1) rfl rfl w15_13_23_43_30_h_3_wo_1 w15_13_23_43_30_h_3_wo_2
private theorem w15_13_23_43_30_h_3_wc_18 : testOdd (walk15Step 30 9 1 192855 354816) 4 45 = true :=
  testOdd_split_eq (a := 2) (b := 2) rfl rfl w15_13_23_43_30_h_3_wc_17 w15_13_23_43_30_h_3_wo_9
private theorem w15_13_23_43_30_h_3_wc_19 : testOdd (walk15Step 30 9 1 192855 354816) 5 45 = true :=
  testOdd_split_eq (a := 4) (b := 1) rfl rfl w15_13_23_43_30_h_3_wc_18 w15_13_23_43_30_h_3_wo_10
private theorem w15_13_23_43_30_h_3_wc_20 : testOdd (walk15Step 30 9 1 192855 354816) 8 45 = true :=
  testOdd_split_eq (a := 5) (b := 3) rfl rfl w15_13_23_43_30_h_3_wc_19 w15_13_23_43_30_h_3_wo_14
private theorem w15_13_23_43_30_h_3_wc_21 : testOdd (walk15Step 30 9 1 192855 354816) 19 45 = true :=
  testOdd_split_eq (a := 8) (b := 11) rfl rfl w15_13_23_43_30_h_3_wc_20 w15_13_23_43_30_h_3_wo_15
private theorem w15_13_23_43_30_h_3_wc_22 : testOdd (walk15Step 30 9 1 192855 354816) 30 45 = true :=
  testOdd_split_eq (a := 19) (b := 11) rfl rfl w15_13_23_43_30_h_3_wc_21 w15_13_23_43_30_h_3_wo_16
private theorem w15_13_23_43_30_h_3 : walk15 30 10 1 45 192855 354816 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_43_30_h_3_wc_22
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_t_4_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 192855 354816 8064 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_t_4 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 192855 354816 8064 = true := w15_13_23_43_30_t_4_pl.down
private theorem w15_13_23_43_30_h_2 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 30 4485 8064 8064 = true :=
  powLoop_split_eq (k := 29) (m1 := 192855) (s1 := 354816) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_3) w15_13_23_43_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_6_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 30 103155 185808 185808 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_6 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 30 103155 185808 185808 = true := w15_13_23_43_30_h_6_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_t_7_pl : PLift (powLoop 23 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 28 103155 185808 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_t_7 : powLoop 23 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 28 103155 185808 336 = true := w15_13_23_43_30_t_7_pl.down
private theorem w15_13_23_43_30_t_5 : powLoop 23 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 29 4485 8064 336 = true :=
  powLoop_split_eq (k := 28) (m1 := 103155) (s1 := 185808) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_6) w15_13_23_43_30_t_7
private theorem w15_13_23_43_30_h_1 : powLoop 23 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 4485) (s1 := 8064) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_2) w15_13_23_43_30_t_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_11_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 2507115 4637952) 14 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_11_wo_1 : testOdd (walk15Step 30 9 1 2507115 4637952) 14 45 = true := w15_13_23_43_30_h_11_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_11_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 2507115 4637952) 13 73 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_11_wo_2 : testOdd (walk15Step 30 9 1 2507115 4637952) 13 73 = true := w15_13_23_43_30_h_11_wo_2_pl.down
private theorem w15_13_23_43_30_h_11_wc_3 : testOdd (walk15Step 30 9 1 2507115 4637952) 27 45 = true :=
  testOdd_split_eq (a := 14) (b := 13) rfl rfl w15_13_23_43_30_h_11_wo_1 w15_13_23_43_30_h_11_wo_2
private theorem w15_13_23_43_30_h_11 : walk15 30 10 1 45 2507115 4637952 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_43_30_h_11_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_t_12_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 2507115 4637952 105408 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_t_12 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 2507115 4637952 105408 = true := w15_13_23_43_30_t_12_pl.down
private theorem w15_13_23_43_30_h_10 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 30 58305 105408 105408 = true :=
  powLoop_split_eq (k := 29) (m1 := 2507115) (s1 := 4637952) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_11) w15_13_23_43_30_t_12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_t_13_pl : PLift (powLoop 23 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 29 58305 105408 4392 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_t_13 : powLoop 23 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 29 58305 105408 4392 = true := w15_13_23_43_30_t_13_pl.down
private theorem w15_13_23_43_30_h_9 : powLoop 23 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 30 2535 4392 4392 = true :=
  powLoop_split_eq (k := 29) (m1 := 58305) (s1 := 105408) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_10) w15_13_23_43_30_t_13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_h_15_pl : PLift (powLoop 23 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 30 32955 57120 57120 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_h_15 : powLoop 23 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 30 32955 57120 57120 = true := w15_13_23_43_30_h_15_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_43_30_t_16_pl : PLift (powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 23 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 27 32955 57120 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_43_30_t_16 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 23 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 27 32955 57120 24 = true := w15_13_23_43_30_t_16_pl.down
private theorem w15_13_23_43_30_t_14 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 23 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 28 2535 4392 24 = true :=
  powLoop_split_eq (k := 27) (m1 := 32955) (s1 := 57120) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_15) w15_13_23_43_30_t_16
private theorem w15_13_23_43_30_t_8 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 23 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 29 195 336 24 = true :=
  powLoop_split_eq (k := 28) (m1 := 2535) (s1 := 4392) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_9) w15_13_23_43_30_t_14
private theorem w15_13_23_43_30 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 23 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_23_43_30_h_1) w15_13_23_43_30_t_8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_47_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 210795 387072) 5 49 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_47_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 210795 387072) 5 49 = true := w15_13_23_47_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_47_30_h_3_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 210795 387072) 1 59 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_47_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 210795 387072) 1 59 = true := w15_13_23_47_30_h_3_wo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_47_30_h_3_wo_3_pl : PLift (testOdd (walk15Step 30 9 1 210795 387072) 22 61 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_47_30_h_3_wo_3 : testOdd (walk15Step 30 9 1 210795 387072) 22 61 = true := w15_13_23_47_30_h_3_wo_3_pl.down
private theorem w15_13_23_47_30_h_3_wc_4 : testOdd (walk15Step 30 9 1 210795 387072) 6 49 = true :=
  testOdd_split_eq (a := 5) (b := 1) rfl rfl w15_13_23_47_30_h_3_wo_1 w15_13_23_47_30_h_3_wo_2
private theorem w15_13_23_47_30_h_3_wc_5 : testOdd (walk15Step 30 9 1 210795 387072) 28 49 = true :=
  testOdd_split_eq (a := 6) (b := 22) rfl rfl w15_13_23_47_30_h_3_wc_4 w15_13_23_47_30_h_3_wo_3
private theorem w15_13_23_47_30_h_3 : walk15 30 10 1 49 210795 387072 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_47_30_h_3_wc_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_47_30_t_4_pl : PLift (powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 10 1 49) 29 210795 387072 8064 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_47_30_t_4 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 10 1 49) 29 210795 387072 8064 = true := w15_13_23_47_30_t_4_pl.down
private theorem w15_13_23_47_30_h_2 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 10 1 49) 30 4485 8064 8064 = true :=
  powLoop_split_eq (k := 29) (m1 := 210795) (s1 := 387072) rfl rfl rfl (by decide) (or_right_true w15_13_23_47_30_h_3) w15_13_23_47_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_47_30_t_5_pl : PLift (powLoop 23 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 29 4485 8064 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_47_30_t_5 : powLoop 23 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 29 4485 8064 336 = true := w15_13_23_47_30_t_5_pl.down
private theorem w15_13_23_47_30_h_1 : powLoop 23 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 4485) (s1 := 8064) rfl rfl rfl (by decide) (or_right_true w15_13_23_47_30_h_2) w15_13_23_47_30_t_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_47_30_h_8_pl : PLift (powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 10 1 49) 30 58305 105408 105408 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_47_30_h_8 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 10 1 49) 30 58305 105408 105408 = true := w15_13_23_47_30_h_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_47_30_t_9_pl : PLift (powLoop 23 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 29 58305 105408 4392 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_47_30_t_9 : powLoop 23 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 29 58305 105408 4392 = true := w15_13_23_47_30_t_9_pl.down
private theorem w15_13_23_47_30_h_7 : powLoop 23 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 30 2535 4392 4392 = true :=
  powLoop_split_eq (k := 29) (m1 := 58305) (s1 := 105408) rfl rfl rfl (by decide) (or_right_true w15_13_23_47_30_h_8) w15_13_23_47_30_t_9
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_47_30_t_10_pl : PLift (powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 23 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 28 2535 4392 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_47_30_t_10 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 23 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 28 2535 4392 24 = true := w15_13_23_47_30_t_10_pl.down
private theorem w15_13_23_47_30_t_6 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 23 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 29 195 336 24 = true :=
  powLoop_split_eq (k := 28) (m1 := 2535) (s1 := 4392) rfl rfl rfl (by decide) (or_right_true w15_13_23_47_30_h_7) w15_13_23_47_30_t_10
private theorem w15_13_23_47_30 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 23 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_23_47_30_h_1) w15_13_23_47_30_t_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_53_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 237705 435456) 6 55 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_53_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 237705 435456) 6 55 = true := w15_13_23_53_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_53_30_h_3_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 237705 435456) 15 67 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_53_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 237705 435456) 15 67 = true := w15_13_23_53_30_h_3_wo_2_pl.down
private theorem w15_13_23_53_30_h_3_wc_3 : testOdd (walk15Step 30 9 1 237705 435456) 21 55 = true :=
  testOdd_split_eq (a := 6) (b := 15) rfl rfl w15_13_23_53_30_h_3_wo_1 w15_13_23_53_30_h_3_wo_2
private theorem w15_13_23_53_30_h_3 : walk15 30 10 1 55 237705 435456 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_23_53_30_h_3_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_53_30_t_4_pl : PLift (powLoop 53 ((10^21 - 1) / 53 + 1) (walk15 30 10 1 55) 29 237705 435456 8064 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_53_30_t_4 : powLoop 53 ((10^21 - 1) / 53 + 1) (walk15 30 10 1 55) 29 237705 435456 8064 = true := w15_13_23_53_30_t_4_pl.down
private theorem w15_13_23_53_30_h_2 : powLoop 53 ((10^21 - 1) / 53 + 1) (walk15 30 10 1 55) 30 4485 8064 8064 = true :=
  powLoop_split_eq (k := 29) (m1 := 237705) (s1 := 435456) rfl rfl rfl (by decide) (or_right_true w15_13_23_53_30_h_3) w15_13_23_53_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_53_30_t_5_pl : PLift (powLoop 23 ((10^21 - 1) / 53 + 1) (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55)) 29 4485 8064 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_53_30_t_5 : powLoop 23 ((10^21 - 1) / 53 + 1) (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55)) 29 4485 8064 336 = true := w15_13_23_53_30_t_5_pl.down
private theorem w15_13_23_53_30_h_1 : powLoop 23 ((10^21 - 1) / 53 + 1) (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 4485) (s1 := 8064) rfl rfl rfl (by decide) (or_right_true w15_13_23_53_30_h_2) w15_13_23_53_30_t_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_53_30_t_6_pl : PLift (powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 23 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 29 195 336 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_53_30_t_6 : powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 23 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 29 195 336 24 = true := w15_13_23_53_30_t_6_pl.down
private theorem w15_13_23_53_30 : powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 23 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_23_53_30_h_1) w15_13_23_53_30_t_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_59_30_h_2_pl : PLift (powLoop 59 ((10^21 - 1) / 59 + 1) (walk15 30 10 1 61) 30 4485 8064 8064 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_59_30_h_2 : powLoop 59 ((10^21 - 1) / 59 + 1) (walk15 30 10 1 61) 30 4485 8064 8064 = true := w15_13_23_59_30_h_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_59_30_t_3_pl : PLift (powLoop 23 ((10^21 - 1) / 59 + 1) (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61)) 29 4485 8064 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_59_30_t_3 : powLoop 23 ((10^21 - 1) / 59 + 1) (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61)) 29 4485 8064 336 = true := w15_13_23_59_30_t_3_pl.down
private theorem w15_13_23_59_30_h_1 : powLoop 23 ((10^21 - 1) / 59 + 1) (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 4485) (s1 := 8064) rfl rfl rfl (by decide) (or_right_true w15_13_23_59_30_h_2) w15_13_23_59_30_t_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_59_30_t_4_pl : PLift (powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 23 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 29 195 336 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_59_30_t_4 : powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 23 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 29 195 336 24 = true := w15_13_23_59_30_t_4_pl.down
private theorem w15_13_23_59_30 : powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 23 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_23_59_30_h_1) w15_13_23_59_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_61_30_pl : PLift (powLoop 13 ((10^21 - 1) / 61 + 1) (fun m s => powers 23 ((10^21 - 1) / 61 + 1) m s (fun m s => powers 61 ((10^21 - 1) / 61 + 1) m s (walk15 30 10 1 63))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_61_30 : powLoop 13 ((10^21 - 1) / 61 + 1) (fun m s => powers 23 ((10^21 - 1) / 61 + 1) m s (fun m s => powers 61 ((10^21 - 1) / 61 + 1) m s (walk15 30 10 1 63))) 30 15 24 24 = true := w15_13_23_61_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_23_67_30_pl : PLift (powLoop 13 ((10^21 - 1) / 67 + 1) (fun m s => powers 23 ((10^21 - 1) / 67 + 1) m s (fun m s => powers 67 ((10^21 - 1) / 67 + 1) m s (walk15 30 10 1 69))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_23_67_30 : powLoop 13 ((10^21 - 1) / 67 + 1) (fun m s => powers 23 ((10^21 - 1) / 67 + 1) m s (fun m s => powers 67 ((10^21 - 1) / 67 + 1) m s (walk15 30 10 1 69))) 30 15 24 24 = true := w15_13_23_67_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 223665 408576) 1 39 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 223665 408576) 1 39 = true := w15_13_31_37_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_3_wo_5_pl : PLift (testOdd (walk15Step 30 8 0 9170265 17160192) 8 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_3_wo_5 : testOdd (walk15Step 30 8 0 9170265 17160192) 8 43 = true := w15_13_31_37_30_h_3_wo_5_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_3_wo_6_pl : PLift (testOdd (walk15Step 30 8 0 9170265 17160192) 27 59 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_3_wo_6 : testOdd (walk15Step 30 8 0 9170265 17160192) 27 59 = true := w15_13_31_37_30_h_3_wo_6_pl.down
private theorem w15_13_31_37_30_h_3_wc_7 : testOdd (walk15Step 30 8 0 9170265 17160192) 35 43 = true :=
  testOdd_split_eq (a := 8) (b := 27) rfl rfl w15_13_31_37_30_h_3_wo_5 w15_13_31_37_30_h_3_wo_6
private theorem w15_13_31_37_30_h_3_ph_4 : walk15 30 9 0 43 9170265 17160192 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_31_37_30_h_3_wc_7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_3_pt_8_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 9 (1 - 1) (41 + 2)) 29 9170265 17160192 408576 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_3_pt_8 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 9 (1 - 1) (41 + 2)) 29 9170265 17160192 408576 = true := w15_13_31_37_30_h_3_pt_8_pl.down
private theorem w15_13_31_37_30_h_3_wp41_3 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 9 (1 - 1) (41 + 2)) 30 223665 408576 408576 = true :=
  powLoop_split_eq (k := 29) (m1 := 9170265) (s1 := 17160192) rfl rfl rfl (by decide) (or_right_true w15_13_31_37_30_h_3_ph_4) w15_13_31_37_30_h_3_pt_8
private theorem w15_13_31_37_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 223665 408576) 1 41 = true := testOdd_one (or_right_true w15_13_31_37_30_h_3_wp41_3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_3_ph_11_pl : PLift (walk15 30 9 0 45 9617595 17977344 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_3_ph_11 : walk15 30 9 0 45 9617595 17977344 = true := w15_13_31_37_30_h_3_ph_11_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_3_pt_12_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 9617595 17977344 408576 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_3_pt_12 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 9617595 17977344 408576 = true := w15_13_31_37_30_h_3_pt_12_pl.down
private theorem w15_13_31_37_30_h_3_wp43_10 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 30 223665 408576 408576 = true :=
  powLoop_split_eq (k := 29) (m1 := 9617595) (s1 := 17977344) rfl rfl rfl (by decide) (or_right_true w15_13_31_37_30_h_3_ph_11) w15_13_31_37_30_h_3_pt_12
private theorem w15_13_31_37_30_h_3_wo_9 : testOdd (walk15Step 30 9 1 223665 408576) 1 43 = true := testOdd_one (or_right_true w15_13_31_37_30_h_3_wp43_10)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_3_wo_13_pl : PLift (testOdd (walk15Step 30 9 1 223665 408576) 4 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_3_wo_13 : testOdd (walk15Step 30 9 1 223665 408576) 4 45 = true := w15_13_31_37_30_h_3_wo_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_3_wo_14_pl : PLift (testOdd (walk15Step 30 9 1 223665 408576) 22 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_3_wo_14 : testOdd (walk15Step 30 9 1 223665 408576) 22 53 = true := w15_13_31_37_30_h_3_wo_14_pl.down
private theorem w15_13_31_37_30_h_3_wc_15 : testOdd (walk15Step 30 9 1 223665 408576) 2 39 = true :=
  testOdd_split_eq (a := 1) (b := 1) rfl rfl w15_13_31_37_30_h_3_wo_1 w15_13_31_37_30_h_3_wo_2
private theorem w15_13_31_37_30_h_3_wc_16 : testOdd (walk15Step 30 9 1 223665 408576) 3 39 = true :=
  testOdd_split_eq (a := 2) (b := 1) rfl rfl w15_13_31_37_30_h_3_wc_15 w15_13_31_37_30_h_3_wo_9
private theorem w15_13_31_37_30_h_3_wc_17 : testOdd (walk15Step 30 9 1 223665 408576) 7 39 = true :=
  testOdd_split_eq (a := 3) (b := 4) rfl rfl w15_13_31_37_30_h_3_wc_16 w15_13_31_37_30_h_3_wo_13
private theorem w15_13_31_37_30_h_3_wc_18 : testOdd (walk15Step 30 9 1 223665 408576) 29 39 = true :=
  testOdd_split_eq (a := 7) (b := 22) rfl rfl w15_13_31_37_30_h_3_wc_17 w15_13_31_37_30_h_3_wo_14
private theorem w15_13_31_37_30_h_3 : walk15 30 10 1 39 223665 408576 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_31_37_30_h_3_wc_18
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_t_4_pl : PLift (powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 223665 408576 10752 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_t_4 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 223665 408576 10752 = true := w15_13_31_37_30_t_4_pl.down
private theorem w15_13_31_37_30_h_2 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 30 6045 10752 10752 = true :=
  powLoop_split_eq (k := 29) (m1 := 223665) (s1 := 408576) rfl rfl rfl (by decide) (or_right_true w15_13_31_37_30_h_3) w15_13_31_37_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_t_5_pl : PLift (powLoop 31 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 29 6045 10752 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_t_5 : powLoop 31 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 29 6045 10752 336 = true := w15_13_31_37_30_t_5_pl.down
private theorem w15_13_31_37_30_h_1 : powLoop 31 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 6045) (s1 := 10752) rfl rfl rfl (by decide) (or_right_true w15_13_31_37_30_h_2) w15_13_31_37_30_t_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_9_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 2907645 5340672) 7 39 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_9_wo_1 : testOdd (walk15Step 30 9 1 2907645 5340672) 7 39 = true := w15_13_31_37_30_h_9_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_9_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 2907645 5340672) 19 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_9_wo_2 : testOdd (walk15Step 30 9 1 2907645 5340672) 19 53 = true := w15_13_31_37_30_h_9_wo_2_pl.down
private theorem w15_13_31_37_30_h_9_wc_3 : testOdd (walk15Step 30 9 1 2907645 5340672) 26 39 = true :=
  testOdd_split_eq (a := 7) (b := 19) rfl rfl w15_13_31_37_30_h_9_wo_1 w15_13_31_37_30_h_9_wo_2
private theorem w15_13_31_37_30_h_9 : walk15 30 10 1 39 2907645 5340672 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_31_37_30_h_9_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_t_10_pl : PLift (powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 2907645 5340672 140544 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_t_10 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 29 2907645 5340672 140544 = true := w15_13_31_37_30_t_10_pl.down
private theorem w15_13_31_37_30_h_8 : powLoop 37 ((10^21 - 1) / 37 + 1) (walk15 30 10 1 39) 30 78585 140544 140544 = true :=
  powLoop_split_eq (k := 29) (m1 := 2907645) (s1 := 5340672) rfl rfl rfl (by decide) (or_right_true w15_13_31_37_30_h_9) w15_13_31_37_30_t_10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_t_11_pl : PLift (powLoop 31 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 29 78585 140544 4392 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_t_11 : powLoop 31 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 29 78585 140544 4392 = true := w15_13_31_37_30_t_11_pl.down
private theorem w15_13_31_37_30_h_7 : powLoop 31 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 30 2535 4392 4392 = true :=
  powLoop_split_eq (k := 29) (m1 := 78585) (s1 := 140544) rfl rfl rfl (by decide) (or_right_true w15_13_31_37_30_h_8) w15_13_31_37_30_t_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_h_13_pl : PLift (powLoop 31 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 30 32955 57120 57120 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_h_13 : powLoop 31 ((10^21 - 1) / 37 + 1) (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39)) 30 32955 57120 57120 = true := w15_13_31_37_30_h_13_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_37_30_t_14_pl : PLift (powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 31 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 27 32955 57120 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_37_30_t_14 : powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 31 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 27 32955 57120 24 = true := w15_13_31_37_30_t_14_pl.down
private theorem w15_13_31_37_30_t_12 : powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 31 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 28 2535 4392 24 = true :=
  powLoop_split_eq (k := 27) (m1 := 32955) (s1 := 57120) rfl rfl rfl (by decide) (or_right_true w15_13_31_37_30_h_13) w15_13_31_37_30_t_14
private theorem w15_13_31_37_30_t_6 : powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 31 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 29 195 336 24 = true :=
  powLoop_split_eq (k := 28) (m1 := 2535) (s1 := 4392) rfl rfl rfl (by decide) (or_right_true w15_13_31_37_30_h_7) w15_13_31_37_30_t_12
private theorem w15_13_31_37_30 : powLoop 13 ((10^21 - 1) / 37 + 1) (fun m s => powers 31 ((10^21 - 1) / 37 + 1) m s (fun m s => powers 37 ((10^21 - 1) / 37 + 1) m s (walk15 30 10 1 39))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_31_37_30_h_1) w15_13_31_37_30_t_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_41_30_h_3_wo_4_pl : PLift (testOdd (walk15Step 30 8 0 10657335 19869696) 22 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_41_30_h_3_wo_4 : testOdd (walk15Step 30 8 0 10657335 19869696) 22 45 = true := w15_13_31_41_30_h_3_wo_4_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_41_30_h_3_wo_5_pl : PLift (testOdd (walk15Step 30 8 0 10657335 19869696) 8 89 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_41_30_h_3_wo_5 : testOdd (walk15Step 30 8 0 10657335 19869696) 8 89 = true := w15_13_31_41_30_h_3_wo_5_pl.down
private theorem w15_13_31_41_30_h_3_wc_6 : testOdd (walk15Step 30 8 0 10657335 19869696) 30 45 = true :=
  testOdd_split_eq (a := 22) (b := 8) rfl rfl w15_13_31_41_30_h_3_wo_4 w15_13_31_41_30_h_3_wo_5
private theorem w15_13_31_41_30_h_3_ph_3 : walk15 30 9 0 45 10657335 19869696 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_31_41_30_h_3_wc_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_41_30_h_3_pt_7_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 10657335 19869696 451584 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_41_30_h_3_pt_7 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 29 10657335 19869696 451584 = true := w15_13_31_41_30_h_3_pt_7_pl.down
private theorem w15_13_31_41_30_h_3_wp43_2 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 9 (1 - 1) (43 + 2)) 30 247845 451584 451584 = true :=
  powLoop_split_eq (k := 29) (m1 := 10657335) (s1 := 19869696) rfl rfl rfl (by decide) (or_right_true w15_13_31_41_30_h_3_ph_3) w15_13_31_41_30_h_3_pt_7
private theorem w15_13_31_41_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 247845 451584) 1 43 = true := testOdd_one (or_right_true w15_13_31_41_30_h_3_wp43_2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_41_30_h_3_wo_8_pl : PLift (testOdd (walk15Step 30 9 1 247845 451584) 4 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_41_30_h_3_wo_8 : testOdd (walk15Step 30 9 1 247845 451584) 4 45 = true := w15_13_31_41_30_h_3_wo_8_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_41_30_h_3_wo_9_pl : PLift (testOdd (walk15Step 30 9 1 247845 451584) 22 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_41_30_h_3_wo_9 : testOdd (walk15Step 30 9 1 247845 451584) 22 53 = true := w15_13_31_41_30_h_3_wo_9_pl.down
private theorem w15_13_31_41_30_h_3_wc_10 : testOdd (walk15Step 30 9 1 247845 451584) 5 43 = true :=
  testOdd_split_eq (a := 1) (b := 4) rfl rfl w15_13_31_41_30_h_3_wo_1 w15_13_31_41_30_h_3_wo_8
private theorem w15_13_31_41_30_h_3_wc_11 : testOdd (walk15Step 30 9 1 247845 451584) 27 43 = true :=
  testOdd_split_eq (a := 5) (b := 22) rfl rfl w15_13_31_41_30_h_3_wc_10 w15_13_31_41_30_h_3_wo_9
private theorem w15_13_31_41_30_h_3 : walk15 30 10 1 43 247845 451584 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_31_41_30_h_3_wc_11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_41_30_t_4_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 29 247845 451584 10752 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_41_30_t_4 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 29 247845 451584 10752 = true := w15_13_31_41_30_t_4_pl.down
private theorem w15_13_31_41_30_h_2 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 30 6045 10752 10752 = true :=
  powLoop_split_eq (k := 29) (m1 := 247845) (s1 := 451584) rfl rfl rfl (by decide) (or_right_true w15_13_31_41_30_h_3) w15_13_31_41_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_41_30_t_5_pl : PLift (powLoop 31 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 29 6045 10752 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_41_30_t_5 : powLoop 31 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 29 6045 10752 336 = true := w15_13_31_41_30_t_5_pl.down
private theorem w15_13_31_41_30_h_1 : powLoop 31 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 6045) (s1 := 10752) rfl rfl rfl (by decide) (or_right_true w15_13_31_41_30_h_2) w15_13_31_41_30_t_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_41_30_h_7_pl : PLift (powLoop 31 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 30 2535 4392 4392 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_41_30_h_7 : powLoop 31 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 30 2535 4392 4392 = true := w15_13_31_41_30_h_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_41_30_t_8_pl : PLift (powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 31 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 28 2535 4392 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_41_30_t_8 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 31 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 28 2535 4392 24 = true := w15_13_31_41_30_t_8_pl.down
private theorem w15_13_31_41_30_t_6 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 31 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 29 195 336 24 = true :=
  powLoop_split_eq (k := 28) (m1 := 2535) (s1 := 4392) rfl rfl rfl (by decide) (or_right_true w15_13_31_41_30_h_7) w15_13_31_41_30_t_8
private theorem w15_13_31_41_30 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 31 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_31_41_30_h_1) w15_13_31_41_30_t_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_43_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 259935 473088) 4 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_43_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 259935 473088) 4 45 = true := w15_13_31_43_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_43_30_h_3_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 259935 473088) 22 53 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_43_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 259935 473088) 22 53 = true := w15_13_31_43_30_h_3_wo_2_pl.down
private theorem w15_13_31_43_30_h_3_wc_3 : testOdd (walk15Step 30 9 1 259935 473088) 26 45 = true :=
  testOdd_split_eq (a := 4) (b := 22) rfl rfl w15_13_31_43_30_h_3_wo_1 w15_13_31_43_30_h_3_wo_2
private theorem w15_13_31_43_30_h_3 : walk15 30 10 1 45 259935 473088 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_31_43_30_h_3_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_43_30_t_4_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 259935 473088 10752 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_43_30_t_4 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 259935 473088 10752 = true := w15_13_31_43_30_t_4_pl.down
private theorem w15_13_31_43_30_h_2 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 30 6045 10752 10752 = true :=
  powLoop_split_eq (k := 29) (m1 := 259935) (s1 := 473088) rfl rfl rfl (by decide) (or_right_true w15_13_31_43_30_h_3) w15_13_31_43_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_43_30_t_5_pl : PLift (powLoop 31 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 29 6045 10752 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_43_30_t_5 : powLoop 31 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 29 6045 10752 336 = true := w15_13_31_43_30_t_5_pl.down
private theorem w15_13_31_43_30_h_1 : powLoop 31 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 6045) (s1 := 10752) rfl rfl rfl (by decide) (or_right_true w15_13_31_43_30_h_2) w15_13_31_43_30_t_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_43_30_h_7_pl : PLift (powLoop 31 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 30 2535 4392 4392 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_43_30_h_7 : powLoop 31 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 30 2535 4392 4392 = true := w15_13_31_43_30_h_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_43_30_t_8_pl : PLift (powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 31 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 28 2535 4392 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_43_30_t_8 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 31 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 28 2535 4392 24 = true := w15_13_31_43_30_t_8_pl.down
private theorem w15_13_31_43_30_t_6 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 31 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 29 195 336 24 = true :=
  powLoop_split_eq (k := 28) (m1 := 2535) (s1 := 4392) rfl rfl rfl (by decide) (or_right_true w15_13_31_43_30_h_7) w15_13_31_43_30_t_8
private theorem w15_13_31_43_30 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 31 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_31_43_30_h_1) w15_13_31_43_30_t_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_47_30_h_2_pl : PLift (powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 10 1 49) 30 6045 10752 10752 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_47_30_h_2 : powLoop 47 ((10^21 - 1) / 47 + 1) (walk15 30 10 1 49) 30 6045 10752 10752 = true := w15_13_31_47_30_h_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_47_30_t_3_pl : PLift (powLoop 31 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 29 6045 10752 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_47_30_t_3 : powLoop 31 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 29 6045 10752 336 = true := w15_13_31_47_30_t_3_pl.down
private theorem w15_13_31_47_30_h_1 : powLoop 31 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 6045) (s1 := 10752) rfl rfl rfl (by decide) (or_right_true w15_13_31_47_30_h_2) w15_13_31_47_30_t_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_47_30_t_4_pl : PLift (powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 31 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 29 195 336 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_47_30_t_4 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 31 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 29 195 336 24 = true := w15_13_31_47_30_t_4_pl.down
private theorem w15_13_31_47_30 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 31 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_31_47_30_h_1) w15_13_31_47_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_53_30_pl : PLift (powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 31 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_53_30 : powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 31 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true := w15_13_31_53_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_59_30_pl : PLift (powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 31 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_59_30 : powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 31 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true := w15_13_31_59_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_31_61_30_pl : PLift (powLoop 13 ((10^21 - 1) / 61 + 1) (fun m s => powers 31 ((10^21 - 1) / 61 + 1) m s (fun m s => powers 61 ((10^21 - 1) / 61 + 1) m s (walk15 30 10 1 63))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_31_61_30 : powLoop 13 ((10^21 - 1) / 61 + 1) (fun m s => powers 31 ((10^21 - 1) / 61 + 1) m s (fun m s => powers 61 ((10^21 - 1) / 61 + 1) m s (walk15 30 10 1 63))) 30 15 24 24 = true := w15_13_31_61_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_41_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 295815 536256) 2 43 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_41_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 295815 536256) 2 43 = true := w15_13_37_41_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_41_30_h_3_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 295815 536256) 7 47 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_41_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 295815 536256) 7 47 = true := w15_13_37_41_30_h_3_wo_2_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_41_30_h_3_wo_3_pl : PLift (testOdd (walk15Step 30 9 1 295815 536256) 14 61 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_41_30_h_3_wo_3 : testOdd (walk15Step 30 9 1 295815 536256) 14 61 = true := w15_13_37_41_30_h_3_wo_3_pl.down
private theorem w15_13_37_41_30_h_3_wc_4 : testOdd (walk15Step 30 9 1 295815 536256) 9 43 = true :=
  testOdd_split_eq (a := 2) (b := 7) rfl rfl w15_13_37_41_30_h_3_wo_1 w15_13_37_41_30_h_3_wo_2
private theorem w15_13_37_41_30_h_3_wc_5 : testOdd (walk15Step 30 9 1 295815 536256) 23 43 = true :=
  testOdd_split_eq (a := 9) (b := 14) rfl rfl w15_13_37_41_30_h_3_wc_4 w15_13_37_41_30_h_3_wo_3
private theorem w15_13_37_41_30_h_3 : walk15 30 10 1 43 295815 536256 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_37_41_30_h_3_wc_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_41_30_t_4_pl : PLift (powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 29 295815 536256 12768 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_41_30_t_4 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 29 295815 536256 12768 = true := w15_13_37_41_30_t_4_pl.down
private theorem w15_13_37_41_30_h_2 : powLoop 41 ((10^21 - 1) / 41 + 1) (walk15 30 10 1 43) 30 7215 12768 12768 = true :=
  powLoop_split_eq (k := 29) (m1 := 295815) (s1 := 536256) rfl rfl rfl (by decide) (or_right_true w15_13_37_41_30_h_3) w15_13_37_41_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_41_30_t_5_pl : PLift (powLoop 37 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 29 7215 12768 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_41_30_t_5 : powLoop 37 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 29 7215 12768 336 = true := w15_13_37_41_30_t_5_pl.down
private theorem w15_13_37_41_30_h_1 : powLoop 37 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 7215) (s1 := 12768) rfl rfl rfl (by decide) (or_right_true w15_13_37_41_30_h_2) w15_13_37_41_30_t_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_41_30_h_7_pl : PLift (powLoop 37 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 30 2535 4392 4392 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_41_30_h_7 : powLoop 37 ((10^21 - 1) / 41 + 1) (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43)) 30 2535 4392 4392 = true := w15_13_37_41_30_h_7_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_41_30_t_8_pl : PLift (powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 37 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 28 2535 4392 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_41_30_t_8 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 37 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 28 2535 4392 24 = true := w15_13_37_41_30_t_8_pl.down
private theorem w15_13_37_41_30_t_6 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 37 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 29 195 336 24 = true :=
  powLoop_split_eq (k := 28) (m1 := 2535) (s1 := 4392) rfl rfl rfl (by decide) (or_right_true w15_13_37_41_30_h_7) w15_13_37_41_30_t_8
private theorem w15_13_37_41_30 : powLoop 13 ((10^21 - 1) / 41 + 1) (fun m s => powers 37 ((10^21 - 1) / 41 + 1) m s (fun m s => powers 41 ((10^21 - 1) / 41 + 1) m s (walk15 30 10 1 43))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_37_41_30_h_1) w15_13_37_41_30_t_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_43_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 310245 561792) 8 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_43_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 310245 561792) 8 45 = true := w15_13_37_43_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_43_30_h_3_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 310245 561792) 14 61 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_43_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 310245 561792) 14 61 = true := w15_13_37_43_30_h_3_wo_2_pl.down
private theorem w15_13_37_43_30_h_3_wc_3 : testOdd (walk15Step 30 9 1 310245 561792) 22 45 = true :=
  testOdd_split_eq (a := 8) (b := 14) rfl rfl w15_13_37_43_30_h_3_wo_1 w15_13_37_43_30_h_3_wo_2
private theorem w15_13_37_43_30_h_3 : walk15 30 10 1 45 310245 561792 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_37_43_30_h_3_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_43_30_t_4_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 310245 561792 12768 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_43_30_t_4 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 310245 561792 12768 = true := w15_13_37_43_30_t_4_pl.down
private theorem w15_13_37_43_30_h_2 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 30 7215 12768 12768 = true :=
  powLoop_split_eq (k := 29) (m1 := 310245) (s1 := 561792) rfl rfl rfl (by decide) (or_right_true w15_13_37_43_30_h_3) w15_13_37_43_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_43_30_t_5_pl : PLift (powLoop 37 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 29 7215 12768 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_43_30_t_5 : powLoop 37 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 29 7215 12768 336 = true := w15_13_37_43_30_t_5_pl.down
private theorem w15_13_37_43_30_h_1 : powLoop 37 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 7215) (s1 := 12768) rfl rfl rfl (by decide) (or_right_true w15_13_37_43_30_h_2) w15_13_37_43_30_t_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_43_30_t_6_pl : PLift (powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 37 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 29 195 336 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_43_30_t_6 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 37 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 29 195 336 24 = true := w15_13_37_43_30_t_6_pl.down
private theorem w15_13_37_43_30 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 37 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_37_43_30_h_1) w15_13_37_43_30_t_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_47_30_h_1_pl : PLift (powLoop 37 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 30 195 336 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_47_30_h_1 : powLoop 37 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 30 195 336 336 = true := w15_13_37_47_30_h_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_47_30_t_2_pl : PLift (powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 37 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 29 195 336 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_47_30_t_2 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 37 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 29 195 336 24 = true := w15_13_37_47_30_t_2_pl.down
private theorem w15_13_37_47_30 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 37 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_37_47_30_h_1) w15_13_37_47_30_t_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_53_30_pl : PLift (powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 37 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_53_30 : powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 37 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true := w15_13_37_53_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_59_30_pl : PLift (powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 37 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_59_30 : powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 37 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true := w15_13_37_59_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_37_61_30_pl : PLift (powLoop 13 ((10^21 - 1) / 61 + 1) (fun m s => powers 37 ((10^21 - 1) / 61 + 1) m s (fun m s => powers 61 ((10^21 - 1) / 61 + 1) m s (walk15 30 10 1 63))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_37_61_30 : powLoop 13 ((10^21 - 1) / 61 + 1) (fun m s => powers 37 ((10^21 - 1) / 61 + 1) m s (fun m s => powers 61 ((10^21 - 1) / 61 + 1) m s (walk15 30 10 1 63))) 30 15 24 24 = true := w15_13_37_61_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_41_43_30_h_3_wo_1_pl : PLift (testOdd (walk15Step 30 9 1 343785 620928) 15 45 = true) := ⟨by decide +kernel⟩
theorem w15_13_41_43_30_h_3_wo_1 : testOdd (walk15Step 30 9 1 343785 620928) 15 45 = true := w15_13_41_43_30_h_3_wo_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_41_43_30_h_3_wo_2_pl : PLift (testOdd (walk15Step 30 9 1 343785 620928) 7 75 = true) := ⟨by decide +kernel⟩
theorem w15_13_41_43_30_h_3_wo_2 : testOdd (walk15Step 30 9 1 343785 620928) 7 75 = true := w15_13_41_43_30_h_3_wo_2_pl.down
private theorem w15_13_41_43_30_h_3_wc_3 : testOdd (walk15Step 30 9 1 343785 620928) 22 45 = true :=
  testOdd_split_eq (a := 15) (b := 7) rfl rfl w15_13_41_43_30_h_3_wo_1 w15_13_41_43_30_h_3_wo_2
private theorem w15_13_41_43_30_h_3 : walk15 30 10 1 45 343785 620928 = true :=
  walk15_from_testOdd (by decide) (by decide) (by decide) w15_13_41_43_30_h_3_wc_3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_41_43_30_t_4_pl : PLift (powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 343785 620928 14112 = true) := ⟨by decide +kernel⟩
theorem w15_13_41_43_30_t_4 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 29 343785 620928 14112 = true := w15_13_41_43_30_t_4_pl.down
private theorem w15_13_41_43_30_h_2 : powLoop 43 ((10^21 - 1) / 43 + 1) (walk15 30 10 1 45) 30 7995 14112 14112 = true :=
  powLoop_split_eq (k := 29) (m1 := 343785) (s1 := 620928) rfl rfl rfl (by decide) (or_right_true w15_13_41_43_30_h_3) w15_13_41_43_30_t_4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_41_43_30_t_5_pl : PLift (powLoop 41 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 29 7995 14112 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_41_43_30_t_5 : powLoop 41 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 29 7995 14112 336 = true := w15_13_41_43_30_t_5_pl.down
private theorem w15_13_41_43_30_h_1 : powLoop 41 ((10^21 - 1) / 43 + 1) (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45)) 30 195 336 336 = true :=
  powLoop_split_eq (k := 29) (m1 := 7995) (s1 := 14112) rfl rfl rfl (by decide) (or_right_true w15_13_41_43_30_h_2) w15_13_41_43_30_t_5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_41_43_30_t_6_pl : PLift (powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 41 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 29 195 336 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_41_43_30_t_6 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 41 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 29 195 336 24 = true := w15_13_41_43_30_t_6_pl.down
private theorem w15_13_41_43_30 : powLoop 13 ((10^21 - 1) / 43 + 1) (fun m s => powers 41 ((10^21 - 1) / 43 + 1) m s (fun m s => powers 43 ((10^21 - 1) / 43 + 1) m s (walk15 30 10 1 45))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_41_43_30_h_1) w15_13_41_43_30_t_6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_41_47_30_h_1_pl : PLift (powLoop 41 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 30 195 336 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_41_47_30_h_1 : powLoop 41 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 30 195 336 336 = true := w15_13_41_47_30_h_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_41_47_30_t_2_pl : PLift (powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 41 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 29 195 336 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_41_47_30_t_2 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 41 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 29 195 336 24 = true := w15_13_41_47_30_t_2_pl.down
private theorem w15_13_41_47_30 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 41 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_41_47_30_h_1) w15_13_41_47_30_t_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_41_53_30_pl : PLift (powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 41 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_41_53_30 : powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 41 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true := w15_13_41_53_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_41_59_30_pl : PLift (powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 41 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_41_59_30 : powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 41 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true := w15_13_41_59_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_43_47_30_h_1_pl : PLift (powLoop 43 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 30 195 336 336 = true) := ⟨by decide +kernel⟩
theorem w15_13_43_47_30_h_1 : powLoop 43 ((10^21 - 1) / 47 + 1) (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49)) 30 195 336 336 = true := w15_13_43_47_30_h_1_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_43_47_30_t_2_pl : PLift (powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 43 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 29 195 336 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_43_47_30_t_2 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 43 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 29 195 336 24 = true := w15_13_43_47_30_t_2_pl.down
private theorem w15_13_43_47_30 : powLoop 13 ((10^21 - 1) / 47 + 1) (fun m s => powers 43 ((10^21 - 1) / 47 + 1) m s (fun m s => powers 47 ((10^21 - 1) / 47 + 1) m s (walk15 30 10 1 49))) 30 15 24 24 = true :=
  powLoop_split_eq (k := 29) (m1 := 195) (s1 := 336) rfl rfl rfl (by decide) (or_right_true w15_13_43_47_30_h_1) w15_13_43_47_30_t_2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_43_53_30_pl : PLift (powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 43 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_43_53_30 : powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 43 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true := w15_13_43_53_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_43_59_30_pl : PLift (powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 43 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_43_59_30 : powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 43 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true := w15_13_43_59_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_47_53_30_pl : PLift (powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 47 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_47_53_30 : powLoop 13 ((10^21 - 1) / 53 + 1) (fun m s => powers 47 ((10^21 - 1) / 53 + 1) m s (fun m s => powers 53 ((10^21 - 1) / 53 + 1) m s (walk15 30 10 1 55))) 30 15 24 24 = true := w15_13_47_53_30_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def w15_13_47_59_30_pl : PLift (powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 47 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true) := ⟨by decide +kernel⟩
theorem w15_13_47_59_30 : powLoop 13 ((10^21 - 1) / 59 + 1) (fun m s => powers 47 ((10^21 - 1) / 59 + 1) m s (fun m s => powers 59 ((10^21 - 1) / 59 + 1) m s (walk15 30 10 1 61))) 30 15 24 24 = true := w15_13_47_59_30_pl.down

private theorem all_walks_ok : ∀ c ∈ casesH3, ∀ z ∈ c.g6,
    powers c.p3 ((10^21 - 1) / c.p5 + 1) 15 24 (fun m s =>
      powers c.p4 ((10^21 - 1) / c.p5 + 1) m s (fun m s =>
        powers c.p5 ((10^21 - 1) / c.p5 + 1) m s (walk15 z 10 1 (c.p5 + 2)))) = true := by
  intro c hc
  simp only [casesH3, casesH3_c0, casesH3_c1, casesH3_c2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_23_31_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_23_37_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_23_41_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_23_43_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_23_47_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_23_53_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_23_59_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_23_61_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_23_67_30
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp at hz
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_31_37_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_31_41_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_31_43_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_31_47_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_31_53_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_31_59_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_31_61_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_37_41_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_37_43_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_37_47_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_37_53_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_37_59_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_37_61_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_41_43_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_41_47_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_41_53_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_41_59_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_43_47_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_43_53_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_43_59_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_47_53_30
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact w15_13_47_59_30

private theorem solve_H3_H1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H3_R1.H1 := by
  intro b q hv3 h5b hv5 hn7b hn11b h13b h17or19 hb hq hq3 hcop largest n hnlt hodd hab hdef h3n h5c E P R G hnot hE0 h30 hmod12 hcert
  dsimp only [n, E, P, R, G] at hnlt hodd hab hdef h3n h5c hnot hE0 h30 hmod12 hcert ⊢
  by_contra hgoal
  have hnot_n := no_sum_of_no_filter hE0 hgoal
  have hb_pos : 0 < b := Nat.zero_lt_of_lt hb
  have hq_pos : 0 < q := hq.pos
  obtain ⟨xs, hcoords, htail, hsingle, h15b⟩ := extract_15_coords hv3 h5b hv5 hb hq largest hodd h3n
  obtain ⟨h15_num, h24_sig, bs, hbs, hb_eq, hsig_b⟩ := cofactor_facts_15 hb hq hcop largest h5b hcoords
  have h2bP := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.two_le_gap b q hv3 h15b hv5 hb_pos hq3 hdef
  have hE_eq := excess_toNat_eq hE0
  have h13mem : (13, (b * q).factorization 13) ∈ xs := by
    have h : (13, (b * q).factorization 13) ∈ primeCoordinates (b * q) :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left h13b _, (Nat.mul_pos hb_pos hq_pos).ne'⟩, rfl⟩
    rw [hcoords] at h
    rcases List.mem_cons.mp h with h | h
    · exact absurd (congrArg Prod.fst h) (by simp)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
  clear h5b h3n h15b h13b
  have hlen_xs : 3 ≤ xs.length := by
    have hcard := primeCoordinates_length (b * q)
    rw [hcoords] at hcard; simp only [List.length_cons] at hcard; omega
  cases bs with
  | nil => simp [hbs] at hlen_xs
  | cons x3 bs1 =>
    obtain ⟨p3, e3⟩ := x3
    have hfit3 : TailFits 7 ((p3, e3) :: (bs1 ++ [(q, 1)])) := by simpa [hbs] using htail
    have hp3_pr : p3.Prime := hfit3.2.2.1
    have he3 : 1 ≤ e3 := hfit3.2.2.2.2.1
    have hp3_eq : p3 = 13 := by
      have hne7 : p3 ≠ 7 := fun h => by subst h; apply hn7b; rw [hb_eq, number_cons]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 7 (by omega)) _) _
      have hne11 : p3 ≠ 11 := fun h => by subst h; apply hn11b; rw [hb_eq, number_cons]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 11 (by omega)) _) _
      have hne9 : p3 ≠ 9 := fun h => by subst h; exact absurd hp3_pr (by decide)
      obtain ⟨k, hk⟩ := hfit3.2.2.2.1
      rw [hbs, List.cons_append] at h13mem
      rcases List.mem_cons.mp h13mem with h | h
      · exact (congrArg Prod.fst h).symm
      · have hsorted := primeCoordinates_pairwise (b * q)
        rw [hcoords, hbs, List.cons_append] at hsorted
        have hlt := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 _ h
        dsimp only at hlt; have := hfit3.1; omega
    subst hp3_eq
    cases bs1 with
    | nil => simp [hbs] at hlen_xs
    | cons x4 bs2 =>
      obtain ⟨p4, e4⟩ := x4
      have hfit4 : TailFits 15 ((p4, e4) :: (bs2 ++ [(q, 1)])) := hfit3.2.2.2.2.2
      have hp4_pr : p4.Prime := hfit4.2.2.1
      have he4 : 1 ≤ e4 := hfit4.2.2.2.2.1
      have hp4_ge17 : 17 ≤ p4 := by
        obtain ⟨k, hk⟩ := hfit4.2.2.2.1
        have h15 : p4 ≠ 15 := fun h => by subst h; exact absurd hp4_pr (by decide)
        have := hfit4.1; omega
      have hfit_after4 : TailFits (p4 + 2) (bs2 ++ [(q, 1)]) := hfit4.2.2.2.2.2
      have hab_raw : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp hab
      rw [h24_sig, h15_num, hbs, List.cons_append, List.cons_append] at hab_raw
      have h5_4 : 5 * number ((13, e3) :: (p4, e4) :: (bs2 ++ [(q, 1)])) <
          4 * divisorSum ((13, e3) :: (p4, e4) :: (bs2 ++ [(q, 1)])) := by omega
      have hcap_13 : number ((13, e3) :: (p4, e4) :: (bs2 ++ [(q, 1)])) ≤ 66666666666666666666 := by
        rw [h15_num, hbs, List.cons_append, List.cons_append] at hnlt; omega
      have hpos_13 : 0 < number ((13, e3) :: (p4, e4) :: (bs2 ++ [(q, 1)])) := tail_pos hfit3
      -- Prove bs2 != [] (5-prime n is impossible for 13 | b)!
      cases bs2 with
      | nil =>
        simp only [List.nil_append, number, List.map_nil, List.prod_nil, mul_one,
          divisorSum, List.map_cons, List.prod_cons, powerSum, Nat.zero_add, pow_one] at h5_4
        rw [show 13 ^ e3 * (p4 ^ e4 * q) = 13 ^ e3 * p4 ^ e4 * q by ring,
          show powerSum 13 e3 * (powerSum p4 e4 * (1 + q)) = powerSum 13 e3 * powerSum p4 e4 * (1 + q) by ring] at h5_4
        exact no_5prime_2 (A := 5) (B := 4) (p3 := 13) (p4 := p4) (q := q) (p3_lo := 13) (p4_lo := 17) (q_lo := 19) (by decide) le_rfl hp4_ge17 (by decide) (by decide) (by have := hfit_after4.1; omega) (by decide) h5_4
      | cons x5 bs3 =>
        obtain ⟨p5, e5⟩ := x5
        simp only [List.cons_append] at hfit_after4 h5_4 hcap_13 hpos_13
        have hp5_pr : p5.Prime := hfit_after4.2.2.1
        have he5 : 1 ≤ e5 := hfit_after4.2.2.2.2.1
        have h45 : p4 + 2 ≤ p5 := hfit_after4.1
        have hfit_after5 : TailFits (p5 + 2) (bs3 ++ [(q, 1)]) := hfit_after4.2.2.2.2.2
        have hb_eq3 : b = 15 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * number bs3 := by
          rw [hb_eq, number_cons, number_cons, number_cons]; ring
        have hsig_b3 : ArithmeticFunction.sigma 1 b = 24 * powerSum 13 e3 * powerSum p4 e4 * powerSum p5 e5 * divisorSum bs3 := by
          rw [hsig_b]; change 24 * (powerSum 13 e3 * (powerSum p4 e4 * (powerSum p5 e5 * divisorSum bs3))) = _; ring
        have hlen10 : bs3.length + 1 ≤ 10 := by
          by_contra! hbig
          have h1 : 15 * 13 * 17 * 19 * pMin 21 11 ≤ b * q := by
            rw [h15_num, hbs, List.cons_append, List.cons_append, List.cons_append,
              number_cons, number_cons, number_cons]
            have h3le : 13 ≤ 13 ^ e3 := Nat.le_self_pow (by omega) 13
            have h4le : 17 ≤ p4 ^ e4 := hp4_ge17.trans (Nat.le_self_pow (by omega) p4)
            have h5le : 19 ≤ p5 ^ e5 := (by omega : 19 ≤ p5).trans (Nat.le_self_pow (by omega) p5)
            have hpm := (pMin_mono_length (by decide : 1 ≤ 21) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega : 11 ≤ (bs3 ++ [(q, 1)]).length)).trans
              (pMin_le (tailFits_mono (by omega : 21 ≤ p5 + 2) hfit_after5))
            have ha : 15 * 13 * 17 * 19 ≤ 15 * (13 ^ e3 * (p4 ^ e4 * p5 ^ e5)) := by
              have := Nat.mul_le_mul_left 15 (Nat.mul_le_mul h3le (Nat.mul_le_mul h4le h5le)); linarith only [this]
            have hb' := Nat.mul_le_mul ha hpm
            linarith only [hb', show 15 * (13 ^ e3 * (p4 ^ e4 * p5 ^ e5)) * number (bs3 ++ [(q, 1)]) = 15 * (13 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * number (bs3 ++ [(q, 1)])))) by ring]
          exact absurd (pmin_h3_len.trans h1) hnlt.not_ge
        have hp4_cond : p4 = 17 ∨ p4 ≠ 19 := by
          rcases h17or19 with h17b | hn19b
          · left
            have h17m : (17, (b * q).factorization 17) ∈ (p4, e4) :: (p5, e5) :: (bs3 ++ [(q, 1)]) := by
              have h : (17, (b * q).factorization 17) ∈ primeCoordinates (b * q) :=
                mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left h17b _, (Nat.mul_pos hb_pos hq_pos).ne'⟩, rfl⟩
              rw [hcoords, hbs, List.cons_append, List.cons_append, List.cons_append] at h
              rcases List.mem_cons.mp h with h | h
              · exact absurd (congrArg Prod.fst h) (by simp)
              · rcases List.mem_cons.mp h with h | h
                · exact absurd (congrArg Prod.fst h) (by simp)
                · rcases List.mem_cons.mp h with h | h
                  · exact absurd (congrArg Prod.fst h) (by simp)
                  · exact h
            rcases List.mem_cons.mp h17m with h | h
            · exact (congrArg Prod.fst h).symm
            · have hsorted := primeCoordinates_pairwise (b * q)
              rw [hcoords, hbs, List.cons_append, List.cons_append, List.cons_append] at hsorted
              have hlt := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 _ h
              dsimp only at hlt; omega
          · right
            intro h; subst h; apply hn19b
            rw [hb_eq3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 19 (by omega)) _) _) _
        have hp4_lt53 : p4 < 53 := by
          by_contra! hbig
          have hw := window2 (by decide : 0 < 4) (by decide : Nat.Prime 13) hp4_pr he3 he4
            (by simp : 1 ≤ ((p5, e5) :: (bs3 ++ [(q, 1)])).length)
            (by simp only [List.length_cons, List.length_append, List.length_nil]; omega : ((p5, e5) :: (bs3 ++ [(q, 1)])).length < 12)
            hpos_13 hcap_13 h5_4 (by decide : 1 < 13) (by decide : 1 < 53) (by decide : 1 < 55)
            le_rfl hbig (tailFits_mono (by omega) hfit_after4)
          rw [no_p4_ge53] at hw; exact Bool.false_ne_true hw
        have hp5_lt83 : p5 < 83 := by
          by_contra! hbig
          have hw := window3 (by decide : 0 < 4) (by decide : Nat.Prime 13) hp4_pr hp5_pr he3 he4 he5
            (by simp : 1 ≤ (bs3 ++ [(q, 1)]).length)
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega : (bs3 ++ [(q, 1)]).length < 11)
            hpos_13 hcap_13 h5_4 (by decide : 1 < 13) (by decide : 1 < 17) (by decide : 1 < 83) (by decide : 1 < 85)
            le_rfl hp4_ge17 hbig (tailFits_mono (by omega) hfit_after5)
          rw [no_p5_ge83] at hw; exact Bool.false_ne_true hw
        have hw := window3 (by decide : 0 < 4) (by decide : Nat.Prime 13) hp4_pr hp5_pr he3 he4 he5
          (by simp : 1 ≤ (bs3 ++ [(q, 1)]).length)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega : (bs3 ++ [(q, 1)]).length < 11)
          hpos_13 hcap_13 h5_4 (by decide : 1 < 13) (by omega : 1 < p4) (by omega : 1 < p5) (by omega : 1 < p5 + 2)
          le_rfl le_rfl le_rfl hfit_after5
        have hpair_in := unpack_all2 cand_h3_ok hp4_lt53 hp5_lt83 (by simp [hp4_ge17, hp4_cond, isPrimeSmall_of_prime hp4_pr]) (by simp [h45, isPrimeSmall_of_prime hp5_pr, hw])
        obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.mp hpair_in
        have hc_p4 : c.p4 = p4 := congrArg Prod.fst hc_eq
        have hc_p5 : c.p5 = p5 := congrArg Prod.snd hc_eq
        have hc_p3 : c.p3 = 13 := by
          have hall : ∀ x ∈ casesH3, x.p3 = 13 := by decide +kernel
          exact hall c hc_mem
        have hc_ok := List.all_eq_true.mp casesH3_ok c hc_mem
        have hzg6 := checkBase3_sound (e3 := e3) (e4 := e4) (e5 := e5) hc_ok (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          (hc_p3.symm ▸ (by decide : Nat.Prime 13)) (by omega)
          (hc_p4.symm ▸ hp4_pr) (by omega) (hc_p5.symm ▸ hp5_pr) (by omega)
          he3 he4 he5 hb_pos hq hcop
          (by rw [hc_p3, hc_p4, hc_p5]; exact hb_eq3)
          (by rw [hc_p3, hc_p4, hc_p5]; exact hsig_b3)
          (by rw [hc_p5]; exact hfit_after5) hlen10 hnlt hab hdef h2bP hnot h30 hmod12 hcert
        have hw_ok := all_walks_ok c hc_mem _ hzg6
        rw [hc_p3, hc_p4, hc_p5] at hw_ok
        have hz_lt : ((ArithmeticFunction.sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)).toNat < 200 := by
          have hall : ∀ x ∈ casesH3, ∀ z ∈ x.g6, z < 200 := by decide +kernel
          exact hall c hc_mem _ hzg6
        rw [hbs, List.cons_append, List.cons_append, List.cons_append] at h15_num h24_sig hsingle
        exact finish_walk3 (k := 10) (minRem := 1) (qmin := p5 + 2) (by decide : Nat.Prime 13) hp4_pr hp5_pr (by decide) (by omega) h45 le_rfl
          he3 he4 he5 h15_num h24_sig hfit_after5 hsingle hnlt h30 hz_lt hE_eq hnot_n hlen10 (by simp) hw_ok

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H3_R1.H1 := OMA.ThreeHighSingle.solve_H3_H1
