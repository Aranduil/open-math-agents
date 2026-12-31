import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1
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

private def casesH2a_c0 : List Base2Case := [
  ⟨11, 13, 1, 21, 23, [1, 3, 5, 11, 13, 15, 33, 39], [55, 65, 143, 165, 195, 429, 715], [1, 3, 5, 13], [1, 3, 5, 11, 15]⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def casesH2a_ok0_pl : PLift (casesH2a_c0.all (checkBase2 30 2 23000000 11) = true) := ⟨by decide +kernel⟩
theorem casesH2a_ok0 : casesH2a_c0.all (checkBase2 30 2 23000000 11) = true := casesH2a_ok0_pl.down

private def casesH2a : List Base2Case := casesH2a_c0

private theorem casesH2a_ok : casesH2a.all (checkBase2 30 2 23000000 11) = true := casesH2a_ok0

private def casesH2b_c0 : List Base3Case := [
  ⟨11, 17, 19, 24, 30, 32, [1, 3, 5, 11, 15, 17, 19, 33, 51, 55, 57, 85], [95, 165, 187, 209, 255, 285, 323, 561, 627, 935, 969, 1045, 1615, 2805, 3135, 3553, 4845, 10659, 17765], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 23, 24, 30, 36, [1, 3, 5, 11, 15, 17, 23, 33, 51, 55, 69, 85], [115, 165, 187, 253, 255, 345, 391, 561, 759, 935, 1173, 1265, 1955, 2805, 3795, 4301, 5865, 12903, 21505], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 29, 24, 30, 42, [1, 3, 5, 11, 15, 17, 29, 33, 51, 55, 85, 87, 145], [165, 187, 255, 319, 435, 493, 561, 935, 957, 1479, 1595, 2465, 2805, 4785, 5423, 7395, 16269, 27115], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 31, 24, 30, 44, [1, 3, 5, 11, 15, 17, 31, 33, 51, 55, 85, 93, 155], [165, 187, 255, 341, 465, 527, 561, 935, 1023, 1581, 1705, 2635, 2805, 5115, 5797, 7905, 17391, 28985], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 37, 24, 30, 50, [1, 3, 5, 11, 15, 17, 33, 37, 51, 55, 85, 111], [165, 185, 187, 255, 407, 555, 561, 629, 935, 1221, 1887, 2035, 2805, 3145, 6105, 6919, 9435, 20757, 34595], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 41, 24, 30, 54, [1, 3, 5, 11, 15, 17, 33, 41, 51, 55, 85, 123], [165, 187, 205, 255, 451, 561, 615, 697, 935, 1353, 2091, 2255, 2805, 3485, 6765, 7667, 10455, 23001, 38335], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 43, 24, 30, 56, [1, 3, 5, 11, 15, 17, 33, 43, 51, 55, 85, 129], [165, 187, 215, 255, 473, 561, 645, 731, 935, 1419, 2193, 2365, 2805, 3655, 7095, 8041, 10965, 24123, 40205], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 47, 24, 30, 60, [1, 3, 5, 11, 15, 17, 33, 47, 51, 55, 85, 141], [165, 187, 235, 255, 517, 561, 705, 799, 935, 1551, 2397, 2585, 2805, 3995, 7755, 8789, 11985, 26367, 43945], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 53, 24, 30, 66, [1, 3, 5, 11, 15, 17, 33, 51, 53, 55, 85, 159], [165, 187, 255, 265, 561, 583, 795, 901, 935, 1749, 2703, 2805, 2915, 4505, 8745, 9911, 13515, 29733, 49555], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 59, 24, 30, 72, [1, 3, 5, 11, 15, 17, 33, 51, 55, 59, 85, 165], [177, 187, 255, 295, 561, 649, 885, 935, 1003, 1947, 2805, 3009, 3245, 5015, 9735, 11033, 15045, 33099, 55165], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33, 51], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 61, 24, 30, 74, [1, 3, 5, 11, 15, 17, 33, 51, 55, 61, 85, 165], [183, 187, 255, 305, 561, 671, 915, 935, 1037, 2013, 2805, 3111, 3355, 5185, 10065, 11407, 15555, 34221, 57035], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 67, 24, 30, 80, [1, 3, 5, 11, 15, 17, 33, 51, 55, 67, 85, 165], [187, 201, 255, 335, 561, 737, 935, 1005, 1139, 2211, 2805, 3417, 3685, 5695, 11055, 12529, 17085, 37587, 62645], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 71, 24, 30, 84, [1, 3, 5, 11, 15, 17, 33, 51, 55, 71, 85, 165], [187, 213, 255, 355, 561, 781, 935, 1065, 1207, 2343, 2805, 3621, 3905, 6035, 11715, 13277, 18105, 39831, 66385], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33, 51], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 73, 24, 30, 86, [1, 3, 5, 11, 15, 17, 33, 51, 55, 73, 85, 165], [187, 219, 255, 365, 561, 803, 935, 1095, 1241, 2409, 2805, 3723, 4015, 6205, 12045, 13651, 18615, 40953, 68255], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33, 51], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 79, 24, 30, 92, [1, 3, 5, 11, 15, 17, 33, 51, 55, 79, 85, 165], [187, 237, 255, 395, 561, 869, 935, 1185, 1343, 2607, 2805, 4029, 4345, 6715, 13035, 14773, 20145, 44319, 73865], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33, 51], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 83, 24, 30, 96, [1, 3, 5, 11, 15, 17, 33, 51, 55, 83, 85, 165], [187, 249, 255, 415, 561, 913, 935, 1245, 1411, 2739, 2805, 4233, 4565, 7055, 13695, 15521, 21165, 46563, 77605], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33, 51], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 89, 24, 30, 102, [1, 3, 5, 11, 15, 17, 33, 51, 55, 85, 89, 165], [187, 255, 267, 445, 561, 935, 979, 1335, 1513, 2805, 2937, 4539, 4895, 7565, 14685, 16643, 22695, 49929, 83215], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33, 51], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 97, 24, 30, 110, [1, 3, 5, 11, 15, 17, 33, 51, 55, 85, 97, 165], [187, 255, 291, 485, 561, 935, 1067, 1455, 1649, 2805, 3201, 4947, 5335, 8245, 16005, 18139, 24735, 54417, 90695], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33, 51], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 101, 24, 30, 114, [1, 3, 5, 11, 15, 17, 33, 51, 55, 85, 101, 165], [187, 255, 303, 505, 561, 935, 1111, 1515, 1717, 2805, 3333, 5151, 5555, 8585, 16665, 18887, 25755, 56661, 94435], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33, 51], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 17, 103, 24, 30, 116, [1, 3, 5, 11, 15, 17, 33, 51, 55, 85, 103, 165], [187, 255, 309, 515, 561, 935, 1133, 1545, 1751, 2805, 3399, 5253, 5665, 8755, 16995, 19261, 26265, 57783, 96305], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 17, 33, 51], [], [1, 3, 5, 11, 15, 33, 55]⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def casesH2b_ok0_pl : PLift (casesH2b_c0.all (checkBase3 126 2 23000000 10) = true) := ⟨by decide +kernel⟩
theorem casesH2b_ok0 : casesH2b_c0.all (checkBase3 126 2 23000000 10) = true := casesH2b_ok0_pl.down

private def casesH2b_c1 : List Base3Case := [
  ⟨11, 19, 23, 24, 32, 36, [1, 3, 5, 11, 15, 19, 23, 33, 55, 57, 69, 95], [115, 165, 209, 253, 285, 345, 437, 627, 759, 1045, 1265, 1311, 2185, 3135, 3795, 4807, 6555, 14421, 24035], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 29, 24, 32, 42, [1, 3, 5, 11, 15, 19, 29, 33, 55, 57, 87, 95], [145, 165, 209, 285, 319, 435, 551, 627, 957, 1045, 1595, 1653, 2755, 3135, 4785, 6061, 8265, 18183, 30305], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 31, 24, 32, 44, [1, 3, 5, 11, 15, 19, 31, 33, 55, 57, 93, 95], [155, 165, 209, 285, 341, 465, 589, 627, 1023, 1045, 1705, 1767, 2945, 3135, 5115, 6479, 8835, 19437, 32395], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 37, 24, 32, 50, [1, 3, 5, 11, 15, 19, 33, 37, 55, 57, 95, 111], [165, 185, 209, 285, 407, 555, 627, 703, 1045, 1221, 2035, 2109, 3135, 3515, 6105, 7733, 10545, 23199, 38665], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 41, 24, 32, 54, [1, 3, 5, 11, 15, 19, 33, 41, 55, 57, 95, 123], [165, 205, 209, 285, 451, 615, 627, 779, 1045, 1353, 2255, 2337, 3135, 3895, 6765, 8569, 11685, 25707, 42845], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 43, 24, 32, 56, [1, 3, 5, 11, 15, 19, 33, 43, 55, 57, 95, 129], [165, 209, 215, 285, 473, 627, 645, 817, 1045, 1419, 2365, 2451, 3135, 4085, 7095, 8987, 12255, 26961, 44935], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 47, 24, 32, 60, [1, 3, 5, 11, 15, 19, 33, 47, 55, 57, 95, 141], [165, 209, 235, 285, 517, 627, 705, 893, 1045, 1551, 2585, 2679, 3135, 4465, 7755, 9823, 13395, 29469, 49115], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 53, 24, 32, 66, [1, 3, 5, 11, 15, 19, 33, 53, 55, 57, 95, 159], [165, 209, 265, 285, 583, 627, 795, 1007, 1045, 1749, 2915, 3021, 3135, 5035, 8745, 11077, 15105, 33231, 55385], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 59, 24, 32, 72, [1, 3, 5, 11, 15, 19, 33, 55, 57, 59, 95, 165], [177, 209, 285, 295, 627, 649, 885, 1045, 1121, 1947, 3135, 3245, 3363, 5605, 9735, 12331, 16815, 36993, 61655], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 61, 24, 32, 74, [1, 3, 5, 11, 15, 19, 33, 55, 57, 61, 95, 165], [183, 209, 285, 305, 627, 671, 915, 1045, 1159, 2013, 3135, 3355, 3477, 5795, 10065, 12749, 17385, 38247, 63745], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 67, 24, 32, 80, [1, 3, 5, 11, 15, 19, 33, 55, 57, 67, 95, 165], [201, 209, 285, 335, 627, 737, 1005, 1045, 1273, 2211, 3135, 3685, 3819, 6365, 11055, 14003, 19095, 42009, 70015], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 71, 24, 32, 84, [1, 3, 5, 11, 15, 19, 33, 55, 57, 71, 95, 165], [209, 213, 285, 355, 627, 781, 1045, 1065, 1349, 2343, 3135, 3905, 4047, 6745, 11715, 14839, 20235, 44517, 74195], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 73, 24, 32, 86, [1, 3, 5, 11, 15, 19, 33, 55, 57, 73, 95, 165], [209, 219, 285, 365, 627, 803, 1045, 1095, 1387, 2409, 3135, 4015, 4161, 6935, 12045, 15257, 20805, 45771, 76285], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 79, 24, 32, 92, [1, 3, 5, 11, 15, 19, 33, 55, 57, 79, 95, 165], [209, 237, 285, 395, 627, 869, 1045, 1185, 1501, 2607, 3135, 4345, 4503, 7505, 13035, 16511, 22515, 49533, 82555], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 83, 24, 32, 96, [1, 3, 5, 11, 15, 19, 33, 55, 57, 83, 95, 165], [209, 249, 285, 415, 627, 913, 1045, 1245, 1577, 2739, 3135, 4565, 4731, 7885, 13695, 17347, 23655, 52041, 86735], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 19, 89, 24, 32, 102, [1, 3, 5, 11, 15, 19, 33, 55, 57, 89, 95, 165], [209, 267, 285, 445, 627, 979, 1045, 1335, 1691, 2937, 3135, 4895, 5073, 8455, 14685, 18601, 25365, 55803, 93005], [1, 3, 5, 15], [1, 3, 5, 11, 15], [1, 3, 5, 11, 15, 19, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 29, 24, 59, 54, [1, 3, 5, 11, 15, 23, 29, 33, 55, 69, 87, 115], [145, 165, 253, 319, 345, 435, 667, 759, 957, 1265, 1595, 2001, 3335, 3795, 4785, 7337, 10005, 22011, 36685], [1, 3, 5, 15], [1, 3, 5, 11, 15, 29], [1, 3, 5, 11, 15, 23, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 31, 24, 48, 56, [1, 3, 5, 11, 15, 23, 31, 33, 55, 69, 93, 115], [155, 165, 253, 341, 345, 465, 713, 759, 1023, 1265, 1705, 2139, 3565, 3795, 5115, 7843, 10695, 23529, 39215], [1, 3, 5, 15], [1, 3, 5, 11, 15, 31, 33], [1, 3, 5, 11, 15, 23, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 37, 24, 48, 62, [1, 3, 5, 11, 15, 23, 33, 37, 55, 69, 111, 115], [165, 185, 253, 345, 407, 555, 759, 851, 1221, 1265, 2035, 2553, 3795, 4255, 6105, 9361, 12765, 28083, 46805], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 41, 24, 48, 66, [1, 3, 5, 11, 15, 23, 33, 41, 55, 69, 115, 123], [165, 205, 253, 345, 451, 615, 759, 943, 1265, 1353, 2255, 2829, 3795, 4715, 6765, 10373, 14145, 31119, 51865], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def casesH2b_ok1_pl : PLift (casesH2b_c1.all (checkBase3 126 2 23000000 10) = true) := ⟨by decide +kernel⟩
theorem casesH2b_ok1 : casesH2b_c1.all (checkBase3 126 2 23000000 10) = true := casesH2b_ok1_pl.down

private def casesH2b_c2 : List Base3Case := [
  ⟨11, 23, 43, 24, 48, 68, [1, 3, 5, 11, 15, 23, 33, 43, 55, 69, 115, 129], [165, 215, 253, 345, 473, 645, 759, 989, 1265, 1419, 2365, 2967, 3795, 4945, 7095, 10879, 14835, 32637, 54395], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 47, 24, 48, 72, [1, 3, 5, 11, 15, 23, 33, 47, 55, 69, 115, 141], [165, 235, 253, 345, 517, 705, 759, 1081, 1265, 1551, 2585, 3243, 3795, 5405, 7755, 11891, 16215, 35673, 59455], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 53, 24, 48, 78, [1, 3, 5, 11, 15, 23, 33, 53, 55, 69, 115, 159], [165, 253, 265, 345, 583, 759, 795, 1219, 1265, 1749, 2915, 3657, 3795, 6095, 8745, 13409, 18285, 40227, 67045], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 59, 24, 48, 84, [1, 3, 5, 11, 15, 23, 33, 55, 59, 69, 115, 165], [177, 253, 295, 345, 649, 759, 885, 1265, 1357, 1947, 3245, 3795, 4071, 6785, 9735, 14927, 20355, 44781, 74635], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 61, 24, 48, 86, [1, 3, 5, 11, 15, 23, 33, 55, 61, 69, 115, 165], [183, 253, 305, 345, 671, 759, 915, 1265, 1403, 2013, 3355, 3795, 4209, 7015, 10065, 15433, 21045, 46299, 77165], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 67, 24, 48, 92, [1, 3, 5, 11, 15, 23, 33, 55, 67, 69, 115, 165], [201, 253, 335, 345, 737, 759, 1005, 1265, 1541, 2211, 3685, 3795, 4623, 7705, 11055, 16951, 23115, 50853, 84755], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 71, 24, 48, 96, [1, 3, 5, 11, 15, 23, 33, 55, 69, 71, 115, 165], [213, 253, 345, 355, 759, 781, 1065, 1265, 1633, 2343, 3795, 3905, 4899, 8165, 11715, 17963, 24495, 53889, 89815], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 73, 24, 48, 98, [1, 3, 5, 11, 15, 23, 33, 55, 69, 73, 115, 165], [219, 253, 345, 365, 759, 803, 1095, 1265, 1679, 2409, 3795, 4015, 5037, 8395, 12045, 18469, 25185, 55407, 92345], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 23, 79, 24, 48, 104, [1, 3, 5, 11, 15, 23, 33, 55, 69, 79, 115, 165], [237, 253, 345, 395, 759, 869, 1185, 1265, 1817, 2607, 3795, 4345, 5451, 9085, 13035, 19987, 27255, 59961, 99935], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 23, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 31, 24, 57, 59, [1, 3, 5, 11, 15, 29, 31, 33, 55, 87, 93, 145], [155, 165, 319, 341, 435, 465, 899, 957, 1023, 1595, 1705, 2697, 4495, 4785, 5115, 9889, 13485, 29667, 49445], [1, 3, 5, 15], [1, 3, 5, 11, 15, 31], [1, 3, 5, 11, 15, 29], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 37, 24, 57, 65, [1, 3, 5, 11, 15, 29, 33, 37, 55, 87, 111, 145], [165, 185, 319, 407, 435, 555, 957, 1073, 1221, 1595, 2035, 3219, 4785, 5365, 6105, 11803, 16095, 35409, 59015], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 29, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 41, 24, 57, 69, [1, 3, 5, 11, 15, 29, 33, 41, 55, 87, 123], [145, 165, 205, 319, 435, 451, 615, 957, 1189, 1353, 1595, 2255, 3567, 4785, 5945, 6765, 13079, 17835, 39237, 65395], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 29, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 43, 24, 57, 71, [1, 3, 5, 11, 15, 29, 33, 43, 55, 87, 129], [145, 165, 215, 319, 435, 473, 645, 957, 1247, 1419, 1595, 2365, 3741, 4785, 6235, 7095, 13717, 18705, 41151, 68585], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 29, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 47, 24, 57, 75, [1, 3, 5, 11, 15, 29, 33, 47, 55, 87, 141], [145, 165, 235, 319, 435, 517, 705, 957, 1363, 1551, 1595, 2585, 4089, 4785, 6815, 7755, 14993, 20445, 44979, 74965], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 29, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 53, 24, 57, 81, [1, 3, 5, 11, 15, 29, 33, 53, 55, 87, 145], [159, 165, 265, 319, 435, 583, 795, 957, 1537, 1595, 1749, 2915, 4611, 4785, 7685, 8745, 16907, 23055, 50721, 84535], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 29, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 59, 24, 57, 87, [1, 3, 5, 11, 15, 29, 33, 55, 59, 87, 145], [165, 177, 295, 319, 435, 649, 885, 957, 1595, 1711, 1947, 3245, 4785, 5133, 8555, 9735, 18821, 25665, 56463, 94105], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 29, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 61, 24, 57, 89, [1, 3, 5, 11, 15, 29, 33, 55, 61, 87, 145], [165, 183, 305, 319, 435, 671, 915, 957, 1595, 1769, 2013, 3355, 4785, 5307, 8845, 10065, 19459, 26535, 58377, 97295], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 29, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 67, 24, 57, 95, [1, 3, 5, 11, 15, 29, 33, 55, 67, 87, 145], [165, 201, 319, 335, 435, 737, 957, 1005, 1595, 1943, 2211, 3685, 4785, 5829, 9715, 11055, 21373, 29145, 64119, 106865], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 29, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 29, 71, 24, 57, 99, [1, 3, 5, 11, 15, 29, 33, 55, 71, 87, 145], [165, 213, 319, 355, 435, 781, 957, 1065, 1595, 2059, 2343, 3905, 4785, 6177, 10295, 11715, 22649, 30885, 67947, 113245], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 29, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 31, 37, 24, 59, 65, [1, 3, 5, 11, 15, 31, 33, 37, 55, 93, 111, 155], [165, 185, 341, 407, 465, 555, 1023, 1147, 1221, 1705, 2035, 3441, 5115, 5735, 6105, 12617, 17205, 37851, 63085], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 31, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def casesH2b_ok2_pl : PLift (casesH2b_c2.all (checkBase3 126 2 23000000 10) = true) := ⟨by decide +kernel⟩
theorem casesH2b_ok2 : casesH2b_c2.all (checkBase3 126 2 23000000 10) = true := casesH2b_ok2_pl.down

private def casesH2b_c3 : List Base3Case := [
  ⟨11, 31, 41, 24, 59, 69, [1, 3, 5, 11, 15, 31, 33, 41, 55, 93, 123], [155, 165, 205, 341, 451, 465, 615, 1023, 1271, 1353, 1705, 2255, 3813, 5115, 6355, 6765, 13981, 19065, 41943, 69905], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 31, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 31, 43, 24, 59, 71, [1, 3, 5, 11, 15, 31, 33, 43, 55, 93, 129], [155, 165, 215, 341, 465, 473, 645, 1023, 1333, 1419, 1705, 2365, 3999, 5115, 6665, 7095, 14663, 19995, 43989, 73315], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 31, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 31, 47, 24, 59, 75, [1, 3, 5, 11, 15, 31, 33, 47, 55, 93, 141], [155, 165, 235, 341, 465, 517, 705, 1023, 1457, 1551, 1705, 2585, 4371, 5115, 7285, 7755, 16027, 21855, 48081, 80135], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 31, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 31, 53, 24, 59, 81, [1, 3, 5, 11, 15, 31, 33, 53, 55, 93, 155], [159, 165, 265, 341, 465, 583, 795, 1023, 1643, 1705, 1749, 2915, 4929, 5115, 8215, 8745, 18073, 24645, 54219, 90365], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 31, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 31, 59, 24, 59, 87, [1, 3, 5, 11, 15, 31, 33, 55, 59, 93, 155], [165, 177, 295, 341, 465, 649, 885, 1023, 1705, 1829, 1947, 3245, 5115, 5487, 9145, 9735, 20119, 27435, 60357, 100595], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 31, 33], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 31, 61, 24, 59, 89, [1, 3, 5, 11, 15, 31, 33, 55, 61, 93, 155], [165, 183, 305, 341, 465, 671, 915, 1023, 1705, 1891, 2013, 3355, 5115, 5673, 9455, 10065, 20801, 28365, 62403, 104005], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 31, 33, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 31, 67, 24, 59, 144, [1, 3, 5, 11, 15, 31, 33, 55, 67, 93, 155], [165, 201, 335, 341, 465, 737, 1005, 1023, 1705, 2077, 2211, 3685, 5115, 6231, 10385, 11055, 22847, 31155, 68541, 114235], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 31, 33, 55, 93], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 37, 41, 24, 65, 69, [1, 3, 5, 11, 15, 33, 37, 41, 55, 111, 123], [165, 185, 205, 407, 451, 555, 615, 1221, 1353, 1517, 2035, 2255, 4551, 6105, 6765, 7585, 16687, 22755, 50061, 83435], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 33, 37], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 37, 43, 24, 65, 71, [1, 3, 5, 11, 15, 33, 37, 43, 55, 111, 129], [165, 185, 215, 407, 473, 555, 645, 1221, 1419, 1591, 2035, 2365, 4773, 6105, 7095, 7955, 17501, 23865, 52503, 87505], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 33, 37], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 37, 47, 24, 65, 75, [1, 3, 5, 11, 15, 33, 37, 47, 55, 111, 141], [165, 185, 235, 407, 517, 555, 705, 1221, 1551, 1739, 2035, 2585, 5217, 6105, 7755, 8695, 19129, 26085, 57387, 95645], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 33, 37], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 37, 53, 24, 65, 81, [1, 3, 5, 11, 15, 33, 37, 53, 55, 111, 159], [165, 185, 265, 407, 555, 583, 795, 1221, 1749, 1961, 2035, 2915, 5883, 6105, 8745, 9805, 21571, 29415, 64713, 107855], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 33, 37], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 37, 59, 24, 65, 87, [1, 3, 5, 11, 15, 33, 37, 55, 59, 111, 165], [177, 185, 295, 407, 555, 649, 885, 1221, 1947, 2035, 2183, 3245, 6105, 6549, 9735, 10915, 24013, 32745, 72039, 120065], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 33, 37], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 37, 61, 24, 65, 144, [1, 3, 5, 11, 15, 33, 37, 55, 61, 111, 165], [183, 185, 305, 407, 555, 671, 915, 1221, 2013, 2035, 2257, 3355, 6105, 6771, 10065, 11285, 24827, 33855, 74481, 124135], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33], [1, 3, 5, 11, 15, 33, 37, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 41, 43, 24, 81, 83, [1, 3, 5, 11, 15, 33, 41, 43, 55, 123, 129], [165, 205, 215, 451, 473, 615, 645, 1353, 1419, 1763, 2255, 2365, 5289, 6765, 7095, 8815, 19393, 26445, 58179, 96965], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 43], [1, 3, 5, 11, 15, 33, 41], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 41, 47, 24, 110, 90, [1, 3, 5, 11, 15, 33, 41, 47, 55, 123, 141], [165, 205, 235, 451, 517, 615, 705, 1353, 1551, 1927, 2255, 2585, 5781, 6765, 7755, 9635, 21197, 28905, 63591, 105985], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 47], [1, 3, 5, 11, 15, 33, 41, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 41, 53, 24, 84, 96, [1, 3, 5, 11, 15, 33, 41, 53, 55, 123, 159], [165, 205, 265, 451, 583, 615, 795, 1353, 1749, 2173, 2255, 2915, 6519, 6765, 8745, 10865, 23903, 32595, 71709, 119515], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 53, 55], [1, 3, 5, 11, 15, 33, 41, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 41, 59, 24, 84, 102, [1, 3, 5, 11, 15, 33, 41, 55, 59, 123, 165], [177, 205, 295, 451, 615, 649, 885, 1353, 1947, 2255, 2419, 3245, 6765, 7257, 9735, 12095, 26609, 36285, 79827, 133045], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 55], [1, 3, 5, 11, 15, 33, 41, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 41, 61, 24, 84, 104, [1, 3, 5, 11, 15, 33, 41, 55, 61, 123, 165], [183, 205, 305, 451, 615, 671, 915, 1353, 2013, 2255, 2501, 3355, 6765, 7503, 10065, 12505, 27511, 37515, 82533, 137555], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 55], [1, 3, 5, 11, 15, 33, 41], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 43, 47, 24, 83, 87, [1, 3, 5, 11, 15, 33, 43, 47, 55, 129, 141], [165, 215, 235, 473, 517, 645, 705, 1419, 1551, 2021, 2365, 2585, 6063, 7095, 7755, 10105, 22231, 30315, 66693, 111155], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 47], [1, 3, 5, 11, 15, 33, 43], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 43, 53, 24, 83, 93, [1, 3, 5, 11, 15, 33, 43, 53, 55, 129, 159], [165, 215, 265, 473, 583, 645, 795, 1419, 1749, 2279, 2365, 2915, 6837, 7095, 8745, 11395, 25069, 34185, 75207, 125345], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 53], [1, 3, 5, 11, 15, 33, 43], [], [1, 3, 5, 11, 15, 33, 55]⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def casesH2b_ok3_pl : PLift (casesH2b_c3.all (checkBase3 126 2 23000000 10) = true) := ⟨by decide +kernel⟩
theorem casesH2b_ok3 : casesH2b_c3.all (checkBase3 126 2 23000000 10) = true := casesH2b_ok3_pl.down

private def casesH2b_c4 : List Base3Case := [
  ⟨11, 43, 59, 24, 83, 99, [1, 3, 5, 11, 15, 33, 43, 55, 59, 129, 165], [177, 215, 295, 473, 645, 649, 885, 1419, 1947, 2365, 2537, 3245, 7095, 7611, 9735, 12685, 27907, 38055, 83721, 139535], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 55, 59], [1, 3, 5, 11, 15, 33, 43], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 43, 61, 24, 126, 144, [1, 3, 5, 11, 15, 33, 43, 55, 61, 129, 165], [183, 215, 305, 473, 645, 671, 915, 1419, 2013, 2365, 2623, 3355, 7095, 7869, 10065, 13115, 28853, 39345, 86559, 144265], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 55, 61], [1, 3, 5, 11, 15, 33, 43, 55, 129], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 47, 53, 24, 93, 99, [1, 3, 5, 11, 15, 33, 47, 53, 55, 141, 159], [165, 235, 265, 517, 583, 705, 795, 1551, 1749, 2491, 2585, 2915, 7473, 7755, 8745, 12455, 27401, 37365, 82203, 137005], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 53, 55], [1, 3, 5, 11, 15, 33, 47, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 47, 59, 24, 93, 105, [1, 3, 5, 11, 15, 33, 47, 55, 59, 141, 165], [177, 235, 295, 517, 649, 705, 885, 1551, 1947, 2585, 2773, 3245, 7755, 8319, 9735, 13865, 30503, 41595, 91509, 152515], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 55], [1, 3, 5, 11, 15, 33, 47, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 47, 61, 24, 93, 107, [1, 3, 5, 11, 15, 33, 47, 55, 61, 141, 165], [183, 235, 305, 517, 671, 705, 915, 1551, 2013, 2585, 2867, 3355, 7755, 8601, 10065, 14335, 31537, 43005, 94611, 157685], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 55], [1, 3, 5, 11, 15, 33, 47], [], [1, 3, 5, 11, 15, 33, 55]⟩,
  ⟨11, 53, 59, 24, 99, 105, [1, 3, 5, 11, 15, 33, 53, 55, 59, 159, 165], [177, 265, 295, 583, 649, 795, 885, 1749, 1947, 2915, 3127, 3245, 8745, 9381, 9735, 15635, 34397, 46905, 103191, 171985], [1, 3, 5, 15], [1, 3, 5, 11, 15, 33, 55], [1, 3, 5, 11, 15, 33, 53, 55], [], [1, 3, 5, 11, 15, 33, 55]⟩
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def casesH2b_ok4_pl : PLift (casesH2b_c4.all (checkBase3 126 2 23000000 10) = true) := ⟨by decide +kernel⟩
theorem casesH2b_ok4 : casesH2b_c4.all (checkBase3 126 2 23000000 10) = true := casesH2b_ok4_pl.down

private def casesH2b : List Base3Case := casesH2b_c0 ++ casesH2b_c1 ++ casesH2b_c2 ++ casesH2b_c3 ++ casesH2b_c4

private theorem casesH2b_ok : casesH2b.all (checkBase3 126 2 23000000 10) = true := by

  unfold casesH2b

  simp only [List.all_append, Bool.and_eq_true]

  exact ⟨⟨⟨⟨casesH2b_ok0, casesH2b_ok1⟩, casesH2b_ok2⟩, casesH2b_ok3⟩, casesH2b_ok4⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def no_p4_ge59_pl : PLift (possible1 25 22 6060606060606060606 12 59 61 = false) := ⟨by decide +kernel⟩
theorem no_p4_ge59 : possible1 25 22 6060606060606060606 12 59 61 = false := no_p4_ge59_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def no_p5_ge105_pl : PLift (possible2 25 22 6060606060606060606 11 17 105 107 = false) := ⟨by decide +kernel⟩
theorem no_p5_ge105 : possible2 25 22 6060606060606060606 11 17 105 107 = false := no_p5_ge105_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def cand_h2b_ok_pl : PLift (((List.range 59).all fun p => !(decide (17 ≤ p) && isPrimeSmall p) || (List.range 105).all fun r => !(decide (p + 2 ≤ r) && isPrimeSmall r && possible2 25 22 6060606060606060606 11 p r (r + 2)) || (casesH2b.map (fun c => (c.p4, c.p5))).contains (p, r)) = true) := ⟨by decide +kernel⟩
theorem cand_h2b_ok : ((List.range 59).all fun p => !(decide (17 ≤ p) && isPrimeSmall p) || (List.range 105).all fun r => !(decide (p + 2 ≤ r) && isPrimeSmall r && possible2 25 22 6060606060606060606 11 p r (r + 2)) || (casesH2b.map (fun c => (c.p4, c.p5))).contains (p, r)) = true := cand_h2b_ok_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pmin_h2a_len_pl : PLift (1000000000000000000000 ≤ 165 * 13 * pMin 15 12) := ⟨by decide +kernel⟩
theorem pmin_h2a_len : 1000000000000000000000 ≤ 165 * 13 * pMin 15 12 := pmin_h2a_len_pl.down
set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
private def pmin_h2b_len_pl : PLift (1000000000000000000000 ≤ 165 * 17 * 19 * pMin 21 11) := ⟨by decide +kernel⟩
theorem pmin_h2b_len : 1000000000000000000000 ≤ 165 * 17 * 19 * pMin 21 11 := pmin_h2b_len_pl.down

private theorem solve_H2 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro b q hv3 h5b hv5 hn7b h11b hb hq hq3 hcop largest n hnlt hodd hab hdef h3n h5c E P R G hnot _hE0 h30 hmod12 hcert
  dsimp only [n, E, P, R, G] at *
  exfalso
  have hb_pos : 0 < b := by omega
  have hq_pos : 0 < q := hq.pos
  obtain ⟨xs, hcoords, htail, _hsingle, h15b⟩ := extract_15_coords hv3 h5b hv5 hb hq largest hodd h3n
  obtain ⟨h15_num, h24_sig, bs, hbs, hb_eq, hsig_b⟩ := cofactor_facts_15 hb hq hcop largest h5b hcoords
  have h2bP := OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.two_le_gap b q hv3 h15b hv5 hb_pos hq3 hdef
  have hlen_xs : 3 ≤ xs.length := by
    have hcard := primeCoordinates_length (b * q)
    rw [hcoords] at hcard; simp only [List.length_cons] at hcard; omega
  have h11mem : (11, (b * q).factorization 11) ∈ xs := by
    have h : (11, (b * q).factorization 11) ∈ primeCoordinates (b * q) :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left h11b _, (Nat.mul_pos hb_pos hq_pos).ne'⟩, rfl⟩
    rw [hcoords] at h
    rcases List.mem_cons.mp h with h | h
    · exact absurd (congrArg Prod.fst h) (by simp)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) (by simp)
      · exact h
  cases bs with
  | nil => simp [hbs] at hlen_xs
  | cons x3 bs1 =>
    obtain ⟨p3, e3⟩ := x3
    have hfit3 : TailFits 7 ((p3, e3) :: (bs1 ++ [(q, 1)])) := by simpa [hbs] using htail
    have hp3_pr : p3.Prime := hfit3.2.2.1
    have he3 : 1 ≤ e3 := hfit3.2.2.2.2.1
    have hp3_ne7 : p3 ≠ 7 := by
      intro h; subst h; apply hn7b
      rw [hb_eq, number_cons]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 7 (by omega)) _) _
    have hp3_eq : p3 = 11 := by
      have hge7 : 7 ≤ p3 := hfit3.1
      obtain ⟨k, hk⟩ := hfit3.2.2.2.1
      have hne9 : p3 ≠ 9 := fun h => by subst h; exact absurd hp3_pr (by decide)
      rw [hbs, List.cons_append] at h11mem
      rcases List.mem_cons.mp h11mem with h | h
      · exact (congrArg Prod.fst h).symm
      · have hsorted := primeCoordinates_pairwise (b * q)
        rw [hcoords, hbs, List.cons_append] at hsorted
        have hlt := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 _ h
        dsimp only at hlt; omega
    subst hp3_eq
    cases bs1 with
    | nil => simp [hbs] at hlen_xs
    | cons x4 bs2 =>
      obtain ⟨p4, e4⟩ := x4
      have hfit4 : TailFits 13 ((p4, e4) :: (bs2 ++ [(q, 1)])) := hfit3.2.2.2.2.2
      have hp4_pr : p4.Prime := hfit4.2.2.1
      have he4 : 1 ≤ e4 := hfit4.2.2.2.2.1
      have hp4_ge13 : 13 ≤ p4 := hfit4.1
      have hfit_after4 : TailFits (p4 + 2) (bs2 ++ [(q, 1)]) := hfit4.2.2.2.2.2
      have hb_eq2 : b = 15 * 11 ^ e3 * p4 ^ e4 * number bs2 := by
        rw [hb_eq, number_cons, number_cons]; ring
      have hsig_b2 : ArithmeticFunction.sigma 1 b = 24 * powerSum 11 e3 * powerSum p4 e4 * divisorSum bs2 := by
        rw [hsig_b]; change 24 * (powerSum 11 e3 * (powerSum p4 e4 * divisorSum bs2)) = _; ring
      by_cases hp4_13 : p4 = 13
      · subst hp4_13
        have hlen11 : bs2.length + 1 ≤ 11 := by
          by_contra! hbig
          have h1 : 165 * 13 * pMin 15 12 ≤ b * q := by
            rw [h15_num, hbs, List.cons_append, List.cons_append, number_cons, number_cons]
            have h11le : 11 ≤ 11 ^ e3 := Nat.le_self_pow (by omega) 11
            have h13le : 13 ≤ 13 ^ e4 := Nat.le_self_pow (by omega) 13
            have hpm := (pMin_mono_length (by decide : 1 ≤ 15) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega : 12 ≤ (bs2 ++ [(q, 1)]).length)).trans
              (pMin_le (tailFits_mono (by decide : 15 ≤ 13 + 2) hfit_after4))
            have ha : 15 * 11 * 13 ≤ 15 * (11 ^ e3 * 13 ^ e4) := by
              have := Nat.mul_le_mul_left 15 (Nat.mul_le_mul h11le h13le); linarith only [this]
            have hb' := Nat.mul_le_mul ha hpm
            linarith only [hb', show 15 * 11 * 13 = 165 * 13 by decide,
              show 15 * (11 ^ e3 * 13 ^ e4) * number (bs2 ++ [(q, 1)]) = 15 * (11 ^ e3 * (13 ^ e4 * number (bs2 ++ [(q, 1)]))) by ring]
          exact absurd (pmin_h2a_len.trans h1) hnlt.not_ge
        obtain ⟨c, hc_mem, hc_p4⟩ := List.mem_map.mp (by decide : 13 ∈ casesH2a.map Base2Case.p4)
        have hc_ok := List.all_eq_true.mp casesH2a_ok c hc_mem
        have hc_p3k3 : c.p3 = 11 ∧ c.k3 = 1 := by
          have hall : ∀ x ∈ casesH2a, x.p3 = 11 ∧ x.k3 = 1 := by decide +kernel
          exact hall c hc_mem
        have hEL := checkBase2_sound (e3 := e3) (e4 := e4) hc_ok (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          (hc_p3k3.1.symm ▸ (by decide : Nat.Prime 11)) (by omega) (hc_p4.symm ▸ hp4_pr) (by omega) (by omega)
          (by omega) (by omega) he4 hb_pos hq hcop
          (by rw [hc_p3k3.1, hc_p4]; exact hb_eq2) (by rw [hc_p3k3.1, hc_p4]; exact hsig_b2)
          (by rw [hc_p4]; exact hfit_after4) hlen11 hnlt hab hdef h2bP hcert
        omega
      · -- 17 <= p4 (H2b)
        have hp4_ge17 : 17 ≤ p4 := by
          obtain ⟨k, hk⟩ := hfit4.2.2.2.1
          have h15 : p4 ≠ 15 := fun h => by subst h; exact absurd hp4_pr (by decide)
          omega
        have hab_raw : 2 * (b * q) < ∑ d ∈ (b * q).divisors, d := Nat.abundant_iff_sum_divisors.mp hab
        rw [h24_sig, h15_num, hbs, List.cons_append, List.cons_append] at hab_raw
        have h11_lim : 10 * powerSum 11 e3 < 11 * 11 ^ e3 := by
          clear * -
          induction e3 with
          | zero => decide
          | succ k ih => rw [powerSum_mul_step, pow_succ]; omega
        have h25_22 : 25 * number ((p4, e4) :: (bs2 ++ [(q, 1)])) < 22 * divisorSum ((p4, e4) :: (bs2 ++ [(q, 1)])) := by
          have hds : divisorSum ((11, e3) :: (p4, e4) :: (bs2 ++ [(q, 1)])) =
              powerSum 11 e3 * divisorSum ((p4, e4) :: (bs2 ++ [(q, 1)])) := rfl
          rw [number_cons, hds] at hab_raw
          have h1 : 50 * 11 ^ e3 * number ((p4, e4) :: (bs2 ++ [(q, 1)])) <
              40 * powerSum 11 e3 * divisorSum ((p4, e4) :: (bs2 ++ [(q, 1)])) := by linarith
          have h2 : 40 * powerSum 11 e3 * divisorSum ((p4, e4) :: (bs2 ++ [(q, 1)])) ≤
              44 * 11 ^ e3 * divisorSum ((p4, e4) :: (bs2 ++ [(q, 1)])) :=
            Nat.mul_le_mul_right _ (by omega)
          have h3 := lt_of_lt_of_le h1 h2
          exact Nat.lt_of_mul_lt_mul_left (a := 2 * 11 ^ e3) (by linarith only [h3])
        have hcap_p4 : number ((p4, e4) :: (bs2 ++ [(q, 1)])) ≤ 6060606060606060606 := by
          have h1 : 165 * number ((p4, e4) :: (bs2 ++ [(q, 1)])) ≤ b * q := by
            have hnum : number ((11, e3) :: (p4, e4) :: (bs2 ++ [(q, 1)])) = 11 ^ e3 * number ((p4, e4) :: (bs2 ++ [(q, 1)])) := number_cons _ _
            rw [h15_num, hbs, List.cons_append, List.cons_append, hnum]
            have h11le : 11 ≤ 11 ^ e3 := Nat.le_self_pow (by omega) 11
            have := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right (number ((p4, e4) :: (bs2 ++ [(q, 1)]))) h11le)
            linarith only [this]
          omega
        have hpos_p4 : 0 < number ((p4, e4) :: (bs2 ++ [(q, 1)])) := tail_pos hfit4
        cases bs2 with
        | nil =>
          simp only [List.nil_append, number, List.map_nil, List.prod_nil, mul_one,
            divisorSum, List.map_cons, List.prod_cons, powerSum, Nat.zero_add, pow_one] at h25_22
          exact no_5prime_1 (A := 25) (B := 22) (p_lo := 17) (q_lo := 19) (by decide) hp4_ge17 (by decide) (by have := hfit_after4.1; omega) (by decide) h25_22
        | cons x5 bs3 =>
          obtain ⟨p5, e5⟩ := x5
          simp only [List.cons_append] at hfit_after4 h25_22 hcap_p4 hpos_p4
          have hp5_pr : p5.Prime := hfit_after4.2.2.1
          have he5 : 1 ≤ e5 := hfit_after4.2.2.2.2.1
          have h45 : p4 + 2 ≤ p5 := hfit_after4.1
          have hfit_after5 : TailFits (p5 + 2) (bs3 ++ [(q, 1)]) := hfit_after4.2.2.2.2.2
          have hlen10 : bs3.length + 1 ≤ 10 := by
            by_contra! hbig
            have h1 : 165 * 17 * 19 * pMin 21 11 ≤ b * q := by
              rw [h15_num, hbs, List.cons_append, List.cons_append, List.cons_append,
                number_cons, number_cons, number_cons]
              have h11le : 11 ≤ 11 ^ e3 := Nat.le_self_pow (by omega) 11
              have h4le : 17 ≤ p4 ^ e4 := hp4_ge17.trans (Nat.le_self_pow (by omega) p4)
              have h5le : 19 ≤ p5 ^ e5 := (by omega : 19 ≤ p5).trans (Nat.le_self_pow (by omega) p5)
              have hpm := (pMin_mono_length (by decide : 1 ≤ 21) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega : 11 ≤ (bs3 ++ [(q, 1)]).length)).trans
                (pMin_le (tailFits_mono (by omega : 21 ≤ p5 + 2) hfit_after5))
              have ha : 15 * 11 * 17 * 19 ≤ 15 * (11 ^ e3 * (p4 ^ e4 * p5 ^ e5)) := by
                have := Nat.mul_le_mul_left 15 (Nat.mul_le_mul h11le (Nat.mul_le_mul h4le h5le)); linarith only [this]
              have hb' := Nat.mul_le_mul ha hpm
              linarith only [hb', show 15 * 11 * 17 * 19 = 165 * 17 * 19 by decide,
                show 15 * (11 ^ e3 * (p4 ^ e4 * p5 ^ e5)) * number (bs3 ++ [(q, 1)]) = 15 * (11 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * number (bs3 ++ [(q, 1)])))) by ring]
            exact absurd (pmin_h2b_len.trans h1) hnlt.not_ge
          have hlen3_pos : 1 ≤ (bs3 ++ [(q, 1)]).length := by simp
          have hlen3_lt11 : (bs3 ++ [(q, 1)]).length < 11 := by simp only [List.length_append, List.length_cons, List.length_nil]; omega
          have hlen2_pos : 1 ≤ ((p5, e5) :: (bs3 ++ [(q, 1)])).length := by simp
          have hlen2_lt12 : ((p5, e5) :: (bs3 ++ [(q, 1)])).length < 12 := by simp only [List.length_cons, List.length_append, List.length_nil]; omega
          have hp4_lt59 : p4 < 59 := by
            by_contra! hbig
            have hw := window1 (by decide : 0 < 22) hp4_pr he4 hlen2_pos hlen2_lt12 hpos_p4 hcap_p4 h25_22
              (by decide : 1 < 59) (by decide : 1 < 61) hbig (tailFits_mono (by omega) hfit_after4)
            rw [no_p4_ge59] at hw; exact Bool.false_ne_true hw
          have hp5_lt105 : p5 < 105 := by
            by_contra! hbig
            have hw := window2 (by decide : 0 < 22) hp4_pr hp5_pr he4 he5 hlen3_pos hlen3_lt11
              hpos_p4 hcap_p4 h25_22 (by decide : 1 < 17) (by decide : 1 < 105) (by decide : 1 < 107)
              hp4_ge17 hbig (tailFits_mono (by omega) hfit_after5)
            rw [no_p5_ge105] at hw; exact Bool.false_ne_true hw
          have hw := window2 (by decide : 0 < 22) hp4_pr hp5_pr he4 he5 hlen3_pos hlen3_lt11
            hpos_p4 hcap_p4 h25_22 (by omega : 1 < p4) (by omega : 1 < p5) (by omega : 1 < p5 + 2)
            le_rfl le_rfl hfit_after5
          have hpair_in := unpack_all2 cand_h2b_ok hp4_lt59 hp5_lt105 (by simp [hp4_ge17, isPrimeSmall_of_prime hp4_pr]) (by simp [h45, isPrimeSmall_of_prime hp5_pr, hw])
          obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.mp hpair_in
          have hc_p4 : c.p4 = p4 := congrArg Prod.fst hc_eq
          have hc_p5 : c.p5 = p5 := congrArg Prod.snd hc_eq
          have hc_ok := List.all_eq_true.mp casesH2b_ok c hc_mem
          have hc_meta : c.p3 = 11 ∧ c.g6 = [] := by
            have hall : ∀ x ∈ casesH2b, x.p3 = 11 ∧ x.g6 = [] := by decide +kernel
            exact hall c hc_mem
          have hb_eq3 : b = 15 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 * number bs3 := by
            rw [hb_eq2, number_cons]; ring
          have hsig_b3 : ArithmeticFunction.sigma 1 b = 24 * powerSum 11 e3 * powerSum p4 e4 * powerSum p5 e5 * divisorSum bs3 := by
            rw [hsig_b2]; change 24 * powerSum 11 e3 * powerSum p4 e4 * (powerSum p5 e5 * divisorSum bs3) = _; ring
          have hin := checkBase3_sound hc_ok (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
            (hc_meta.1.symm ▸ (by decide : Nat.Prime 11)) (by omega)
            (hc_p4.symm ▸ hp4_pr) (by omega) (hc_p5.symm ▸ hp5_pr) (by omega)
            he3 he4 he5 hb_pos hq hcop
            (by rw [hc_meta.1, hc_p4, hc_p5]; exact hb_eq3)
            (by rw [hc_meta.1, hc_p4, hc_p5]; exact hsig_b3)
            (by rw [hc_p5]; exact hfit_after5) hlen10 hnlt hab hdef h2bP hnot h30 hmod12 hcert
          rw [hc_meta.2] at hin; simp at hin

end OMA.ThreeHighSingle

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := OMA.ThreeHighSingle.solve_H2
