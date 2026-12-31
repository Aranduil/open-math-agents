import OMAStatements.S_oeis_a085264_c2
import Mathlib

-- Credit: @vavo
-- Combine the certified finite maxima with the large-input bound.
-- The two ranges meet at 3202 squared.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/691eea0cbcfbfe2fa96eaec21153ab45b8a9b32e/proofs/oeis-a085264.R1.H2.lean (via LTS Wiki)
-- Credit: @TexanJimBo
/-!
# Finiteness of positive square plus squarefree representation levels

Source: https://oeis.org/A085263

For Robert G. Wilson v's conjecture on Reinhard Zumkeller's A085263, the
constructive sieve also gives an explicit bound on each whole sublevel.
The zero-level classification reuses our proof candidate for A085265,
whose statement was formalized upstream.

For large inputs, select square roots of a suitable parity and remove common
factors with the product of the odd primes whose squares divide the input.
Ordinary prime-square obstructions occupy two residue classes. We count these
by inclusion–exclusion and use the elementary estimate `primorial_le_four_pow`
in the large range. Intermediate interval bounds use Legendre's finite sieve.
The initial segment is certified by taking unions and intersections of bit masks.

This proof is independent of the nonnegative-square representation theorem in
J. Jiménez Urroz, *Every integer can be written as a square plus a squarefree*,
Expositiones Mathematicae 40 (2022), 665–678, DOI 10.1016/j.exmath.2021.12.002.
-/

open scoped BigOperators

namespace A085265Sieve

private def primeWeight (p : ℕ) : ℕ := if 2 < p ∧ p.Prime then 1 else 0

private def wheelWeight (n : ℕ) : ℕ :=
  if n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 then 1 else 0

private lemma count_eq_sum (n : ℕ) :
    ((Finset.range n).filter fun p => 2 < p ∧ p.Prime).card =
      ∑ p ∈ Finset.range n, primeWeight p := by
  simpa only [primeWeight, Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun p : ℕ => 2 < p ∧ p.Prime) (Finset.range n)).symm

private lemma prime_block (n : ℕ) (hn : 5 < n) :
    ((Finset.range (n + 30)).filter fun p => 2 < p ∧ p.Prime).card ≤
      ((Finset.range n).filter fun p => 2 < p ∧ p.Prime).card + 8 := by
  have count : ∀ r : Fin 30, (∑ i ∈ Finset.range 30, wheelWeight (r.val+i)) = 8 := by
    decide +kernel
  have hsum : (∑ i ∈ Finset.range 30, primeWeight (n+i)) ≤
      ∑ i ∈ Finset.range 30, wheelWeight (n%30+i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : 2 < n+i ∧ (n+i).Prime
    · have hnd {d : ℕ} (hd : d.Prime) (hlt : d < n+i) : ¬ d ∣ n+i := by
        intro hdvd
        exact (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq hd h.2).mp hdvd)
      have h2 := hnd Nat.prime_two (by omega)
      have h3 := hnd Nat.prime_three (by omega)
      have h5 := hnd (d := 5) (by decide) (by omega)
      have hr : (n%30+i)%2 ≠ 0 ∧ (n%30+i)%3 ≠ 0 ∧ (n%30+i)%5 ≠ 0 := by omega
      simp [primeWeight, wheelWeight, h, hr]
    · simp [primeWeight, h]
  have h8 := count ⟨n%30, Nat.mod_lt _ (by decide)⟩
  change (∑ i ∈ Finset.range 30, wheelWeight (n%30+i)) = 8 at h8
  rw [count_eq_sum, count_eq_sum, Finset.sum_range_add]
  exact Nat.add_le_add_left (hsum.trans_eq h8) _

theorem primeCountWheel (J : ℕ) (hJ : 10 ≤ J) :
    15 * ((Finset.range (2*J+2)).filter (fun p => 2 < p ∧ Nat.Prime p)).card ≤ 8*J+34 := by
  induction J using Nat.strong_induction_on with
  | h J ih =>
    by_cases hs : J < 25
    · have base : ∀ j : Fin 25, 10 ≤ j.val →
          15 * ((Finset.range (2*j.val+2)).filter
            (fun p => 2 < p ∧ Nat.Prime p)).card ≤ 8*j.val+34 := by decide +kernel
      exact base ⟨J,hs⟩ hJ
    · let k := J - 15
      have hk : 10 ≤ k := by dsimp [k]; omega
      have hkJ : k < J := by dsimp [k]; omega
      have hJk : J = k + 15 := by dsimp [k]; omega
      have head := ih k hkJ hk
      have tail := prime_block (2*k+2) (by omega)
      rw [show 2*J+2 = (2*k+2)+30 by omega]
      omega

end A085265Sieve


namespace A085265Sieve

def largePrimeSet (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun p => 2 < p ∧ Nat.Prime p)

def largePi (N : ℕ) : ℕ := (largePrimeSet N).card

def largeRho (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1-1/(p:ℚ))

private def oddFactors (S : Finset ℕ) : Prop := ∀ p ∈ S, 2 < p ∧ p.Prime

private lemma largePi_le (N : ℕ) : largePi N ≤ N := by
  have h : largePrimeSet N ⊆ Finset.Icc 1 N := by
    intro p hp
    obtain ⟨hN,hp,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ (Finset.mem_range.mp hN)⟩
  have hc := Finset.card_le_card h
  simpa [largePi, Nat.card_Icc] using hc

/-- The primes above a power of two give a lower bound for the primorial. -/
theorem large_prime_cutoff (M s : ℕ) :
    s*largePi M ≤ 2*M + s*largePi (2^s) := by
  let U := (largePrimeSet M).filter (fun p => 2^s < p)
  have hcover : largePrimeSet M ⊆ largePrimeSet (2^s) ∪ U := by
    intro p hp
    by_cases h : 2^s < p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hp).2⟩)
  have hcard : largePi M ≤ largePi (2^s) + U.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hsub : U ⊆ (Finset.range (M+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨hn,_,hprime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hn,hprime⟩
  have hprod : (∏ p ∈ U, p) ≤ primorial M :=
    Nat.le_of_dvd (primorial_pos _) (Finset.prod_dvd_prod_of_subset U _ (fun p : ℕ => p) hsub)
  have hpow : (2:ℕ)^(s*U.card) ≤ 2^(2*M) := calc
    _ = ∏ _p ∈ U, (2:ℕ)^s := by rw [Finset.prod_const, pow_mul]
    _ ≤ ∏ p ∈ U, p := Finset.prod_le_prod' (fun p hp => le_of_lt (Finset.mem_filter.mp hp).2)
    _ ≤ primorial M := hprod
    _ ≤ 4^M := primorial_le_four_pow M
    _ = 2^(2*M) := by rw [pow_mul] <;> rfl
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hc := Nat.mul_le_mul_left s hcard
  rw [Nat.mul_add] at hc
  omega

private lemma pi_fixed : largePi 65536 ≤ 22000 := by
  have hh := primeCountWheel 32768 (by decide)
  have hsub : largePrimeSet 65536 ⊆ (Finset.range (2*32768+2)).filter
      (fun p => 2 < p ∧ Nat.Prime p) := by
    intro p hp
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp h; omega), hp⟩
  have hc := Finset.card_le_card hsub
  change (largePrimeSet 65536).card ≤ 22000
  omega

private def rankedPrime (skip : Bool) (k : ℕ) : ℕ :=
  ([3,5,7,11,13,17,19,23,29,31,37] : List ℕ).getD
    (k + (if skip then 1 else 0)) 1

private def rankedProd (skip : Bool) : ℕ → ℕ
  | 0 => 1
  | k+1 => rankedProd skip k * rankedPrime skip k

private def rankedRho (skip : Bool) : ℕ → ℚ
  | 0 => 1
  | k+1 => rankedRho skip k * (1-1/(rankedPrime skip k:ℚ))

private lemma ranked_table (skip : Bool) (k : ℕ) (hk : k < 10) :
    2 < rankedPrime skip k ∧
    ((Finset.range (rankedPrime skip k)).filter
      (fun p => 2 < p ∧ p.Prime ∧ (skip = true → p ≠ 3))).card = k := by
  have table : ∀ b : Bool, ∀ i : Fin 10, 2 < rankedPrime b i.val ∧
      ((Finset.range (rankedPrime b i.val)).filter
        (fun p => 2 < p ∧ p.Prime ∧ (b = true → p ≠ 3))).card = i.val := by decide +kernel
  exact table skip ⟨k,hk⟩

private lemma rho_nonneg {S : Finset ℕ} (hS : oddFactors S) : 0 ≤ largeRho S := by
  apply Finset.prod_nonneg
  intro p hp
  have ht := (hS p hp).1
  have hq : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℚ))).mpr hq)

private lemma ranked_bounds (skip : Bool) (k : ℕ) (hk : k ≤ 10)
    (S : Finset ℕ) (hc : S.card=k) (hS : oddFactors S) (hskip : skip = true → 3 ∉ S) :
    rankedProd skip k ≤ ∏ p ∈ S, p ∧ rankedRho skip k ≤ largeRho S := by
  induction k generalizing S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp hc
    subst S
    simp [rankedProd, rankedRho, largeRho]
  | succ k ih =>
    have tab := ranked_table skip k (by omega)
    have hp : ∃ p ∈ S, rankedPrime skip k ≤ p := by
      by_contra! h
      have sub : S ⊆ (Finset.range (rankedPrime skip k)).filter
          (fun p => 2 < p ∧ p.Prime ∧ (skip = true → p ≠ 3)) := by
        intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h p hp), (hS p hp).1,
          (hS p hp).2, fun hs he => hskip hs (he ▸ hp)⟩
      have hs := Finset.card_le_card sub
      rw [tab.2, hc] at hs
      omega
    obtain ⟨p,hp,hle⟩ := hp
    let U := S.erase p
    have hu : U.card = k := by simp [U, Finset.card_erase_of_mem hp, hc]
    have hus : oddFactors U := fun q h => hS _ (Finset.mem_of_mem_erase h)
    have hun : skip = true → 3 ∉ U := fun hs h => hskip hs (Finset.mem_of_mem_erase h)
    obtain ⟨hprod,hrho⟩ := ih (by omega) U hu hus hun
    have pp : (0:ℚ) < rankedPrime skip k := by exact_mod_cast (show 0 < rankedPrime skip k by omega)
    have hq : (rankedPrime skip k : ℚ) ≤ p := by exact_mod_cast hle
    have hm : 1-1/(rankedPrime skip k : ℚ) ≤ 1-1/(p:ℚ) := by
      have := one_div_le_one_div_of_le pp hq
      linarith
    have hm0 : 0 ≤ 1-1/(rankedPrime skip k : ℚ) := by
      have h1 : (1:ℚ) ≤ rankedPrime skip k := by exact_mod_cast (show 1 ≤ rankedPrime skip k by omega)
      exact sub_nonneg.mpr ((div_le_one pp).mpr h1)
    constructor
    · simpa only [rankedProd, U, Finset.prod_erase_mul S (fun q : ℕ => q) hp] using
        Nat.mul_le_mul hprod hle
    · have hr := mul_le_mul hrho hm hm0 (rho_nonneg hus)
      simpa only [rankedRho, largeRho, U,
        Finset.prod_erase_mul S (fun q : ℕ => (1:ℚ)-1/q) hp] using hr

private lemma largeRankBounds (t : ℕ) (S : Finset ℕ) (hc : S.card = 10+t)
    (hS : oddFactors S) :
    8*(10+t)*8^(10+t)+2 ≤ ∏ p ∈ S, p ∧
      (3:ℚ) ≤ ((10+t : ℕ):ℚ)*largeRho S := by
  induction t generalizing S with
  | zero =>
    have hh := ranked_bounds false 10 (by decide) S (by simpa using hc) hS (by intro h; cases h)
    constructor
    · exact (show 8*(10+0)*8^(10+0)+2 ≤ rankedProd false 10 by decide).trans hh.1
    · have nn : (3:ℚ) ≤ 10*rankedRho false 10 := by decide +kernel
      change (3:ℚ) ≤ 10*largeRho S
      linarith [hh.2]
  | succ t ih =>
    let r := 10+t
    have hr : 10 ≤ r := by dsimp [r]; omega
    have hcard : S.card = r+1 := by dsimp [r]; omega
    have hp : ∃ p ∈ S, r+1 ≤ p := by
      by_contra! h
      have sub : S ⊆ Finset.Icc 1 r := by
        intro p hp
        have hl := (hS p hp).1
        have hh := h p hp
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hs := Finset.card_le_card sub
      rw [hcard, Nat.card_Icc] at hs
      omega
    obtain ⟨p,hp,hle⟩ := hp
    let U := S.erase p
    have hu : U.card = 10+t := by simp [U, Finset.card_erase_of_mem hp, hc]
    have hus : oddFactors U := fun q h => hS _ (Finset.mem_of_mem_erase h)
    obtain ⟨hprod,hrho⟩ := ih U hu hus
    change 8*r*8^r+2 ≤ ∏ q ∈ U, q at hprod
    change (3:ℚ) ≤ (r:ℚ)*largeRho U at hrho
    have hpn : 11 ≤ p := by omega
    have hgeom : 8*(r+1)*8^(r+1)+2 ≤ (8*r*8^r+2)*11 := by
      have hcoeff : 8*(r+1) ≤ 11*r := by omega
      rw [pow_succ]
      calc
        _ ≤ 11*r*(8^r*8)+2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hcoeff) _
        _ ≤ _ := by ring_nf; omega
    constructor
    · change 8*(r+1)*8^(r+1)+2 ≤ ∏ q ∈ S, q
      have hh := hgeom.trans (Nat.mul_le_mul hprod hpn)
      simpa only [U, Finset.prod_erase_mul S (fun q : ℕ => q) hp] using hh
    · have pp : 0 < (p:ℚ) := by exact_mod_cast (show 0 < p by omega)
      have hle' : (r:ℚ)+1 ≤ p := by exact_mod_cast hle
      have frac := (div_le_one pp).mpr hle'
      have step : (r:ℚ) ≤ ((r:ℚ)+1)*(1-1/(p:ℚ)) := by
        rw [show ((r:ℚ)+1)*(1-1/(p:ℚ)) = (r:ℚ)+1-((r:ℚ)+1)/p by ring]
        linarith
      have hh := hrho.trans (mul_le_mul_of_nonneg_right step (rho_nonneg hus))
      have eqr : largeRho U*(1-1/(p:ℚ))=largeRho S :=
        Finset.prod_erase_mul S (fun q : ℕ => (1:ℚ)-1/q) hp
      change (3:ℚ) ≤ ((r+1:ℕ):ℚ)*largeRho S
      push_cast
      rw [← eqr]
      nlinarith only [hh]

private def largeCoefficient (S : Finset ℕ) : ℚ :=
  largeRho S * (29/50 + if 3 ∈ S then 2/9 else 0)

private lemma smallRankCosts {S : Finset ℕ} (hS : oddFactors S) (hnine : S.card ≤ 9) :
    (S.card ≤ 6 → (36:ℚ)/125 ≤ largeCoefficient S) ∧
    (S.card = 7 → (34:ℚ)/125 ≤ largeCoefficient S) ∧
    (8 ≤ S.card → (1:ℚ)/4 ≤ largeCoefficient S) := by
  let b : Bool := decide (3 ∉ S)
  have hskip : b = true → 3 ∉ S := fun h => of_decide_eq_true h
  have rb := (ranked_bounds b S.card (by omega) S rfl hS hskip).2
  have num : ∀ b : Bool, ∀ i : Fin 10,
      let c : ℚ := rankedRho b i.val * (29/50 + if b then 0 else 2/9)
      (i.val ≤ 6 → 36/125 ≤ c) ∧ (i.val=7 → 34/125 ≤ c) ∧
      (8 ≤ i.val → 1/4 ≤ c) := by decide +kernel
  have h0 : (0:ℚ) ≤ 29/50 + (if b then 0 else 2/9) := by
    cases b <;> norm_num
  have cc := mul_le_mul_of_nonneg_right rb h0
  have he : (if b then (0:ℚ) else 2/9) = (if 3 ∈ S then 2/9 else 0) := by
    by_cases ht : 3 ∈ S <;> simp [b, ht]
  obtain ⟨a,c,d⟩ := num b ⟨S.card,by omega⟩
  unfold largeCoefficient
  rw [← he]
  exact ⟨fun h => (a h).trans cc, fun h => (c h).trans cc, fun h => (d h).trans cc⟩

private lemma smallRankProduct {S : Finset ℕ} (hS : oddFactors S) (hnine : S.card ≤ 9) :
    (S.card = 7 → 4849845 ≤ ∏ p ∈ S, p) ∧
    (8 ≤ S.card → 111546435 ≤ ∏ p ∈ S, p) := by
  have h := (ranked_bounds false S.card (by omega) S rfl hS (by intro h; cases h)).1
  have tab : ∀ i : Fin 10,
      (i.val=7 → 4849845 ≤ rankedProd false i.val) ∧
      (8 ≤ i.val → 111546435 ≤ rankedProd false i.val) := by decide +kernel
  obtain ⟨a,b⟩ := tab ⟨S.card,by omega⟩
  exact ⟨fun hs => (a hs).trans h, fun hs => (b hs).trans h⟩

private lemma pow4_big (t : ℕ) : 100*(32*(10+t)+3) ≤ 4*4^(10+t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 10+t.succ = (10+t)+1 by omega, pow_succ]
    omega

private lemma primeCost16 (J : ℕ) : 4*largePi (2*J+1) ≤ 4*22000+J+1 := by
  have h := large_prime_cutoff (2*J+1) 16
  rw [show (2:ℕ)^16 = 65536 by norm_num] at h
  have h' := pi_fixed
  omega

private lemma primeCost18 (J : ℕ) : 18*largePi (2*J+1) ≤ 4*J+4+18*262145 := by
  have h := large_prime_cutoff (2*J+1) 18
  rw [show (2:ℕ)^18 = 262144 by norm_num] at h
  have h' := largePi_le 262144
  omega

private def largeLoss (S : Finset ℕ) (J T : ℕ) : ℚ :=
  (largePi (2*J+1):ℚ) + (2:ℚ)^S.card*(1+2*(largePi T:ℚ)) + (J:ℚ)/T

end A085265Sieve

namespace A085265InclusionExclusion

/-- Repeatedly subtract the contribution of multiples of the next divisor. -/
def sift (ps : List ℕ) (F : ℕ → ℚ) (d : ℕ) : ℚ :=
  match ps with
  | [] => F d
  | p :: rest => sift rest F d - sift rest F (d*p)

def density (ps : List ℕ) : ℚ :=
  (ps.map fun p => 1 - 1 / (p : ℚ)).prod

theorem sift_main (ps : List ℕ) (X : ℚ) (d : ℕ) :
    sift ps (fun t => X / (t : ℚ)) d = X / d * density ps := by
  induction ps generalizing d with
  | nil => simp [sift, density]
  | cons p rest ih =>
    change sift rest (fun t => X / (t : ℚ)) d -
      sift rest (fun t => X / (t : ℚ)) (d*p) = _
    rw [ih d, ih (d*p)]
    change X / (d : ℚ) * density rest - X / ((d*p : ℕ) : ℚ) * density rest =
      X / (d : ℚ) * ((1 - 1 / (p : ℚ)) * density rest)
    simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, one_mul]
    ring

theorem sift_shift (ps : List ℕ) (F : ℕ → ℚ) (c : ℚ) (d : ℕ) :
    sift ps (fun t => F t + c) d = sift ps F d + (if ps = [] then c else 0) := by
  induction ps generalizing d with
  | nil => simp [sift]
  | cons p rest ih => simp [sift, ih] <;> ring

/-- A pointwise unit error for each squarefree divisor contributes at most one
unit for each subset of the prime divisors. Only divisors of d times the
listed product are needed. -/
theorem sift_error (ps : List ℕ) (F H : ℕ → ℚ) (E : ℚ) (d : ℕ)
    (h : ∀ t : ℕ, t ∣ d*ps.prod → |F t - H t| ≤ E) :
    |sift ps F d - sift ps H d| ≤ (2:ℚ)^ps.length * E := by
  induction ps generalizing d with
  | nil => simpa [sift] using h d (by simp)
  | cons p rest ih =>
    have hd : d * rest.prod ∣ d * (p :: rest).prod := ⟨p, by simp only [List.prod_cons]; ring⟩
    have hleft := ih d (fun t ht => h t (ht.trans hd))
    have hright := ih (d*p) (fun t ht => h t (by simpa [Nat.mul_assoc] using ht))
    obtain ⟨hl, hu⟩ := abs_le.mp hleft
    obtain ⟨hl', hu'⟩ := abs_le.mp hright
    simp only [sift, List.length_cons, pow_succ]
    apply abs_le.mpr
    constructor <;> linarith

theorem sift_sum {α : Type*} (s : Finset α) (ps : List ℕ) (F : α → ℕ → ℚ) (d : ℕ) :
    sift ps (fun t => ∑ x ∈ s, F x t) d = ∑ x ∈ s, sift ps (F x) d := by
  induction ps generalizing d with
  | nil => rfl
  | cons p rest ih => simp only [sift, ih, Finset.sum_sub_distrib]

/-- Sieving the indicator of divisibility gives the indicator of divisibility
and coprimality to the sieving product. -/
theorem sift_indicator (ps : List ℕ) (x d : ℕ) (hpair : ps.Pairwise Nat.Coprime)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hd : ∀ p ∈ ps, d.Coprime p) :
    sift ps (fun t => if t ∣ x then 1 else 0) d =
      if d ∣ x ∧ ps.prod.Coprime x then 1 else 0 := by
  induction ps generalizing d with
  | nil => simp [sift]
  | cons p rest ih =>
    obtain ⟨hpr, hr⟩ := List.pairwise_cons.mp hpair
    have hprime := hp p (by simp)
    have hdp := hd p (by simp)
    have hprimes : ∀ q ∈ rest, Nat.Prime q := fun q hq => hp q (by simp [hq])
    have hcop : ∀ q ∈ rest, d.Coprime q := fun q hq => hd q (by simp [hq])
    have hcop' : ∀ q ∈ rest, (d*p).Coprime q := fun q hq =>
      (hcop q hq).mul_left (hpr q hq)
    have hmul : d*p ∣ x ↔ d ∣ x ∧ p ∣ x := by
      constructor
      · intro hh
        exact ⟨(Nat.dvd_mul_right d p).trans hh, (Nat.dvd_mul_left p d).trans hh⟩
      · rintro ⟨h1,h2⟩
        exact hdp.mul_dvd_of_dvd_of_dvd h1 h2
    simp only [sift, ih d hr hprimes hcop, ih (d*p) hr hprimes hcop',
      List.prod_cons, Nat.coprime_mul_iff_left, hprime.coprime_iff_not_dvd, hmul]
    by_cases h1 : d ∣ x <;> by_cases h2 : p ∣ x <;> by_cases h3 : rest.prod.Coprime x <;>
      simp [h1,h2,h3]

/-- In particular, if the number of multiples of each d in a candidate set
is within E of X/d, imposing coprimality changes the main term to X times
the proportion of units, with error at most 2^r times E. -/
theorem coprime_values_error_centered {α : Type*} (s : Finset α) (v : α → ℕ)
    (ps : List ℕ) (X c E : ℚ)
    (hpair : ps.Pairwise Nat.Coprime) (hp : ∀ p ∈ ps, Nat.Prime p)
    (h : ∀ d : ℕ, d ∣ ps.prod →
      |(∑ x ∈ s, if d ∣ v x then (1:ℚ) else 0) - (X/d + c)| ≤ E) :
    |(∑ x ∈ s, if ps.prod.Coprime (v x) then (1:ℚ) else 0)
        - (X * density ps + if ps = [] then c else 0)|
      ≤ (2:ℚ)^ps.length * E := by
  have bound := sift_error ps (fun d => ∑ x ∈ s, if d ∣ v x then (1:ℚ) else 0)
    (fun t => X / (t : ℚ) + c) E 1 (fun t ht => h t (by simpa using ht))
  rw [sift_sum, sift_shift, sift_main] at bound
  have hind (x : ℕ) : sift ps (fun t => if t ∣ x then 1 else 0) 1 =
      if ps.prod.Coprime x then 1 else 0 := by
    simpa using sift_indicator ps x 1 hpair hp (fun p _ => Nat.coprime_one_left p)
  simpa only [hind, Nat.cast_one, div_one] using bound

end A085265InclusionExclusion

namespace A085265InclusionExclusion

/-- Count the progression r, r+m, ... strictly below J. -/
theorem residue_card (m J r : ℕ) (hm : 0 < m) (hr : r < m) :
    ((Finset.range J).filter (fun x => x % m = r)).card =
      J/m + if r < J%m then 1 else 0 := by
  let c := J/m + if r < J%m then 1 else 0
  let f (i : ℕ) := r+i*m
  have hJ := Nat.div_add_mod' J m
  have hrem := Nat.mod_lt J hm
  have hlt (i : ℕ) : i < c ↔ f i < J := by
    dsimp [c,f]
    rcases lt_trichotomy i (J/m) with hi | he | hi
    · have hg : (i+1)*m ≤ (J/m)*m := Nat.mul_le_mul_right m hi
      rw [Nat.add_mul, one_mul] at hg
      split_ifs <;> omega
    · rw [he]
      split_ifs <;> omega
    · have hg : (J/m+1)*m ≤ i*m := Nat.mul_le_mul_right m hi
      rw [Nat.add_mul, one_mul] at hg
      split_ifs <;> omega
  have hs : (Finset.range J).filter (fun x => x % m = r) = (Finset.range c).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      have hv : f (x/m) = x := by
        have hv := Nat.mod_add_div' x m
        simpa only [f,he] using hv
      exact Finset.mem_image.mpr ⟨x/m, Finset.mem_range.mpr
        ((hlt _).mpr (by rw [hv]; exact Finset.mem_range.mp hx)), hv⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hlt i).mp (Finset.mem_range.mp hi)),
        by simp [f,Nat.add_mod,Nat.mod_eq_of_lt hr]⟩
  have hf : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    have he : i*m = j*m := by omega
    exact Nat.eq_of_mul_eq_mul_right hm he
  rw [hs, Finset.card_image_of_injective _ hf, Finset.card_range]

end A085265InclusionExclusion

namespace A085265InclusionExclusion

private theorem dvd_double_rem (d x b : ℕ) :
    d ∣ 2*x+b ↔ d ∣ 2*(x%d)+b := by
  have hx := Nat.div_add_mod' x d
  have he : 2*x+b = (2*(x/d))*d + (2*(x%d)+b) := by nlinarith
  rw [he]
  exact Nat.dvd_add_right (Nat.dvd_mul_left d _)

private theorem odd_divisor_even_roots {d : ℕ} (hd : Odd d) (x : ℕ) :
    d ∣ 2*x+2 ↔ x%d=d-1 := by
  obtain ⟨v,hv⟩ := hd
  have hdpos : 0 < d := by omega
  have hrem := Nat.mod_lt x hdpos
  rw [dvd_double_rem]
  constructor
  · intro h
    by_contra hne
    have hh := Nat.eq_of_dvd_of_lt_two_mul (by omega : 2*(x%d)+2 ≠ 0) h (by omega)
    omega
  · intro he
    refine ⟨2, ?_⟩
    omega

private theorem odd_divisor_odd_roots {d v : ℕ} (hv : d=2*v+1) (x : ℕ) :
    d ∣ 2*x+1 ↔ x%d=v := by
  have hdpos : 0 < d := by omega
  have hrem := Nat.mod_lt x hdpos
  rw [dvd_double_rem]
  constructor
  · intro h
    have hh := Nat.eq_of_dvd_of_lt_two_mul (by omega : 2*(x%d)+1 ≠ 0) h (by omega)
    omega
  · intro he
    rw [he, ← hv]

/-- The initial progression of even roots has an error of at most one half
after centering its main term by subtracting one half. -/
theorem even_divisor_error {d : ℕ} (hd : Odd d) (J : ℕ) :
    |(∑ x ∈ Finset.range J, if d ∣ 2*x+2 then (1:ℚ) else 0) -
      ((J:ℚ)/d - 1/2)| ≤ 1/2 := by
  obtain ⟨v,hv⟩ := hd
  have hdpos : 0 < d := by omega
  have hr := Nat.mod_lt J hdpos
  have hn : ¬ d-1 < J%d := by omega
  simp_rw [odd_divisor_even_roots (show Odd d from ⟨v,hv⟩)]
  rw [Finset.sum_boole, residue_card d J (d-1) hdpos (by omega), if_neg hn, Nat.add_zero]
  have hJ := Nat.div_add_mod' J d
  have hlow : ((J/d:ℕ):ℚ)*(d:ℚ) ≤ J := by
    exact_mod_cast (show (J/d)*d ≤ J by omega)
  have hhigh : (J:ℚ) ≤ (((J/d:ℕ):ℚ)+1)*(d:ℚ) := by
    exact_mod_cast (show J ≤ (J/d+1)*d by rw [Nat.add_mul,one_mul]; omega)
  have hpos : (0:ℚ) < d := by exact_mod_cast hdpos
  have h1 := (le_div_iff₀ hpos).mpr hlow
  have h2 := (div_le_iff₀ hpos).mpr hhigh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In the odd progression the admissible class is centered in every block. -/
theorem odd_divisor_error {d : ℕ} (hd : Odd d) (J : ℕ) :
    |(∑ x ∈ Finset.range J, if d ∣ 2*x+1 then (1:ℚ) else 0) -
      (J:ℚ)/d| ≤ 1/2 := by
  obtain ⟨v,hv⟩ := hd
  have hdv : d=2*v+1 := by omega
  have hdpos : 0 < d := by omega
  have hr := Nat.mod_lt J hdpos
  have hJ := Nat.div_add_mod' J d
  simp_rw [odd_divisor_odd_roots hdv]
  rw [Finset.sum_boole, residue_card d J v hdpos (by omega)]
  let C := J/d + if v < J%d then 1 else 0
  have hlow : 2*J ≤ (2*C+1)*d := by
    dsimp [C]
    split_ifs with ht
    · nlinarith
    · nlinarith
  have hhigh : 2*C*d ≤ 2*J+d := by
    dsimp [C]
    split_ifs with ht
    · nlinarith
    · simp only [Nat.add_zero, Nat.mul_assoc]
      omega
  have hl : 2*(J:ℚ) ≤ (2*(C:ℚ)+1)*(d:ℚ) := by exact_mod_cast hlow
  have hu : 2*(C:ℚ)*(d:ℚ) ≤ 2*(J:ℚ)+(d:ℚ) := by exact_mod_cast hhigh
  have hpos : (0:ℚ) < d := by exact_mod_cast hdpos
  have h1 : (J:ℚ)/d ≤ (C:ℚ)+1/2 := (div_le_iff₀ hpos).mpr (by nlinarith only [hl])
  have h2 : (C:ℚ)-1/2 ≤ (J:ℚ)/d := (le_div_iff₀ hpos).mpr (by nlinarith only [hu])
  change |(C:ℚ)-(J:ℚ)/d| ≤ 1/2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem initial_even_coprime (ps : List ℕ) (hne : ps ≠ [])
    (hpair : ps.Pairwise Nat.Coprime) (hp : ∀ p ∈ ps, Nat.Prime p)
    (hd : ∀ d : ℕ, d ∣ ps.prod → Odd d) (J : ℕ) :
    |(∑ x ∈ Finset.range J, if ps.prod.Coprime (2*x+2) then (1:ℚ) else 0) -
      (J:ℚ)*density ps| ≤ (2:ℚ)^ps.length / 2 := by
  have h := coprime_values_error_centered (Finset.range J) (fun x => 2*x+2) ps J
    (-(1/2)) (1/2) hpair hp (fun d hf => by
      simpa only [sub_eq_add_neg] using even_divisor_error (hd d hf) J)
  simpa [hne,div_eq_mul_inv] using h

theorem initial_odd_coprime (ps : List ℕ) (hpair : ps.Pairwise Nat.Coprime)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hd : ∀ d : ℕ, d ∣ ps.prod → Odd d) (J : ℕ) :
    |(∑ x ∈ Finset.range J, if ps.prod.Coprime (2*x+1) then (1:ℚ) else 0) -
      (J:ℚ)*density ps| ≤ (2:ℚ)^ps.length / 2 := by
  have h := coprime_values_error_centered (Finset.range J) (fun x => 2*x+1) ps J
    0 (1/2) hpair hp (fun d hf => by simpa using odd_divisor_error (hd d hf) J)
  simpa [div_eq_mul_inv] using h

end A085265InclusionExclusion

namespace A085265InclusionExclusion

/-- An affine progression of step two visits each class of an odd modulus
once per period. -/
private theorem affine_residue (m b c : ℕ) (hm : Odd m) :
    ∃ a < m, ∀ x : ℕ, (2*x+b ≡ c [MOD m]) ↔ x % m = a := by
  obtain ⟨t,ht⟩ := hm
  letI : NeZero m := ⟨by omega⟩
  let i : ZMod m := ((t+1:ℕ) : ZMod m)
  have hinv : 2*i=1 := by
    have he : 2*(t+1)=m+1 := by omega
    calc
      2*i = ((2*(t+1):ℕ):ZMod m) := by simp [i]
      _ = 1 := by rw [he]; simp
  let z : ZMod m := i*((c:ZMod m) - b)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  intro x
  have hcast : (2*x+b ≡ c [MOD m]) ↔ 2*(x:ZMod m)+b=(c:ZMod m) := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast <;> rfl
  have hval : (x:ZMod m)=z ↔ x%m=z.val := by
    calc
      (x:ZMod m)=z ↔ (x:ZMod m)=(z.val:ZMod m) := by rw [ZMod.natCast_zmod_val]
      _ ↔ x%m=z.val := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ZMod.val_lt z)]
  rw [hcast, ← hval]
  constructor
  · intro h
    dsimp [z]
    calc
      (x:ZMod m) = (2*i)*x := by rw [hinv,one_mul]
      _ = i*((c:ZMod m)-b) := by linear_combination i*h
  · intro hx
    rw [hx]
    dsimp [z]
    calc
      2*(i*((c:ZMod m)-b))+b = (2*i)*((c:ZMod m)-b)+b := by ring
      _ = c := by rw [hinv]; ring

/-- Combining a divisibility condition with one residue modulo Q gives one
class of the index modulo dQ. -/
theorem affine_crt_class (d Q b s : ℕ) (hc : d.Coprime Q) (ho : Odd (d*Q)) :
    ∃ a < d*Q, ∀ x : ℕ, (d ∣ 2*x+b ∧ 2*x+b ≡ s [MOD Q]) ↔ x%(d*Q)=a := by
  let c := Nat.chineseRemainder hc 0 s
  obtain ⟨a,ha,he⟩ := affine_residue (d*Q) b c.val ho
  refine ⟨a,ha,?_⟩
  intro x
  rw [← he x, ← Nat.modEq_and_modEq_iff_modEq_mul hc, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1.trans c.property.1.symm,h2.trans c.property.2.symm⟩,
    fun ⟨h1,h2⟩ => ⟨h1.trans c.property.1,h2.trans c.property.2⟩⟩

theorem one_residue_error {m a : ℕ} (hm : 0 < m) (ha : a < m) (J : ℕ) :
    |(((Finset.range J).filter (fun x => x%m=a)).card : ℚ)-(J:ℚ)/m| ≤ 1 := by
  rw [residue_card m J a hm ha]
  have hJ := Nat.div_add_mod' J m
  have hr := Nat.mod_lt J hm
  have hl : ((J/m:ℕ):ℚ)*(m:ℚ) ≤ (J:ℚ) := by
    exact_mod_cast (show (J/m)*m ≤ J by omega)
  have hu : (J:ℚ) ≤ (((J/m:ℕ):ℚ)+1)*(m:ℚ) := by
    exact_mod_cast (show J ≤ (J/m+1)*m by rw [Nat.add_mul,one_mul]; omega)
  have hpos : (0 : ℚ) < m := by exact_mod_cast hm
  have hlow := (le_div_iff₀ hpos).mpr hl
  have hhigh := (div_le_iff₀ hpos).mpr hu
  split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The sifted count in any one root class is within 2^r of its main term.
Summing twice gives the error term used by the large-J budget. -/
theorem congruence_loss (ps : List ℕ) (J Q s b : ℕ) (hpair : ps.Pairwise Nat.Coprime)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hcrt : ∀ d : ℕ, d ∣ ps.prod → d.Coprime Q ∧ Odd (d*Q)) :
    |(∑ x ∈ (Finset.range J).filter (fun x => 2*x+b ≡ s [MOD Q]),
      if ps.prod.Coprime (2*x+b) then (1:ℚ) else 0) - (J:ℚ)/Q*density ps|
      ≤ (2:ℚ)^ps.length := by
  let S := (Finset.range J).filter (fun x => 2*x+b ≡ s [MOD Q])
  have loc (d : ℕ) (hd : d ∣ ps.prod) :
      |(∑ x ∈ S, if d ∣ 2*x+b then (1:ℚ) else 0) - (((J:ℚ)/Q)/d + 0)| ≤ 1 := by
    obtain ⟨hc,ho⟩ := hcrt d hd
    obtain ⟨a,ha,he⟩ := affine_crt_class d Q b s hc ho
    have eqs : S.filter (fun x => d ∣ 2*x+b) =
        (Finset.range J).filter (fun x => x%(d*Q)=a) := by
      ext x
      simp only [S,Finset.mem_filter]
      rw [← he x]
      tauto
    rw [Finset.sum_boole,eqs,add_zero,div_div]
    have hden : (Q:ℚ)*(d:ℚ) = ((d*Q:ℕ):ℚ) := by push_cast; ring
    rw [hden]
    exact one_residue_error (by omega) ha J
  have h := coprime_values_error_centered S (fun x => 2*x+b) ps ((J:ℚ)/Q) 0 1
    hpair hp loc
  simpa [S] using h

end A085265InclusionExclusion

namespace A085265InclusionExclusion

def primeRoots (n p : ℕ) := (Finset.range (p^2)).filter (fun r => r^2 ≡ n [MOD p^2])

/-- Below the modulus the two roots are an opposite pair. The assumption
that p² does not divide n suffices, including primes dividing n exactly once. -/
private theorem root_or_opposite {n p a b : ℕ}
    (hp : p.Prime) (hp2 : 2<p) (hn : ¬p^2 ∣ n) (hab : a≤b)
    (ha : a^2 ≡ n [MOD p^2]) (hb : b^2 ≡ n [MOD p^2]) :
    p^2 ∣ b-a ∨ p^2 ∣ a+b := by
  let d := b-a
  have hba : b=a+d := by dsimp [d]; omega
  have hs : b^2=a^2+d*(a+b) := by rw [hba]; ring
  have hdiv := (ha.trans hb.symm).dvd'
  rw [hs,Nat.add_sub_cancel_left] at hdiv
  by_cases hd : p ∣ d
  · left
    have hcop : p.Coprime (a+b) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hu
      have h2a : p ∣ 2*a := by
        have he : a+b-d=2*a := by omega
        simpa only [he] using Nat.dvd_sub hu hd
      have hpa : p ∣ a := (hp.dvd_mul.mp h2a).resolve_left
        (fun h => (not_le.mpr hp2) (Nat.le_of_dvd (by decide) h))
      obtain ⟨t,ht⟩ := hpa
      have haa : p^2 ∣ a^2 := ⟨t^2,by rw [ht]; ring⟩
      exact hn (Nat.modEq_zero_iff_dvd.mp (ha.symm.trans haa.modEq_zero_nat))
    exact (hcop.pow_left 2).dvd_of_dvd_mul_right hdiv
  · right
    exact ((hp.coprime_iff_not_dvd.mpr hd).pow_left 2).dvd_of_dvd_mul_left hdiv

theorem primeRoots_card {n p : ℕ} (hp : p.Prime) (hp2 : 2<p) (hn : ¬p^2 ∣ n) :
    (primeRoots n p).card ≤ 2 := by
  classical
  by_cases hs : (primeRoots n p).Nonempty
  · obtain ⟨s,hs⟩ := hs
    obtain ⟨hsr,hsq⟩ := Finset.mem_filter.mp hs
    have slt := Finset.mem_range.mp hsr
    have sp : 0<s := by
      by_contra! hz
      have : s=0 := by omega
      subst s
      apply hn
      exact Nat.modEq_zero_iff_dvd.mp (by simpa using hsq.symm)
    have sub : primeRoots n p ⊆ {s,p^2-s} := by
      intro z hz
      obtain ⟨hzr,hzq⟩ := Finset.mem_filter.mp hz
      have zlt := Finset.mem_range.mp hzr
      have half {a b : ℕ} (hab : a ≤ b) (ha : a^2 ≡ n [MOD p^2])
          (hb : b^2 ≡ n [MOD p^2]) (blt : b<p^2) (hpos : 0<a+b) :
          a=b ∨ a+b=p^2 := by
        rcases root_or_opposite hp hp2 hn hab ha hb with hd | hsum
        · left
          by_contra hne
          have := Nat.le_of_dvd (show 0<b-a by omega) hd
          omega
        · exact Or.inr (Nat.eq_of_dvd_of_lt_two_mul (by omega) hsum (by omega))
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases le_total z s with h | h
      · rcases half h hzq hsq slt (by omega) with he | he <;> omega
      · rcases half h hsq hzq zlt (by omega) with he | he <;> omega
    calc
      _ ≤ ({s,p^2-s} : Finset ℕ).card := Finset.card_le_card sub
      _ ≤ 2 := Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Candidates have the form 2x+b, where x starts at zero and b=1 or 2.
The entire bin [t p²,(t+1)p²) contains at most one candidate root. -/
theorem raw_prime_loss {n p b J : ℕ} (hp : p.Prime) (hp2 : 2<p) (hn : ¬p^2 ∣ n)
    (hb : b ≤ 2) :
    ((Finset.range J).filter (fun x => (2*x+b)^2 ≡ n [MOD p^2])).card ≤ 2*J/(p^2)+1 := by
  let A := (Finset.range J).filter (fun x => (2*x+b)^2 ≡ n [MOD p^2])
  let f (x : ℕ) := (2*x+b)/(p^2)
  let bins := Finset.range (2*J/(p^2)+1)
  have hm : 0<p^2 := pow_pos hp.pos 2
  have hcop : (p^2).Coprime 2 := ((hp.odd_of_ne_two (by omega)).pow.coprime_two_left).symm
  have inj {x y : ℕ} (hx : x∈A) (hy : y∈A) (hxy : x≤y) (hf : f x=f y) : x=y := by
    have hs := root_or_opposite hp hp2 hn (show 2*x+b ≤ 2*y+b by omega)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    change (2*x+b)/(p^2)=(2*y+b)/(p^2) at hf
    by_contra hne
    have bounds {L M : ℕ} (lo : L ≤ 2*x+b) (hi : 2*y+b < L+M) :
        (0 < y-x ∧ y-x < M) ∧ (0 < x+y+b-L ∧ x+y+b-L < M) := by omega
    have hi : 2*y+b < ((2*x+b)/(p^2))*(p^2) + p^2 := by
      calc
        2*y+b < (p^2)*((2*y+b)/(p^2)+1) := Nat.lt_mul_div_succ _ hm
        _ = _ := by rw [← hf]; ring
    obtain ⟨hdiff,hmid⟩ := bounds (Nat.div_mul_le_self (2*x+b) (p^2)) hi
    rcases hs with hd | hsum
    · have he : 2*y+b-(2*x+b)=2*(y-x) := by omega
      rw [he] at hd
      exact (Nat.not_le_of_lt hdiff.2) (Nat.le_of_dvd hdiff.1 (hcop.dvd_of_dvd_mul_left hd))
    · have he : (2*x+b)+(2*y+b)=2*(x+y+b) := by omega
      rw [he] at hsum
      have hv := hcop.dvd_of_dvd_mul_left hsum
      have hbase : p^2 ∣ ((2*x+b)/(p^2))*(p^2) := Nat.dvd_mul_left _ _
      have hh := Nat.dvd_sub hv hbase
      exact (Nat.not_le_of_lt hmid.2) (Nat.le_of_dvd hmid.1 hh)
  have hc : A.card ≤ bins.card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (show 2*x+b ≤ 2*J by omega)))
    · intro x hx y hy he
      rcases le_total x y with h | h
      · exact inj hx hy h he
      · exact (inj hy hx h he.symm).symm
  simpa only [A,bins,Finset.card_range] using hc

end A085265InclusionExclusion

namespace A085265InclusionExclusion

def candidateSet (ps : List ℕ) (J b : ℕ) :=
  (Finset.range J).filter (fun x => ps.prod.Coprime (2*x+b))

def hitSet (n p : ℕ) (ps : List ℕ) (J b : ℕ) :=
  (candidateSet ps J b).filter (fun x => (2*x+b)^2 ≡ n [MOD p^2])

theorem hit_card_raw {n p b J : ℕ} (ps : List ℕ) (hp : p.Prime) (hp2 : 2<p)
    (hn : ¬p^2 ∣ n) (hb : b≤2) : (hitSet n p ps J b).card ≤ 2*J/(p^2)+1 := by
  apply le_trans (Finset.card_le_card ?_) (raw_prime_loss hp hp2 hn hb)
  intro x hx
  obtain ⟨hx,hcon⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,hcon⟩

theorem hit_card_sifted {n p : ℕ} (ps : List ℕ) (J b : ℕ)
    (hp : p.Prime) (hp2 : 2<p) (hn : ¬p^2 ∣ n)
    (hpair : ps.Pairwise Nat.Coprime) (hps : ∀ q ∈ ps, Nat.Prime q) (hrho : 0≤density ps)
    (hcrt : ∀ d : ℕ, d ∣ ps.prod → d.Coprime (p^2) ∧ Odd (d*p^2)) :
    ((hitSet n p ps J b).card : ℚ) ≤ 2*((J:ℚ)/(p^2)*density ps + 2^ps.length) := by
  classical
  let piece (s : ℕ) := ((Finset.range J).filter (fun x => 2*x+b ≡ s [MOD p^2])).filter
    (fun x => ps.prod.Coprime (2*x+b))
  have hsub : hitSet n p ps J b ⊆ (primeRoots n p).biUnion piece := by
    intro x hx
    obtain ⟨hc,hxq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hr,hpc⟩ := Finset.mem_filter.mp hc
    let u := 2*x+b
    let s := u%(p^2)
    have hsu : s ≡ u [MOD p^2] := Nat.mod_modEq u (p^2)
    have hsr : s ∈ primeRoots n p := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos 2)), (hsu.pow 2).trans hxq⟩
    exact Finset.mem_biUnion.mpr ⟨s,hsr,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hr,hsu.symm⟩,hpc⟩⟩
  have hcards : (hitSet n p ps J b).card ≤ ∑ s ∈ primeRoots n p, (piece s).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  let cost : ℚ := (J:ℚ)/(p^2)*density ps + 2^ps.length
  have hpiece (s : ℕ) : ((piece s).card:ℚ) ≤ cost := by
    have h := (abs_le.mp (congruence_loss ps J (p^2) s b hpair hps hcrt)).2
    rw [Finset.sum_boole] at h
    push_cast at h
    change ((piece s).card:ℚ) - (J:ℚ)/(p:ℚ)^2*density ps ≤ 2^ps.length at h
    dsimp [cost]
    linarith
  calc
    ((hitSet n p ps J b).card : ℚ) ≤ ∑ s ∈ primeRoots n p, ((piece s).card:ℚ) := by
      exact_mod_cast hcards
    _ ≤ ∑ _s ∈ primeRoots n p, cost := Finset.sum_le_sum (fun s _ => hpiece s)
    _ = ((primeRoots n p).card:ℚ)*cost := by simp
    _ ≤ 2*cost := mul_le_mul_of_nonneg_right (by exact_mod_cast primeRoots_card hp hp2 hn)
      (by dsimp [cost]; positivity)

end A085265InclusionExclusion

namespace A085265InclusionExclusion

open A085265Sieve

structure PrimeEnumeration (S : Finset ℕ) where
  ps : List ℕ
  pair : ps.Pairwise Nat.Coprime
  mem : ∀ p, p ∈ ps ↔ p ∈ S
  len : ps.length = S.card
  product : ps.prod = ∏ p ∈ S, p
  rho : density ps = largeRho S

theorem prime_enumeration (S : Finset ℕ) (hS : ∀ p ∈ S, 2<p ∧ p.Prime) :
    Nonempty (PrimeEnumeration S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨[],by simp,by simp,by simp,by simp,by simp [density,largeRho]⟩⟩
  | @insert a S ha ih =>
    obtain ⟨D⟩ := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    have hpa := (hS a (Finset.mem_insert_self a S)).2
    refine ⟨⟨a::D.ps, List.pairwise_cons.mpr ⟨?_,D.pair⟩, ?_, ?_, ?_, ?_⟩⟩
    · intro q hq
      have hqm := (D.mem q).mp hq
      exact (Nat.coprime_primes hpa (hS q (Finset.mem_insert_of_mem hqm)).2).mpr (by
        rintro rfl; exact ha hqm)
    · intro p
      simp [D.mem]
    · simp [ha,D.len]
    · simp [ha,D.product]
    · change (1 - 1 / (a : ℚ)) * density D.ps = largeRho (insert a S)
      rw [D.rho]
      simp only [largeRho, Finset.prod_insert ha]

private theorem odd_product_list (ps : List ℕ) (h : ∀ p ∈ ps, Odd p) : Odd ps.prod := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    exact (h p (by simp)).mul (ih (fun q hq => h q (by simp [hq])))

private theorem cop_product_list (ps : List ℕ) (p : ℕ) (h : ∀ q ∈ ps, q.Coprime p) :
    ps.prod.Coprime p := by
  induction ps with
  | nil => simp
  | cons q rest ih =>
    exact (h q (by simp)).mul_left (ih (fun t ht => h t (by simp [ht])))

theorem prime_divisor_odd {S : Finset ℕ} (D : PrimeEnumeration S)
    (hS : ∀ p ∈ S, 2<p ∧ p.Prime) {d : ℕ} (hd : d ∣ D.ps.prod) : Odd d := by
  have ho := odd_product_list D.ps (fun p hp => by
    obtain ⟨h2,hpr⟩ := hS p ((D.mem p).mp hp)
    exact hpr.odd_of_ne_two (by omega))
  apply Nat.odd_iff.mpr
  by_contra he
  have h2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
  exact ho.not_two_dvd_nat (h2.trans hd)

theorem prime_divisor_coprime {S : Finset ℕ} (D : PrimeEnumeration S)
    (hS : ∀ p ∈ S, 2<p ∧ p.Prime) {p : ℕ} (hp : p.Prime) (hne : p∉S)
    {d : ℕ} (hd : d ∣ D.ps.prod) : d.Coprime (p^2) := by
  have hc := cop_product_list D.ps p (fun q hq => by
    have hqm := (D.mem q).mp hq
    exact (Nat.coprime_primes (hS q hqm).2 hp).mpr (by rintro rfl; exact hne hqm))
  exact (hc.coprime_dvd_left hd).pow_right 2

def initialError (r : ℕ) : ℚ := if r=0 then 0 else (2:ℚ)^(r-1)

theorem initial_candidates {S : Finset ℕ} (D : PrimeEnumeration S) (b J : ℕ)
    (hS : ∀ p ∈ S, 2<p ∧ p.Prime) (hb : b=1 ∨ b=2) :
    (J:ℚ)*largeRho S - initialError S.card ≤ ((candidateSet D.ps J b).card:ℚ) := by
  classical
  have hp : ∀ p ∈ D.ps, p.Prime := fun p hm => (hS p ((D.mem p).mp hm)).2
  have hd : ∀ d : ℕ, d ∣ D.ps.prod → Odd d := fun _ he => prime_divisor_odd D hS he
  by_cases he : D.ps=[]
  · have hsc : S.card=0 := by simpa only [←D.len,he,List.length_nil]
    have hr : largeRho S=1 := by rw [←D.rho,he]; simp [density]
    simp [candidateSet,he,hsc,hr,initialError]
  · have hlen : 0<D.ps.length := by
      cases h : D.ps with
      | nil => exact False.elim (he h)
      | cons p ps => simp
    have hspos : 0<S.card := by rw [← D.len]; exact hlen
    have hhalf : (2:ℚ)^D.ps.length/2 = initialError S.card := by
      rw [D.len,initialError,if_neg (by omega)]
      conv_lhs => rw [show S.card=S.card-1+1 by omega,pow_succ]
      ring
    have hh : |((candidateSet D.ps J b).card:ℚ) - (J:ℚ)*largeRho S|
        ≤ initialError S.card := by
      rcases hb with rfl | rfl
      · have hh := initial_odd_coprime D.ps D.pair hp hd J
        simpa only [Finset.sum_boole,D.rho,hhalf,candidateSet] using hh
      · have hh := initial_even_coprime D.ps he D.pair hp hd J
        simpa only [Finset.sum_boole,D.rho,hhalf,candidateSet] using hh
    have := (abs_le.mp hh).1
    linarith

end A085265InclusionExclusion

namespace A085265Sieve

private theorem odd_reciprocal_step {p T : ℕ} (hT : 1 ≤ T) (hTp : T < p) :
    1/(p : ℚ)^2 + 1/(2*((p : ℚ)+1)) ≤ 1/(2*(T : ℚ)) := by
  have hpos : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hle : (T : ℚ)+1 ≤ p := by exact_mod_cast (show T+1 ≤ p by omega)
  have hm : 0 < (p : ℚ)-1 := by linarith
  have hp : 0 < (p : ℚ)+1 := by positivity
  have htel : 1/(2*((p : ℚ)-1)) - 1/(2*((p : ℚ)+1)) =
      1/(((p : ℚ)-1)*((p : ℚ)+1)) := by
    field_simp [hm.ne', hp.ne'] <;> ring
  have hrec : 1/(p : ℚ)^2 ≤ 1/(((p : ℚ)-1)*((p : ℚ)+1)) :=
    one_div_le_one_div_of_le (mul_pos hm hp) (by nlinarith)
  have hstart : 1/(2*((p : ℚ)-1)) ≤ 1/(2*(T : ℚ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

private theorem odd_reciprocal_tail_aux (count : ℕ) (P : Finset ℕ)
    (hcard : P.card = count) (T : ℕ) (hT : 1 ≤ T)
    (hP : ∀ p ∈ P, 2 < p ∧ p.Prime) (hcut : ∀ p ∈ P, T < p) :
    (∑ p ∈ P, 1/(p : ℚ)^2) ≤ 1/(2*(T : ℚ)) := by
  induction count generalizing P T with
  | zero =>
    have he := Finset.card_eq_zero.mp hcard
    subst P
    simp only [Finset.sum_empty]
    positivity
  | succ count ih =>
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    let p := P.min' hne
    have hp : p ∈ P := P.min'_mem hne
    have hcard' : (P.erase p).card = count := by
      rw [Finset.card_erase_of_mem hp, hcard] <;> omega
    have hsub {q : ℕ} (hq : q ∈ P.erase p) : q ∈ P := (Finset.mem_erase.mp hq).2
    have hnext (q : ℕ) (hq : q ∈ P.erase p) : p+1 < q := by
      have hdiff := (Finset.mem_erase.mp hq).1
      have hmin : p ≤ q := P.min'_le q (hsub hq)
      obtain ⟨hp2,hpp⟩ := hP p hp
      obtain ⟨hq2,hqp⟩ := hP q (hsub hq)
      obtain ⟨i,hi⟩ := hpp.odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩ := hqp.odd_of_ne_two (by omega)
      omega
    have htail := ih (P.erase p) hcard' (p+1) (by omega)
      (fun q hq => hP q (hsub hq)) hnext
    simp only [Nat.cast_add, Nat.cast_one] at htail
    have hsum := add_le_add (le_refl (1 / (p : ℚ)^2)) htail
    rw [← Finset.add_sum_erase P (fun q => 1/(q : ℚ)^2) hp]
    exact hsum.trans (odd_reciprocal_step hT (hcut p hp))

/-- A finite subset of the odd primes past `T` has reciprocal-square sum at
most `1/(2T)`, by telescoping along successive odd integers. -/
theorem oddPrimeReciprocalTail {P : Finset ℕ} {T : ℕ} (hT : 1 ≤ T)
    (hP : ∀ p ∈ P, 2 < p ∧ p.Prime) (hcut : ∀ p ∈ P, T < p) :
    (∑ p ∈ P, 1/(p : ℚ)^2) ≤ 1/(2*(T : ℚ)) :=
  odd_reciprocal_tail_aux P.card P rfl T hT hP hcut

private def initialOddPrimes : Finset ℕ :=
  (Finset.range 39).filter (fun p => 2 < p ∧ p.Prime)

private theorem initial_reciprocal_sum :
    (∑ p ∈ initialOddPrimes, 1/(p : ℚ)^2) + 1/76 ≤ 21/100 := by decide +kernel

private theorem odd_reciprocal_sum_aux {P : Finset ℕ} (hP : ∀ p ∈ P, 2 < p ∧ p.Prime) :
    (∑ p ∈ P, 1/(p : ℚ)^2) ≤ 21/100 := by
  let small := P.filter (fun p => p ≤ 38)
  let large := P.filter (fun p => ¬p ≤ 38)
  have hsub : small ⊆ initialOddPrimes := by
    intro p hp
    obtain ⟨hmem,hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP p hmem⟩
  have hsmall : (∑ p ∈ small, 1/(p : ℚ)^2) ≤ ∑ p ∈ initialOddPrimes, 1/(p : ℚ)^2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have hlarge := oddPrimeReciprocalTail (P := large) (T := 38) (by decide)
    (fun p hp => hP p (Finset.mem_filter.mp hp).1)
    (fun p hp => by
      have hgt := (Finset.mem_filter.mp hp).2
      omega)
  have hs : (∑ p ∈ small, 1/(p : ℚ)^2) + (∑ p ∈ large, 1/(p : ℚ)^2) =
      ∑ p ∈ P, 1/(p : ℚ)^2 :=
    Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 38) (fun p => 1/(p : ℚ)^2)
  calc
    _ = _ := hs.symm
    _ ≤ _ := add_le_add hsmall hlarge
    _ ≤ _ := by convert initial_reciprocal_sum using 1 <;> norm_num

/-- The global odd-prime bound, credited back for three when disjointness
excludes that prime from the sum. -/
theorem oddPrimeReciprocalSum {P S : Finset ℕ} (hP : ∀ p ∈ P, 2 < p ∧ p.Prime)
    (hdis : Disjoint P S) :
    (∑ p ∈ P, 1/(p : ℚ)^2) ≤ 21/100 - (if 3 ∈ S then 1/9 else 0) := by
  by_cases h3 : 3 ∈ S
  · have hout : 3 ∉ P := fun hp => Finset.disjoint_left.mp hdis hp h3
    have hsum := odd_reciprocal_sum_aux (P := insert 3 P) (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hmem
      · decide
      · exact hP p hmem)
    rw [Finset.sum_insert hout] at hsum
    rw [if_pos h3]
    norm_num at hsum ⊢ <;> linarith
  · simpa [h3] using odd_reciprocal_sum_aux hP

end A085265Sieve

namespace A085265.DyadicPrimeCount

open Finset

def oddPrimesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter (fun p => 2 < p ∧ p.Prime)

def oddPrimeCount (x : ℕ) : ℕ := (oddPrimesUpTo x).card

private lemma mem_oddPrimesUpTo {p x : ℕ} :
    p ∈ oddPrimesUpTo x ↔ p ≤ x ∧ 2 < p ∧ p.Prime := by
  simp [oddPrimesUpTo, Nat.lt_succ_iff]

/-- The primes newly counted between m and x divide the single binomial (x choose m). -/
theorem interval (m x e : ℕ) (hmx : m ≤ x) (hxm : x ≤ 2 * m)
    (he : 0 < e) (hpow : 2^e ≤ m + 1) :
    oddPrimeCount x ≤ oddPrimeCount m + x / e := by
  let T := oddPrimesUpTo x \ oddPrimesUpTo m
  have sub : oddPrimesUpTo m ⊆ oddPrimesUpTo x := by
    intro p hp
    obtain ⟨hpm, ho, hpr⟩ := mem_oddPrimesUpTo.mp hp
    exact mem_oddPrimesUpTo.mpr ⟨hpm.trans hmx, ho, hpr⟩
  have props {p : ℕ} (hp : p ∈ T) : m < p ∧ p ≤ x ∧ p.Prime := by
    obtain ⟨hx, hm⟩ := mem_sdiff.mp hp
    obtain ⟨hpx, ho, hpr⟩ := mem_oddPrimesUpTo.mp hx
    have hmp : m < p := by
      by_contra! h
      exact hm (mem_oddPrimesUpTo.mpr ⟨h, ho, hpr⟩)
    exact ⟨hmp, hpx, hpr⟩
  have hprod : (∏ p ∈ T, p) ∣ x.choose m := by
    apply Finset.prod_primes_dvd
    · exact fun p hp => (props hp).2.2.prime
    · intro p hp
      obtain ⟨hmp, hpx, hpr⟩ := props hp
      exact hpr.dvd_choose hmp (by omega) hpx
  have bound : (2 : ℕ) ^ (e * T.card) ≤ 2 ^ x := calc
    2 ^ (e * T.card) = ∏ _p ∈ T, 2 ^ e := by rw [pow_mul, prod_const]
    _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod' fun _p hp => hpow.trans (props hp).1
    _ ≤ x.choose m := Nat.le_of_dvd (Nat.choose_pos hmx) hprod
    _ ≤ 2 ^ x := Nat.choose_le_two_pow x m
  have hd : T.card ≤ x / e := by
    apply (Nat.le_div_iff_mul_le he).mpr
    simpa only [Nat.mul_comm] using (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  have hcard : T.card + oddPrimeCount m = oddPrimeCount x :=
    card_sdiff_add_card_eq_card sub
  omega

end A085265.DyadicPrimeCount

namespace A085265.DyadicPrimeCount

open Finset

private def smallPrimeMark (v : ℕ) : ℕ := if 2 < v ∧ v.Prime then 1 else 0

private def smallPrimeSegment (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => smallPrimeSegment a h + smallPrimeMark (a+1+h)

private theorem smallPrimeCount_sum (a : ℕ) :
    oddPrimeCount a = ∑ i ∈ range (a+1), smallPrimeMark i := by
  simpa only [oddPrimeCount, oddPrimesUpTo, smallPrimeMark, Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun p : ℕ => 2 < p ∧ p.Prime) (range (a+1))).symm

private theorem smallPrimeSegment_sum (a h : ℕ) :
    (∑ i ∈ range h, smallPrimeMark (a+1+i)) = smallPrimeSegment a h := by
  induction h with
  | zero => simp [smallPrimeSegment]
  | succ h ih => rw [Finset.sum_range_succ, ih, smallPrimeSegment]

private def candidateMark (n d : ℕ) : ℕ :=
  if n ≤ 2 ∨ (1 < d ∧ d < n ∧ n % d = 0) then 0 else 1

private theorem smallPrimeMark_le_candidateMark (n d : ℕ) :
    smallPrimeMark n ≤ candidateMark n d := by
  by_cases hn : 2 < n ∧ n.Prime
  · have hkeep : ¬(n ≤ 2 ∨ (1 < d ∧ d < n ∧ n % d = 0)) := by
      rcases hn with ⟨hn,hpr⟩
      rintro (h | ⟨hd,hs,hm⟩)
      · omega
      · rcases (Nat.dvd_prime hpr).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
    simp [smallPrimeMark, candidateMark, hn, hkeep]
  · simp [smallPrimeMark, hn]

private def candidateSegment (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, q => candidateSegment a h (q/128) + candidateMark (a+1+h) (q%128)

private theorem smallPrimeSegment_le_candidates (a h q : ℕ) :
    smallPrimeSegment a h ≤ candidateSegment a h q := by
  induction h generalizing q with
  | zero => exact Nat.le_refl 0
  | succ h ih =>
    exact Nat.add_le_add (ih (q/128)) (smallPrimeMark_le_candidateMark (a+1+h) (q%128))

private theorem smallPrimeAdvanceUpper (a h c d q : ℕ)
    (ha : oddPrimeCount a ≤ c) (hd : candidateSegment a h q = d) :
    oddPrimeCount (a+h) ≤ c+d := by
  have split : oddPrimeCount (a+h) = oddPrimeCount a + smallPrimeSegment a h := by
    rw [smallPrimeCount_sum (a+h), smallPrimeCount_sum a,
      show a+h+1 = a+1+h by omega, Finset.sum_range_add, smallPrimeSegment_sum]
  rw [split]
  exact Nat.add_le_add ha ((smallPrimeSegment_le_candidates a h q).trans_eq hd)

private theorem smallCountTo0 : oddPrimeCount 0 ≤ 0 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem smallCountTo64 : oddPrimeCount 64 ≤ 17 :=
  smallPrimeAdvanceUpper 0 64 0 17 0x2000800206080020008182000800206080020a08182000800206082820008182000800206080020e08182000828206080020008182
    smallCountTo0 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo128 : oddPrimeCount 128 ≤ 30 :=
  smallPrimeAdvanceUpper 64 64 17 13 0xa08002060800200081820e0800206080020a081820008382060828200081820008002060800200081820008282060838216081820a08002
    smallCountTo64 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo192 : oddPrimeCount 192 ≤ 42 :=
  smallPrimeAdvanceUpper 128 64 30 12 0x6080020e08182000800206085820a081820008002060828200081820e0800206080021a081820008282060800200081820a085820608002
    smallCountTo128 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo256 : oddPrimeCount 256 ≤ 53 :=
  smallPrimeAdvanceUpper 192 64 42 11 0x8182000800206083820a08182160800206082820e081821a08002060800200081820008282060800200081820a0868206080021608182
    smallCountTo192 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo320 : oddPrimeCount 320 ≤ 65 :=
  smallPrimeAdvanceUpper 256 64 53 12 0x838206080020a08182000800206082820008182000800206083822208182000828206086820e081820a08002060800200081820008582
    smallCountTo256 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo384 : oddPrimeCount 384 ≤ 75 :=
  smallPrimeAdvanceUpper 320 64 65 10 0x6088820a081820e08002060828200081821608382060800200081820008282060800226081820a08002060838200081821a080020608002
    smallCountTo320 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo448 : oddPrimeCount 448 ≤ 85 :=
  smallPrimeAdvanceUpper 384 64 75 10 0xa081820008882060828200081820008682060858200081820e08282060800200081820a0838206080020008182260800206080020a08182
    smallCountTo384 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo512 : oddPrimeCount 512 ≤ 96 :=
  smallPrimeAdvanceUpper 448 64 85 11 0x858206082820008182000800206080020e08182160828206080021a081820a08002060800222081820e0800206080020a081820008382
    smallCountTo448 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo576 : oddPrimeCount 576 ≤ 104 :=
  smallPrimeAdvanceUpper 512 64 96 8 0x6082821608182000800206088822e081821a08282060838200081820a0800206089820e08182000868206080020a0818200080020608282
    smallCountTo512 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo605 : oddPrimeCount 605 ≤ 109 :=
  smallPrimeAdvanceUpper 576 29 104 5 0x40c107042c1030400113040c10004141030400100040c105
    smallCountTo576 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo611 : oddPrimeCount 611 ≤ 110 :=
  smallPrimeAdvanceUpper 605 6 109 1 0x100040c10d
    smallCountTo605 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo615 : oddPrimeCount 615 ≤ 111 :=
  smallPrimeAdvanceUpper 611 4 110 1 0x400103
    smallCountTo611 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo617 : oddPrimeCount 617 ≤ 112 :=
  smallPrimeAdvanceUpper 615 2 111 1 0x100
    smallCountTo615 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo629 : oddPrimeCount 629 ≤ 113 :=
  smallPrimeAdvanceUpper 617 12 112 1 0x400103041c105040c111
    smallCountTo617 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo641 : oddPrimeCount 641 ≤ 115 :=
  smallPrimeAdvanceUpper 629 12 113 2 0x4001030414107040c100
    smallCountTo629 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo651 : oddPrimeCount 651 ≤ 117 :=
  smallPrimeAdvanceUpper 641 10 115 2 0x100040c100042c103
    smallCountTo641 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo659 : oddPrimeCount 659 ≤ 119 :=
  smallPrimeAdvanceUpper 651 8 117 2 0x400105040c100
    smallCountTo651 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo671 : oddPrimeCount 671 ≤ 120 :=
  smallPrimeAdvanceUpper 659 12 119 1 0x4001030414117040c10b
    smallCountTo659 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo681 : oddPrimeCount 681 ≤ 122 :=
  smallPrimeAdvanceUpper 671 10 120 2 0x100040c100041c103
    smallCountTo671 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo699 : oddPrimeCount 699 ≤ 124 :=
  smallPrimeAdvanceUpper 681 18 122 2 0x10004141030434100040c1050444103
    smallCountTo681 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo731 : oddPrimeCount 731 ≤ 128 :=
  smallPrimeAdvanceUpper 699 32 124 4 0x400113040c1070400103045c105040c100041c1030414100040c111
    smallCountTo699 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo759 : oddPrimeCount 759 ≤ 133 :=
  smallPrimeAdvanceUpper 731 28 128 5 0x400103042c100040c1000414103041c100040c1050400103
    smallCountTo731 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo809 : oddPrimeCount 809 ≤ 139 :=
  smallPrimeAdvanceUpper 759 50 133 6 0x100041c1030434100040c1000414103044c10b040c1050400103041c10d040c1000444103042c105040c100
    smallCountTo759 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo841 : oddPrimeCount 841 ≤ 145 :=
  smallPrimeAdvanceUpper 809 32 139 6 0x4001030414113040c10004001030400100040c1070414103040011d
    smallCountTo809 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo881 : oddPrimeCount 881 ≤ 151 :=
  smallPrimeAdvanceUpper 841 40 145 6 0x40c105041c103045c100040c10004001030400105040c10b04341030414100040c100
    smallCountTo841 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo939 : oddPrimeCount 939 ≤ 158 :=
  smallPrimeAdvanceUpper 881 58 151 7 0x100040c100041c103044c105040c11d04441030414100040c100042c103041c100040c10d04141030400107040c1050400103
    smallCountTo881 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1003 : oddPrimeCount 1003 ≤ 167 :=
  smallPrimeAdvanceUpper 939 64 158 9 0x400117040c10004341030400105040c107047c1030414100040c100041c103040010b040c1000414103045c100040c1050400103041c111
    smallCountTo939 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1017 : oddPrimeCount 1017 ≤ 169 :=
  smallPrimeAdvanceUpper 1003 14 167 2 0x103044c100040c1000414103
    smallCountTo1003 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1081 : oddPrimeCount 1081 ≤ 179 :=
  smallPrimeAdvanceUpper 1017 64 169 10 0x400100040c10504341030400100040c1110400103041c105040c10004001030414107040c1000400103042c100040c11d04141030434117
    smallCountTo1017 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1101 : oddPrimeCount 1101 ≤ 183 :=
  smallPrimeAdvanceUpper 1081 20 179 4 0x40c10504001030400100040c100041c103
    smallCountTo1081 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1165 : oddPrimeCount 1165 ≤ 191 :=
  smallPrimeAdvanceUpper 1101 64 183 8 0x400105040c100042c1030414100040c1130400103041c100040c10b04141030444107040c105047c1030400100040c10d044c1030400105
    smallCountTo1101 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1199 : oddPrimeCount 1199 ≤ 195 :=
  smallPrimeAdvanceUpper 1165 34 191 4 0x103041c100040c105042c1030400107040c10004741030400105040c10b
    smallCountTo1165 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1263 : oddPrimeCount 1263 ≤ 204 :=
  smallPrimeAdvanceUpper 1199 64 195 9 0x4001030414111040c10704001030400117040c10004141030400100040c1050400103044410b040c11d0400103041c105040c1000434103
    smallCountTo1199 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1327 : oddPrimeCount 1327 ≤ 216 :=
  smallPrimeAdvanceUpper 1263 64 204 12 0x414107040c11f044c1030400100040c10004141030400100040c10504001030400100040c100041c1030434105040c10004001030414100
    smallCountTo1263 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1359 : oddPrimeCount 1359 ≤ 216 :=
  smallPrimeAdvanceUpper 1327 32 216 0 0x40c10b047c103041c10d040c1110414103044c107040c105045c103
    smallCountTo1327 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1423 : oddPrimeCount 1423 ≤ 223 :=
  smallPrimeAdvanceUpper 1359 64 216 7 0x40011d040c10004941030400105040c10704001030414113040c10d041c103042c100040c11704141030400111040c1050434103041c100
    smallCountTo1359 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1487 : oddPrimeCount 1487 ≤ 235 :=
  smallPrimeAdvanceUpper 1423 64 223 12 0x40c10004001030400105040c100042c1030414100040c1000400103047c100040c10704141030434100040c105041c1030400100040c100
    smallCountTo1423 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1551 : oddPrimeCount 1551 ≤ 243 :=
  smallPrimeAdvanceUpper 1487 64 235 8 0x4001030400105040c100044c103041410b040c10004441030494107040c1000414103042c100040c1050474103045c100040c1070400103
    smallCountTo1487 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1557 : oddPrimeCount 1557 ≤ 244 :=
  smallPrimeAdvanceUpper 1551 6 243 1 0x1000414103
    smallCountTo1551 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1621 : oddPrimeCount 1621 ≤ 256 :=
  smallPrimeAdvanceUpper 1557 64 244 12 0x400107040c1050400103040010b040c11304001030400105040c10704941030414100040c100041c1030400100040c10004141030400100
    smallCountTo1557 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1685 : oddPrimeCount 1685 ≤ 262 :=
  smallPrimeAdvanceUpper 1621 64 256 6 0x40c1050400103041c117040c100042c103047c105040c11104341030414100040c10b04001030400100040c1070414103045c129040c105
    smallCountTo1621 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1749 : oddPrimeCount 1749 ≤ 271 :=
  smallPrimeAdvanceUpper 1685 64 262 9 0x41c103044c100040c10004001030434105040c10004741030414111040c1000400103042c107040c10004141030494100040c1050400103
    smallCountTo1685 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1813 : oddPrimeCount 1813 ≤ 279 :=
  smallPrimeAdvanceUpper 1749 64 271 8 0x444100040c107040010304a4105040c11d041c1030414100040c10d04001030400100040c10b0414103041c100040c10504341030400107
    smallCountTo1749 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1829 : oddPrimeCount 1829 ≤ 280 :=
  smallPrimeAdvanceUpper 1813 16 279 1 0x40c11704441030400105040c11f
    smallCountTo1813 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1893 : oddPrimeCount 1893 ≤ 289 :=
  smallPrimeAdvanceUpper 1829 64 280 9 0x400103041410b040c107044c103040012b040c1110414103042c100040c10504001030400100040c1000400103041c105040c100047c103
    smallCountTo1829 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo1957 : oddPrimeCount 1957 ≤ 296 :=
  smallPrimeAdvanceUpper 1893 64 289 7 0x414107040c100042c1030400117040c1000414103044c111040c10504a41030400100040c10d041c1030474105040c10004001030414113
    smallCountTo1893 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2021 : oddPrimeCount 2021 ≤ 305 :=
  smallPrimeAdvanceUpper 1957 64 296 9 0x40c1250434103041c10b040c10004141030400107040c1050400103042c100040c10004001030400105040c10704001030414100040c12b
    smallCountTo1957 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2047 : oddPrimeCount 2047 ≤ 308 :=
  smallPrimeAdvanceUpper 2021 26 305 3 0x107040c1000400103044c105040c10004341030414117
    smallCountTo2021 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2111 : oddPrimeCount 2111 ≤ 317 :=
  smallPrimeAdvanceUpper 2047 64 308 9 0x40c1070400103042c11d040c10004141030400113040c105047c1030400100040c1000400103041c105040c100042c1030414107040c100
    smallCountTo2047 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2175 : oddPrimeCount 2175 ≤ 325 :=
  smallPrimeAdvanceUpper 2111 64 317 8 0x400103047410d040c10b04141030400100040c10504001030400100040c113041c1030400105040c1110400103041410b040c10d04a4103
    smallCountTo2111 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2239 : oddPrimeCount 2239 ≤ 332 :=
  smallPrimeAdvanceUpper 2175 64 325 7 0x41c100040c1250414103042c107040c1050434103047c100040c10004bc1030400105040c10704001030414111040c117041c1030400100
    smallCountTo2175 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2303 : oddPrimeCount 2303 ≤ 341 :=
  smallPrimeAdvanceUpper 2239 64 332 9 0x40c10004141030434100040c1050494103041c11f040c10004001030400105040c12b04001030414100040c11d0400103040010b040c107
    smallCountTo2239 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2367 : oddPrimeCount 2367 ≤ 349 :=
  smallPrimeAdvanceUpper 2303 64 341 8 0x4141030400100040c105041c103042c117040c10d04441030400105040c10004001030414100040c10004341030400107040c1110414103
    smallCountTo2303 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2421 : oddPrimeCount 2421 ≤ 358 :=
  smallPrimeAdvanceUpper 2367 54 349 9 0x11704001030414100040c1000400103041c100040c10004141030400107040c10504741030400113040c10004a4103
    smallCountTo2367 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2485 : oddPrimeCount 2485 ≤ 366 :=
  smallPrimeAdvanceUpper 2421 64 358 8 0x400105040c107042c1030414100040c100041c103040011f040c10b04141030400117040c1050400103041c100040c10004941030434105
    smallCountTo2421 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2549 : oddPrimeCount 2549 ≤ 372 :=
  smallPrimeAdvanceUpper 2485 64 366 6 0x40c11304bc103041410b040c1290400103045c10d040c1070414103042c100040c105041c1030400111040c12b04001030400105040c100
    smallCountTo2485 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2613 : oddPrimeCount 2613 ≤ 378 :=
  smallPrimeAdvanceUpper 2549 64 372 6 0x4001030414100040c10d042c1030444107040c11f0414103040011d040c10504341030400100040c107045c103044c105040c100041c103
    smallCountTo2549 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2677 : oddPrimeCount 2677 ≤ 387 :=
  smallPrimeAdvanceUpper 2613 64 378 9 0x414100040c10004ac103049410b040c1000414103041c113040c1050400103042c107040c10004001030400105040c11104001030414100
    smallCountTo2613 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2741 : oddPrimeCount 2741 ≤ 399 :=
  smallPrimeAdvanceUpper 2677 64 387 12 0x40c10704001030400100040c10004141030400125040c10504001030400100040c10b0400103041c105040c10004001030414107040c100
    smallCountTo2677 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2805 : oddPrimeCount 2805 ≤ 408 :=
  smallPrimeAdvanceUpper 2741 64 399 9 0x43410304a4100040c1000414103047c10b040c1050400103044412f040c100041c103042c105040c10004001030414100040c1000400103
    smallCountTo2741 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2869 : oddPrimeCount 2869 ≤ 415 :=
  smallPrimeAdvanceUpper 2805 64 408 7 0x41c135040c11d04141030400107040c105042c103044c100040c10004441030400105040c10704001030414100040c100041c10304bc113
    smallCountTo2805 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2933 : oddPrimeCount 2933 ≤ 422 :=
  smallPrimeAdvanceUpper 2869 64 415 7 0x40c10d0414103040012b040c1050400103041c10b040c10004341030400105040c10004a41030414100040c1170494103040011d040c107
    smallCountTo2869 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo2951 : oddPrimeCount 2951 ≤ 423 :=
  smallPrimeAdvanceUpper 2933 18 422 1 0x105040c10004441030414107040c10d
    smallCountTo2933 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3015 : oddPrimeCount 3015 ≤ 431 :=
  smallPrimeAdvanceUpper 2951 64 423 8 0x400103040010b040c10004141030400100040c1050434103042c113040c11d041c10304a4105040c1000400103041411f040c100045c103
    smallCountTo2951 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3079 : oddPrimeCount 3079 ≤ 439 :=
  smallPrimeAdvanceUpper 3015 64 431 8 0x41c100040c10004141030434107040c10504001030400111040c10b040010304ac105040c10704001030414100040c125041c1030444100
    smallCountTo3015 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3143 : oddPrimeCount 3143 ≤ 445 :=
  smallPrimeAdvanceUpper 3079 64 439 6 0x40c1000414103040010b040c105044c103041c11d040c10d0400103042c105040c10004001030414135040c11f0434103040012b040c107
    smallCountTo3079 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3207 : oddPrimeCount 3207 ≤ 452 :=
  smallPrimeAdvanceUpper 3143 64 445 7 0x41410304bc117040c105041c1030474100040c1000400103044c105040c10b04001030414100040c100047c103045c107040c1000414103
    smallCountTo3143 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3271 : oddPrimeCount 3271 ≤ 461 :=
  smallPrimeAdvanceUpper 3207 64 452 9 0x40010d040c1050400103040010b040c107040010304d4105040c129041c1030414111040c10004001030400100040c10d0414103041c100
    smallCountTo3207 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3335 : oddPrimeCount 3335 ≤ 469 :=
  smallPrimeAdvanceUpper 3271 64 461 8 0x40c10504741030444107040c113042c1030494105040c10004001030414100040c1070400103047c100040c10004141030400100040c105
    smallCountTo3271 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3399 : oddPrimeCount 3399 ≤ 477 :=
  smallPrimeAdvanceUpper 3335 64 469 8 0x4bc1030434100040c1000444103041c105040c10004001030414107040c1000400103042c11f040c11104141030400100040c10504ac103
    smallCountTo3335 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3463 : oddPrimeCount 3463 ≤ 484 :=
  smallPrimeAdvanceUpper 3399 64 477 7 0x44c129040c100041c1030400105040c10d042c1030414117040c12f0400103041c113040c10b04141030400107040c10504001030400100
    smallCountTo3399 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3527 : oddPrimeCount 3527 ≤ 491 :=
  smallPrimeAdvanceUpper 3463 64 484 7 0x40c1000400103045c105040c10704ec103041410b040c100041c1030434100040c11f0414103042c100040c1050400103041c10d040c100
    smallCountTo3463 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3591 : oddPrimeCount 3591 ≤ 501 :=
  smallPrimeAdvanceUpper 3527 64 491 10 0x4001030400105040c10004001030414100040c135042c1030400100040c107041410304ac100040c105041c1030400100040c1110494103
    smallCountTo3527 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3655 : oddPrimeCount 3655 ≤ 509 :=
  smallPrimeAdvanceUpper 3591 64 501 8 0x400105040c13b04341030414100040c11704001030400107040c1000414103044c100040c1050400103042c100040c10704a41030434105
    smallCountTo3591 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3707 : oddPrimeCount 3707 ≤ 516 :=
  smallPrimeAdvanceUpper 3655 52 509 7 0x40c100041c1030414113040c1000400103040010d040c11d0414103041c100040c10504001030400107040c10b
    smallCountTo3655 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3771 : oddPrimeCount 3771 ≤ 524 :=
  smallPrimeAdvanceUpper 3707 64 516 8 0x40010304bc105040c10004f41030414100040c10704001030494100040c1130414103045c10b040c10504341030400135040c1000400103
    smallCountTo3707 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3835 : oddPrimeCount 3835 ≤ 531 :=
  smallPrimeAdvanceUpper 3771 64 524 7 0x41c105040c100044c1030414107040c1110400103040011d040c10004141030434125040c105042c1030400100040c12b041c1030400105
    smallCountTo3771 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3899 : oddPrimeCount 3899 ≤ 538 :=
  smallPrimeAdvanceUpper 3835 64 531 7 0x40c10b045c1030414100040c1000400103041c111040c100041410304d4107040c1050400103040010b040c10d04001030444105040c107
    smallCountTo3835 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo3963 : oddPrimeCount 3963 ≤ 547 :=
  smallPrimeAdvanceUpper 3899 64 538 9 0x4bc1030414100040c100041c1030400100040c10004141030400100040c105047c103041c100040c100042c10304ec105040c1250444103
    smallCountTo3899 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4027 : oddPrimeCount 4027 ≤ 556 :=
  smallPrimeAdvanceUpper 3963 64 547 9 0x414100040c10b047410304a4117040c1070414103040010d040c105041c1030400100040c100044c1030400105040c10004001030414100
    smallCountTo3963 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4091 : oddPrimeCount 4091 ≤ 562 :=
  smallPrimeAdvanceUpper 4027 64 556 6 0x40c11d0494103042c107040c10d04141030400100040c1050400103047c111040c10704341030400105040c100041c103041413d040c100
    smallCountTo4027 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4095 : oddPrimeCount 4095 ≤ 563 :=
  smallPrimeAdvanceUpper 4091 4 562 1 0x400103
    smallCountTo4091 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4159 : oddPrimeCount 4159 ≤ 572 :=
  smallPrimeAdvanceUpper 4095 64 563 9 0x444100040c10b0414103041c100040c105045c1030434107040c10004001030400105040c10004a4103041410b040c10704001030400100
    smallCountTo4095 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4223 : oddPrimeCount 4223 ≤ 577 :=
  smallPrimeAdvanceUpper 4159 64 572 5 0x40c1170414103042c12b040c1050400103049412f040c13504ec103041c105040c10d04001030414107040c100042c1030400100040c129
    smallCountTo4159 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4287 : oddPrimeCount 4287 ≤ 587 :=
  smallPrimeAdvanceUpper 4223 64 577 10 0x4141030400100040c105044c1030400100040c11f041c1030400105040c10004001030414111040c1000400103041c10b040c1000414103
    smallCountTo4223 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4351 : oddPrimeCount 4351 ≤ 593 :=
  smallPrimeAdvanceUpper 4287 64 587 6 0x400107040c1050400103042c10d040c13b047c103044c105040c10704741030414100040c13d041c1030400100040c12b04141030400113
    smallCountTo4287 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4407 : oddPrimeCount 4407 ≤ 598 :=
  smallPrimeAdvanceUpper 4351 56 593 5 0x40c1050400103041c100040c10b04441030400105040c11d04341030414129040c100045c1030400135040c1070414103
    smallCountTo4351 (by decide +kernel)

theorem base_4407 : oddPrimeCount 4407 ≤ 598 := smallCountTo4407

set_option maxRecDepth 10000 in
private theorem smallCountTo4471 : oddPrimeCount 4471 ≤ 606 :=
  smallPrimeAdvanceUpper 4407 64 598 8 0x40010b040c105041c1030400100040c11304ac103042c105040c11704001030414100040c10004f41030400107040c100041410304a4111
    smallCountTo4407 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4535 : oddPrimeCount 4535 ≤ 614 :=
  smallPrimeAdvanceUpper 4471 64 606 8 0x40c105042c1030400100040c107050c1030400105040c10b041c1030414100040c10d04001030400100040c1000414103041c117040c105
    smallCountTo4471 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4599 : oddPrimeCount 4599 ≤ 621 :=
  smallPrimeAdvanceUpper 4535 64 614 7 0x434103044c107040c10004001030474105040c12f04001030414100040c1070444103045c113040c10004141030434100040c1050400103
    smallCountTo4535 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4663 : oddPrimeCount 4663 ≤ 630 :=
  smallPrimeAdvanceUpper 4599 64 621 9 0x4ac100040c111042c103041c105040c11f04001030414107040c10b04a41030400100040c10004141030400100040c105040010304ec100
    smallCountTo4599 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4727 : oddPrimeCount 4727 ≤ 636 :=
  smallPrimeAdvanceUpper 4663 64 630 6 0x40c10d041c1030400105040c100047c103041412b040c1000434103041c125040c10004141030444107040c10504d41030400100040c11d
    smallCountTo4663 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4791 : oddPrimeCount 4791 ≤ 643 :=
  smallPrimeAdvanceUpper 4727 64 636 7 0x4001030400105040c107042c103041412f040c100041c103050c100040c10b0414103044c10d040c1050444103041c100040c1000400103
    smallCountTo4727 (by decide +kernel)

theorem base_4791 : oddPrimeCount 4791 ≤ 643 := smallCountTo4791

set_option maxRecDepth 10000 in
private theorem smallCountTo4855 : oddPrimeCount 4855 ≤ 649 :=
  smallPrimeAdvanceUpper 4791 64 643 6 0x400105040c1000400103041410b040c1110400103040013d040c1070414103042c100040c105041c10304bc11d040c1250434103045c105
    smallCountTo4791 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4919 : oddPrimeCount 4919 ≤ 656 :=
  smallPrimeAdvanceUpper 4855 64 649 7 0x40c12b0400103041411f040c100042c1030400107040c11304141030400143040c10504ec1030434100040c10704001030444105040c100
    smallCountTo4855 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo4983 : oddPrimeCount 4983 ≤ 665 :=
  smallPrimeAdvanceUpper 4919 64 656 9 0x41c103041410d040c1000400103040010b040c1000414103041c100040c1050400103042c107040c10004001030400105040c10d0444103
    smallCountTo4919 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5047 : oddPrimeCount 5047 ≤ 674 :=
  smallPrimeAdvanceUpper 4983 64 665 9 0x414100040c1070400103044c100040c10004141030400100040c10504741030400100040c10b04bc103041c105040c100051c1030414107
    smallCountTo4983 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5111 : oddPrimeCount 5111 ≤ 682 :=
  smallPrimeAdvanceUpper 5047 64 674 8 0x40c100047c1030434100040c13d0414103049410b040c1050400103040010d040c100041c103042c105040c10004001030414100040c113
    smallCountTo5047 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5175 : oddPrimeCount 5175 ≤ 688 :=
  smallPrimeAdvanceUpper 5111 64 682 6 0x400103041c100040c12f0414103045c107040c105042c10304d4125040c100044c1030400105040c10704341030414100040c100041c103
    smallCountTo5111 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5239 : oddPrimeCount 5239 ≤ 696 :=
  smallPrimeAdvanceUpper 5175 64 688 8 0x47c100040c1470414103040011d040c1050400103041c10b040c12904001030434105040c111045c1030414100040c1000400103040010d
    smallCountTo5175 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5279 : oddPrimeCount 5279 ≤ 699 :=
  smallPrimeAdvanceUpper 5239 40 696 3 0x40c1070414103047413b040c105041c1030400113040c117042c1030400105040c100
    smallCountTo5239 (by decide +kernel)

theorem base_5279 : oddPrimeCount 5279 ≤ 699 := smallCountTo5279

set_option maxRecDepth 10000 in
private theorem smallCountTo5343 : oddPrimeCount 5343 ≤ 705 :=
  smallPrimeAdvanceUpper 5279 64 699 6 0x4001030414111040c10b050c1030400107040c1000414103040012f040c10504341030444100040c10705241030400105040c113041c103
    smallCountTo5279 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5407 : oddPrimeCount 5407 ≤ 712 :=
  smallPrimeAdvanceUpper 5343 64 705 7 0x414100040c10004d4103042c117040c11f0414103041c129040c105044c1030400107040c10004441030400105040c100042c1030414100
    smallCountTo5343 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5471 : oddPrimeCount 5471 ≤ 721 :=
  smallPrimeAdvanceUpper 5407 64 712 9 0x40c10704001030400100040c10b041410304f4100040c10504001030400100040c10d0400103041c105040c13504ac1030414107040c100
    smallCountTo5407 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5535 : oddPrimeCount 5535 ≤ 731 :=
  smallPrimeAdvanceUpper 5471 64 721 10 0x4341030400100040c1000414103042c111040c105045c1030400100040c100041c1030494105040c10004001030414100040c100042c103
    smallCountTo5471 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5599 : oddPrimeCount 5599 ≤ 737 :=
  smallPrimeAdvanceUpper 5535 64 731 6 0x41c11d040c1170414103047c107040c1050400103050c100040c11304001030400105040c10704001030414125040c100041c103047410b
    smallCountTo5535 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5663 : oddPrimeCount 5663 ≤ 745 :=
  smallPrimeAdvanceUpper 5599 64 737 8 0x40c10d0414103051c11f040c10504a4103041c100040c111043410304ac105040c10004001030414100040c10004001030400100040c107
    smallCountTo5599 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5727 : oddPrimeCount 5727 ≤ 752 :=
  smallPrimeAdvanceUpper 5663 64 745 7 0x4141030400135040c105041c1030434100040c10b04001030400105040c1290400103041410d040c10004741030400107040c13b0414103
    smallCountTo5663 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5791 : oddPrimeCount 5791 ≤ 759 :=
  smallPrimeAdvanceUpper 5727 64 752 7 0x44410b040c10504001030400100040c1070400103042c105040c10d041c1030414149040c11d045c10304d4100040c1000414103041c100
    smallCountTo5727 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5855 : oddPrimeCount 5855 ≤ 768 :=
  smallPrimeAdvanceUpper 5791 64 759 9 0x40c105042c1030400107040c10004941030400105040c10b04001030414100040c107044c1030434100040c10004141030400100040c105
    smallCountTo5791 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5865 : oddPrimeCount 5865 ≤ 770 :=
  smallPrimeAdvanceUpper 5855 10 768 2 0x100040c100042c103
    smallCountTo5855 (by decide +kernel)

theorem base_5865 : oddPrimeCount 5865 ≤ 770 := smallCountTo5865

set_option maxRecDepth 10000 in
private theorem smallCountTo5929 : oddPrimeCount 5929 ≤ 778 :=
  smallPrimeAdvanceUpper 5865 64 770 8 0x400100040c10704141030400100040c105041c10304ac147040c10004441030400105040c113045c103041413d040c11f04001030400107
    smallCountTo5865 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo5993 : oddPrimeCount 5993 ≤ 782 :=
  smallPrimeAdvanceUpper 5929 64 778 4 0x40c1110414103040010d040c105044c103042c100040c10704ec103050c105040c12f041c103041412b040c100047c1030400135040c10d
    smallCountTo5929 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6057 : oddPrimeCount 6057 ≤ 789 :=
  smallPrimeAdvanceUpper 5993 64 782 7 0x414103041c111040c10504001030400107040c10b0434103044c105040c10004941030414100040c10704001030400117040c1000414103
    smallCountTo5993 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6121 : oddPrimeCount 6121 ≤ 797 :=
  smallPrimeAdvanceUpper 6057 64 789 8 0x52410b040c10504001030434100040c13b0400103041c105040c10004001030414107040c1000444103047c129040c10004141030474100
    smallCountTo6057 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6185 : oddPrimeCount 6185 ≤ 803 :=
  smallPrimeAdvanceUpper 6121 64 797 6 0x40c105042c1030400100040c111041c1030400105040c10b0400103041412f040c13d0400103041c11f040c10004141030494107040c105
    smallCountTo6121 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6249 : oddPrimeCount 6249 ≤ 811 :=
  smallPrimeAdvanceUpper 6185 64 803 8 0x45c10304a410b040c10004001030400105040c10704001030414100040c100041c1030434100040c1170414103044414f040c1050400103
    smallCountTo6185 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6313 : oddPrimeCount 6313 ≤ 820 :=
  smallPrimeAdvanceUpper 6249 64 811 9 0x41c10d040c100042c1030400105040c10004001030414100040c10b04f41030400113040c10704141030400100040c105041c103040013b
    smallCountTo6249 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6377 : oddPrimeCount 6377 ≤ 830 :=
  smallPrimeAdvanceUpper 6313 64 820 10 0x40c100051c1030400105040c10004341030414100040c1110400103042c107040c10004141030400100040c1050400103045c100040c107
    smallCountTo6313 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6441 : oddPrimeCount 6441 ≤ 835 :=
  smallPrimeAdvanceUpper 6377 64 830 5 0x4001030434105040c100041c1030414100040c125044c10304ac10d040c10b0414103041c100040c105040010304ec107040c12904bc103
    smallCountTo6377 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6505 : oddPrimeCount 6505 ≤ 841 :=
  smallPrimeAdvanceUpper 6441 64 835 6 0x444105040c1000400103041410b040c107045c1030474100040c1000414103042c100040c1050434103040012b040c149050c103041c105
    smallCountTo6441 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6569 : oddPrimeCount 6569 ≤ 848 :=
  smallPrimeAdvanceUpper 6505 64 841 7 0x40c11704441030414107040c100042c10304f4100040c12f0414103043411f040c10504001030400100040c14f041c1030400105040c100
    smallCountTo6505 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6633 : oddPrimeCount 6633 ≤ 854 :=
  smallPrimeAdvanceUpper 6569 64 848 6 0x4001030414100040c1000474103041c10b040c11304141030400107040c1050400103042c111040c10d04001030494105040c107044c103
    smallCountTo6569 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6657 : oddPrimeCount 6657 ≤ 856 :=
  smallPrimeAdvanceUpper 6633 24 854 2 0x414100040c11d041c103044413d040c1000414103
    smallCountTo6633 (by decide +kernel)

theorem base_6657 : oddPrimeCount 6657 ≤ 856 := smallCountTo6657

set_option maxRecDepth 10000 in
private theorem smallCountTo6721 : oddPrimeCount 6721 ≤ 866 :=
  smallPrimeAdvanceUpper 6657 64 856 10 0x400100040c10504ec103041c100040c10b040010304a4105040c10004001030414125040c1000400103044c100040c1070414103040010b
    smallCountTo6657 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6785 : oddPrimeCount 6785 ≤ 872 :=
  smallPrimeAdvanceUpper 6721 64 866 6 0x40c105041c10304d4100040c100045c103042c105040c11104ac103041411d040c1000400103050c107040c10d04141030400100040c105
    smallCountTo6721 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6849 : oddPrimeCount 6849 ≤ 880 :=
  smallPrimeAdvanceUpper 6785 64 872 8 0x42c1030400100040c10704341030400105040c10b041c1030414111040c11304001030400100040c1000414103041c100040c10504a4103
    smallCountTo6785 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6913 : oddPrimeCount 6913 ≤ 888 :=
  smallPrimeAdvanceUpper 6849 64 880 8 0x434107040c100044c1030400105040c1000400103041410d040c1070400103051c153040c13d04141030400143040c1050400103040011f
    smallCountTo6849 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo6977 : oddPrimeCount 6977 ≤ 896 :=
  smallPrimeAdvanceUpper 6913 64 888 8 0x40c100042c103041c105040c10d04741030414107040c10b04d41030400100040c11104141030400100040c10504001030400113040c100
    smallCountTo6913 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7041 : oddPrimeCount 7041 ≤ 904 :=
  smallPrimeAdvanceUpper 6977 64 896 8 0x41c1030400105040c11d04001030414100040c10004bc103041c12b040c10004141030400107040c1050400103053c10d040c11f0400103
    smallCountTo6977 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7105 : oddPrimeCount 7105 ≤ 909 :=
  smallPrimeAdvanceUpper 7041 64 904 5 0x400105040c107042c1030414100040c117041c1030494100040c10b04141030400149040c105044c103041c129040c12f047c1030400105
    smallCountTo7041 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7169 : oddPrimeCount 7169 ≤ 915 :=
  smallPrimeAdvanceUpper 7105 64 909 6 0x40c1000434103041410b040c10004441030400100040c1070414103042c125040c105041c1030400117040c11104001030434105040c143
    smallCountTo7105 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7233 : oddPrimeCount 7233 ≤ 923 :=
  smallPrimeAdvanceUpper 7169 64 915 8 0x51c1030414100040c12b042c1030400107040c1000414103045c113040c10504001030400100040c1070400103047c105040c100041c103
    smallCountTo7169 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7297 : oddPrimeCount 7297 ≤ 929 :=
  smallPrimeAdvanceUpper 7233 64 923 6 0x414100040c10d0400103040010b040c1000414103041c135040c1050434103042c107040c11304741030400105040c125045c1030414100
    smallCountTo7233 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7361 : oddPrimeCount 7361 ≤ 936 :=
  smallPrimeAdvanceUpper 7297 64 929 7 0x40c107050c1030400100040c14704141030434100040c10504441030400100040c10b04a4103041c105040c10004001030414107040c111
    smallCountTo7297 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7425 : oddPrimeCount 7425 ≤ 940 :=
  smallPrimeAdvanceUpper 7361 64 936 4 0x49410304d4100040c149041410304bc10b040c105054c103044c100040c10d041c103042c105040c11f04001030414100040c1290434103
    smallCountTo7361 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7489 : oddPrimeCount 7489 ≤ 948 :=
  smallPrimeAdvanceUpper 7425 64 940 8 0x41c111040c100041410304ac107040c105042c103040011d040c10004001030444105040c107047c1030414100040c100041c1030400100
    smallCountTo7425 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7553 : oddPrimeCount 7553 ≤ 957 :=
  smallPrimeAdvanceUpper 7489 64 948 9 0x40c13b0414103040010d040c1050400103041c10b040c10005241030400105040c10004441030414100040c100044c1030400100040c107
    smallCountTo7489 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7617 : oddPrimeCount 7617 ≤ 966 :=
  smallPrimeAdvanceUpper 7553 64 957 9 0x4141030400100040c105041c103050c100040c100042c1030400105040c10004001030414147040c10b04001030400107040c1170414103
    smallCountTo7553 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7679 : oddPrimeCount 7679 ≤ 972 :=
  smallPrimeAdvanceUpper 7617 62 966 6 0x1130400103041411d040c10d0444103041c100040c10004141030400107040c105043410304bc14f040c10b04001030400105040c107
    smallCountTo7617 (by decide +kernel)

theorem base_7679 : oddPrimeCount 7679 ≤ 972 := smallCountTo7679

set_option maxRecDepth 10000 in
private theorem smallCountTo7743 : oddPrimeCount 7743 ≤ 981 :=
  smallPrimeAdvanceUpper 7679 64 972 9 0x4001030414100040c100041c10304ac100040c1000414103043410b040c1050400103041c100040c10004ec103042c105040c1470400103
    smallCountTo7679 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7807 : oddPrimeCount 7807 ≤ 986 :=
  smallPrimeAdvanceUpper 7743 64 981 5 0x41413d040c11704001030400100040c10704141030444113040c105041c103047c12b040c10d04001030400105040c10b04741030414125
    smallCountTo7743 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7871 : oddPrimeCount 7871 ≤ 992 :=
  smallPrimeAdvanceUpper 7807 64 986 6 0x40c14904341030400107040c10004141030400129040c1050444103040010b040c10704bc1030400105040c11d041c1030414100040c111
    smallCountTo7807 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7935 : oddPrimeCount 7935 ≤ 1001 :=
  smallPrimeAdvanceUpper 7871 64 992 9 0x4001030400100040c1000414103041c10d040c10504d41030400107040c100042c10304a4105040c10005641030414100040c1070400103
    smallCountTo7871 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo7999 : oddPrimeCount 7999 ≤ 1006 :=
  smallPrimeAdvanceUpper 7935 64 1001 5 0x400111040c10d04141030400100040c1050524103044c100040c11f0434103041c105040c14f045c1030414107040c13d0400103042c113
    smallCountTo7935 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo8063 : oddPrimeCount 8063 ≤ 1012 :=
  smallPrimeAdvanceUpper 7999 64 1006 6 0x40c13504141030400100040c10504001030434147040c117041c1030474105040c100042c103041410d040c1530400103041c100040c10b
    smallCountTo7999 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo8127 : oddPrimeCount 8127 ≤ 1021 :=
  smallPrimeAdvanceUpper 8063 64 1012 9 0x4141030400107040c10504a4103040013b040c10004001030400105040c1070400103041410b040c100041c1030400117040c1000414103
    smallCountTo8063 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem smallCountTo8191 : oddPrimeCount 8191 ≤ 1027 :=
  smallPrimeAdvanceUpper 8127 64 1021 6 0x42c12f040c105053c103041c111040c1000474103047c105040c12904001030414100040c100042c1030434100040c1070414103044c100
    smallCountTo8127 (by decide +kernel)

theorem base_8191 : oddPrimeCount 8191 ≤ 1027 := smallCountTo8191

end A085265.DyadicPrimeCount

/- Uniform prime-count bands for the positive-square and squarefree sieve.
The first five bands use 35 small exact counts. The other eight use one
dyadic prime-count estimate and the previous band's density. -/

namespace A085267.SameJ

open Finset A085265.DyadicPrimeCount

private theorem count_mono {u v : ℕ} (h : u ≤ v) : oddPrimeCount u ≤ oddPrimeCount v := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans_le
    (Nat.succ_le_succ h)), hprime⟩

private theorem from_seed {J lo x cnt num den : ℕ} (hj : lo ≤ J) (hx : 2*J+1 ≤ x)
    (hcount : oddPrimeCount x ≤ cnt) (hgrid : cnt*den ≤ num*lo) (hd : 0 < den) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ ((num:ℚ)/den)*(J:ℚ) := by
  have h := (Nat.mul_le_mul_right den ((count_mono hx).trans hcount)).trans
    (hgrid.trans (Nat.mul_le_mul_left num hj))
  rw [div_mul_eq_mul_div, le_div_iff₀ (show (0:ℚ)<den by exact_mod_cast hd)]
  exact_mod_cast h

private theorem odd_half (J : ℕ) :
    oddPrimeCount (J+1) ≤ oddPrimeCount (2*(J/2)+1) := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hr,h2,hpr⟩ := Finset.mem_filter.mp hp
  have hle := Finset.mem_range.mp hr
  obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h2,hpr⟩

private theorem dyadic_step (J e : ℕ) (he : 0 < e) (hp : 2^e ≤ J+2) :
    oddPrimeCount (2*J+1) ≤ oddPrimeCount (2*(J/2)+1) + (2*J+1)/e := by
  have est := A085265.DyadicPrimeCount.interval (J+1) (2*J+1) e (by omega) (by omega) he hp
  exact est.trans (Nat.add_le_add_right (odd_half J) _)

private theorem band_2048 (J : ℕ) (hlo : 2048 ≤ J) (hhi : J ≤ 4095) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (73/250:ℚ)*(J:ℚ) := by
  by_cases he_2203 : J ≤ 2203
  · exact from_seed (lo:=2048) (x:=4407) (cnt:=598) (num:=73) (den:=250) (by omega) (by omega) base_4407 (by decide) (by decide)
  by_cases he_2395 : J ≤ 2395
  · exact from_seed (lo:=2204) (x:=4791) (cnt:=643) (num:=73) (den:=250) (by omega) (by omega) base_4791 (by decide) (by decide)
  by_cases he_2639 : J ≤ 2639
  · exact from_seed (lo:=2396) (x:=5279) (cnt:=699) (num:=73) (den:=250) (by omega) (by omega) base_5279 (by decide) (by decide)
  by_cases he_2932 : J ≤ 2932
  · exact from_seed (lo:=2640) (x:=5865) (cnt:=770) (num:=73) (den:=250) (by omega) (by omega) base_5865 (by decide) (by decide)
  by_cases he_3328 : J ≤ 3328
  · exact from_seed (lo:=2933) (x:=6657) (cnt:=856) (num:=73) (den:=250) (by omega) (by omega) base_6657 (by decide) (by decide)
  by_cases he_3839 : J ≤ 3839
  · exact from_seed (lo:=3329) (x:=7679) (cnt:=972) (num:=73) (den:=250) (by omega) (by omega) base_7679 (by decide) (by decide)
  exact from_seed (lo:=3840) (x:=8191) (cnt:=1027) (num:=73) (den:=250) (by omega) (by omega) base_8191 (by decide) (by decide)

private theorem band_4096 (J : ℕ) (hlo : 4096 ≤ J) (hhi : J ≤ 8191) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (3127/10000:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 12 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/12 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := band_2048 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/12 : ℕ) : ℚ)*12 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 12
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (4096 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

private theorem band_8192 (J : ℕ) (hlo : 8192 ≤ J) (hhi : J ≤ 16383) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (3103/10000:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 13 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/13 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := band_4096 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/13 : ℕ) : ℚ)*13 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 13
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (8192 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

private theorem band_16384 (J : ℕ) (hlo : 16384 ≤ J) (hhi : J ≤ 32767) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (2981/10000:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 14 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/14 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := band_8192 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/14 : ℕ) : ℚ)*14 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 14
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (16384 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

private theorem band_32768 (J : ℕ) (hlo : 32768 ≤ J) (hhi : J ≤ 65535) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (353/1250:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 15 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/15 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := band_16384 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/15 : ℕ) : ℚ)*15 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 15
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (32768 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

private theorem band_65536 (J : ℕ) (hlo : 65536 ≤ J) (hhi : J ≤ 131071) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (2663/10000:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 16 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/16 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := band_32768 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/16 : ℕ) : ℚ)*16 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 16
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (65536 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

private theorem band_131072 (J : ℕ) (hlo : 131072 ≤ J) (hhi : J ≤ 262143) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (627/2500:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 17 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/17 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := band_65536 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/17 : ℕ) : ℚ)*17 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 17
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (131072 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

private theorem band_262144 (J : ℕ) (hlo : 262144 ≤ J) (hhi : J ≤ 524287) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (1183/5000:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 18 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/18 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := band_131072 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/18 : ℕ) : ℚ)*18 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 18
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (262144 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

private theorem band_524288 (J : ℕ) (hlo : 524288 ≤ J) (hhi : J ≤ 1000000) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (559/2500:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 19 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/19 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := band_262144 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/19 : ℕ) : ℚ)*19 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 19
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (524288 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

end A085267.SameJ

/-! Same-parameter prime-square costs in the intermediate A085265 and A085267 sieve. -/

namespace A085265.SameJ

open Finset

def oddPrimes (x : ℕ) : Finset ℕ := (range (x+1)).filter (fun p => 2 < p ∧ p.Prime)
def active (J : ℕ) : Finset ℕ := (oddPrimes (2*J+1)).filter (fun p => p^2 ≤ 2*J)
def recip (A : Finset ℕ) : ℚ := ∑ p ∈ A, 1/(p:ℚ)^2

private lemma recip_mono {A B : Finset ℕ} (h : A ⊆ B) : recip A ≤ recip B :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

theorem mask_active {J : ℕ} {A : Finset ℕ} (hJ : 300 ≤ J)
    (hA : A ⊆ {3,5,7,11,13,17}) : A ⊆ active J := by
  intro p hp
  have tab : ∀ q ∈ ({3,5,7,11,13,17} : Finset ℕ), 2 < q ∧ q.Prime ∧ q ≤ 17 := by decide
  obtain ⟨h2,hprime,hle⟩ := tab p (hA hp)
  have sq := Nat.pow_le_pow_left hle 2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), h2, hprime⟩, by omega⟩

theorem cost {J : ℕ} {S A : Finset ℕ} {α R : ℚ} (haS : A ⊆ S)
    (ha : A ⊆ active J) (hc : ((oddPrimes (2*J+1)).card : ℚ) ≤ α*(J:ℚ))
    (hr : recip (active J) ≤ R) :
    ((∑ p ∈ oddPrimes (2*J+1) \ S, (2*J/(p^2)+1) : ℕ) : ℚ) ≤
      (J:ℚ)*(α+2*(R-recip A))-(A.card:ℚ) := by
  let P := oddPrimes (2*J+1)
  let E := P \ S
  let B := E.filter (fun p => p^2 ≤ 2*J)
  have out {p : ℕ} (hp : p ∈ E) : p ∉ A :=
    fun h => (mem_sdiff.mp hp).2 (haS h)
  have disj : Disjoint E A := disjoint_left.mpr fun _ hp => out hp
  have bdisj : Disjoint B A := disjoint_left.mpr fun _ hp => out (mem_filter.mp hp).1
  have esub : E ∪ A ⊆ P := union_subset sdiff_subset (fun _ h => (mem_filter.mp (ha h)).1)
  have bsub : B ∪ A ⊆ active J := by
    apply union_subset _ ha
    intro p hp
    obtain ⟨he, hs⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp he).1, hs⟩
  have rsum : recip B + recip A ≤ R := by
    calc
      _ = recip (B ∪ A) := (sum_union bdisj).symm
      _ ≤ _ := (recip_mono bsub).trans hr
  have csum : (E.card:ℚ) + (A.card:ℚ) ≤ α*(J:ℚ) := by
    have cn : E.card + A.card ≤ P.card := by
      rw [← card_union_of_disjoint disj]
      exact card_le_card esub
    exact (show (E.card:ℚ) + (A.card:ℚ) ≤ (P.card:ℚ) by exact_mod_cast cn).trans hc
  have remove : (∑ p ∈ B, 2*J/(p^2)) = ∑ p ∈ E, 2*J/(p^2) := by
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    exact Nat.div_eq_of_lt (lt_of_not_ge (fun hs => hn (mem_filter.mpr ⟨hp,hs⟩)))
  have hf : ((∑ p ∈ E, 2*J/(p^2) : ℕ) : ℚ) ≤ 2*(J:ℚ)*(R-recip A) := by
    rw [← remove, Nat.cast_sum]
    calc
      _ ≤ ∑ p ∈ B, 2*(J:ℚ)*(1/(p:ℚ)^2) := by
        apply sum_le_sum
        intro p hp
        have hp0 : 0 < p := by
          have hodd := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2.1
          omega
        rw [mul_one_div]
        apply (le_div_iff₀ (show 0 < (p:ℚ)^2 by positivity)).mpr
        exact_mod_cast Nat.div_mul_le_self (2*J) (p^2)
      _ = 2*(J:ℚ)*recip B := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [rsum]) (by positivity)
  change ((∑ p ∈ E, (2*J/(p^2)+1) : ℕ) : ℚ) ≤ _
  have card_weight : (∑ _p ∈ E, (1 : ℕ)) = E.card := by simp
  rw [sum_add_distrib, card_weight, Nat.cast_add]
  calc
    _ ≤ 2*(J:ℚ)*(R-recip A) + (α*(J:ℚ)-(A.card:ℚ)) :=
      add_le_add hf (le_sub_iff_add_le.mpr csum)
    _ = _ := by ring

private theorem active_recip_of_hi {J H T : ℕ} (hJ : J ≤ H) (hT : 2*H < (T+1)^2) :
    recip (active J) ≤ recip (oddPrimes T) := by
  apply recip_mono
  intro p hp
  obtain ⟨hmem,hs⟩ := mem_filter.mp hp
  have hle : p ≤ T := by
    by_contra! hh
    have bound := Nat.pow_le_pow_left (show T+1 ≤ p by omega) 2
    omega
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hmem).2⟩

theorem active_recip_2047 {J : ℕ} (h : J ≤ 2047) : recip (active J) ≤ 199283/1000000 :=
  (active_recip_of_hi (T := 63) h (by decide)).trans (by decide +kernel)

theorem active_recip_4095 {J : ℕ} (h : J ≤ 4095) : recip (active J) ≤ 200323/1000000 :=
  (active_recip_of_hi (T := 90) h (by decide)).trans (by decide +kernel)

private theorem odd_reciprocal_step {p T : ℕ} (hT : 1 ≤ T) (hTp : T < p) :
    1/(p : ℚ)^2 + 1/(2*((p : ℚ)+1)) ≤ 1/(2*(T : ℚ)) := by
  have hpos : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hle : (T : ℚ)+1 ≤ p := by exact_mod_cast (show T+1 ≤ p by omega)
  have hm : 0 < (p : ℚ)-1 := by linarith
  have hp : 0 < (p : ℚ)+1 := by positivity
  have htel : 1/(2*((p : ℚ)-1)) - 1/(2*((p : ℚ)+1)) =
      1/(((p : ℚ)-1)*((p : ℚ)+1)) := by
    field_simp [hm.ne', hp.ne'] <;> ring
  have hrec : 1/(p : ℚ)^2 ≤ 1/(((p : ℚ)-1)*((p : ℚ)+1)) :=
    one_div_le_one_div_of_le (mul_pos hm hp) (by nlinarith)
  have hstart : 1/(2*((p : ℚ)-1)) ≤ 1/(2*(T : ℚ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

private theorem odd_reciprocal_tail_aux (count : ℕ) (P : Finset ℕ)
    (hcard : P.card = count) (T : ℕ) (hT : 1 ≤ T)
    (hP : ∀ p ∈ P, 2 < p ∧ p.Prime) (hcut : ∀ p ∈ P, T < p) :
    (∑ p ∈ P, 1/(p : ℚ)^2) ≤ 1/(2*(T : ℚ)) := by
  induction count generalizing P T with
  | zero =>
    have he := Finset.card_eq_zero.mp hcard
    subst P
    simp only [Finset.sum_empty]
    positivity
  | succ count ih =>
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    let p := P.min' hne
    have hp : p ∈ P := P.min'_mem hne
    have hcard' : (P.erase p).card = count := by
      rw [Finset.card_erase_of_mem hp, hcard] <;> omega
    have hsub {q : ℕ} (hq : q ∈ P.erase p) : q ∈ P := (Finset.mem_erase.mp hq).2
    have hnext (q : ℕ) (hq : q ∈ P.erase p) : p+1 < q := by
      have hdiff := (Finset.mem_erase.mp hq).1
      have hmin : p ≤ q := P.min'_le q (hsub hq)
      obtain ⟨hp2,hpp⟩ := hP p hp
      obtain ⟨hq2,hqp⟩ := hP q (hsub hq)
      obtain ⟨i,hi⟩ := hpp.odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩ := hqp.odd_of_ne_two (by omega)
      omega
    have htail := ih (P.erase p) hcard' (p+1) (by omega)
      (fun q hq => hP q (hsub hq)) hnext
    rw [← Finset.add_sum_erase P (fun q => 1/(q : ℚ)^2) hp]
    calc
      _ ≤ 1/(p : ℚ)^2 + 1/(2*(((p+1 : ℕ) : ℚ))) := add_le_add le_rfl htail
      _ ≤ _ := by simpa only [Nat.cast_add, Nat.cast_one] using
        odd_reciprocal_step hT (hcut p hp)

/-- A finite subset of the odd primes past `T` has reciprocal-square sum at
most `1/(2T)`, by telescoping along successive odd integers. -/
theorem oddPrimeReciprocalTail {P : Finset ℕ} {T : ℕ} (hT : 1 ≤ T)
    (hP : ∀ p ∈ P, 2 < p ∧ p.Prime) (hcut : ∀ p ∈ P, T < p) :
    (∑ p ∈ P, 1/(p : ℚ)^2) ≤ 1/(2*(T : ℚ)) :=
  odd_reciprocal_tail_aux P.card P rfl T hT hP hcut

theorem active_recip_global (J : ℕ) : recip (active J) ≤ 41/200 := by
  let Q := active J
  let low := Q.filter (fun p => p ≤ 128)
  let high := Q.filter (fun p => ¬p ≤ 128)
  have prop (p : ℕ) (hp : p ∈ Q) : 2 < p ∧ p.Prime :=
    (mem_filter.mp (mem_filter.mp hp).1).2
  have sub : low ⊆ oddPrimes 128 := by
    intro p hp
    obtain ⟨hq,hle⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), prop p hq⟩
  have tail : recip high ≤ 1/(2*(128:ℚ)) :=
    oddPrimeReciprocalTail (by decide) (fun p hp => prop p (mem_filter.mp hp).1)
      (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2)
  have partition : recip low + recip high = recip Q :=
    sum_filter_add_sum_filter_not Q (fun p => p ≤ 128) (fun p => 1/(p:ℚ)^2)
  have finite : recip (oddPrimes 128) + 1/(2*(128:ℚ)) ≤ 41/200 := by decide +kernel
  exact partition ▸ (add_le_add (recip_mono sub) tail).trans finite

end A085265.SameJ

namespace A085267.SameJ

end A085267.SameJ

/- Fixed-J strict profile inequalities for the 13 bands. Each certificate checks
the first admissible J in its band and the nonnegative slope for all larger J. -/

namespace A085267.SameJ

open scoped BigOperators

private def profilePrimes : Finset ℕ := {3,5,7,11,13,17}

private def firstProfileJ (lo : ℕ) (A : Finset ℕ) (t : ℕ) : ℕ :=
  max lo (((∏ p ∈ A, p) * 19^t - 1) / 2)

private def profileError (k : ℕ) : ℚ := if k = 0 then 0 else (2:ℚ)^(k-1)

private def profileSlope (α R : ℚ) (A : Finset ℕ) (t : ℕ) : ℚ :=
  (∏ p ∈ A, (1-1/(p:ℚ))) * (18/19:ℚ)^t - (α + 2*(R-A085265.SameJ.recip A))

end A085267.SameJ

open scoped BigOperators

namespace A085267.SameJ.Assembly

private def smallPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17}

private def largeRho (A : Finset ℕ) : ℚ := ∏ p ∈ A, (1-1/(p:ℚ))

private def err (k : ℕ) : ℚ := if k = 0 then 0 else (2:ℚ)^(k-1)

private theorem rho_nonneg' {S : Finset ℕ} (h : ∀ p ∈ S, 2 < p) : 0 ≤ largeRho S := by
  apply Finset.prod_nonneg
  intro p hp
  have h₁ : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by have := h p hp; omega)
  exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℚ) < p)).mpr h₁)

end A085267.SameJ.Assembly

open scoped BigOperators

namespace A085265InclusionExclusion

open A085265Sieve

private theorem error_le_pow (r : ℕ) : initialError r ≤ (2:ℚ)^r := by
  cases r with
  | zero => norm_num [initialError]
  | succ r =>
    simp only [initialError, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, pow_succ]
    have : 0 ≤ (2:ℚ)^r := by positivity
    linarith

private theorem nat_divide_cost (J p : ℕ) (hp : 0<p) :
    ((2*J/(p^2)+1:ℕ):ℚ) ≤ 2*(J:ℚ)*(1/(p:ℚ)^2)+1 := by
  have hmul := Nat.div_mul_le_self (2*J) (p^2)
  have hq : ((2*J/(p^2):ℕ):ℚ)*(p:ℚ)^2 ≤ 2*(J:ℚ) := by exact_mod_cast hmul
  have hd : (0:ℚ)<(p:ℚ)^2 := by positivity
  have := (le_div_iff₀ hd).mpr hq
  push_cast
  simpa only [div_eq_mul_inv,one_mul] using add_le_add this (le_refl (1:ℚ))

/-- Estimate the union of bad prime-square divisors on the retained parity progression. -/
private theorem large_hit_total {n J b T : ℕ} {S : Finset ℕ} (D : PrimeEnumeration S)
    (hT : 1≤T) (hS : ∀ p ∈ S, 2<p ∧ p.Prime)
    (hreg : ∀ p : ℕ, 2<p → p.Prime → (p∈S ↔ p^2 ∣ n)) (hb : b≤2) :
    (∑ p ∈ (largePrimeSet (2*J+1)) \ S, ((hitSet n p D.ps J b).card:ℚ)) ≤
      2*(J:ℚ)*(largeRho S)*(21/100 - if 3∈S then 1/9 else 0)
      + (largePi (2*J+1):ℚ) + 2*(2:ℚ)^S.card*(largePi T:ℚ) + (J:ℚ)/T := by
  classical
  let P := (largePrimeSet (2*J+1)) \ S
  let lo := P.filter (fun p => p≤T)
  let hi := P.filter (fun p => T<p)
  let w (p : ℕ) : ℚ := 1/(p:ℚ)^2
  let K := 2*(J:ℚ)*largeRho S
  let E := (2:ℚ)^S.card
  have rho : 0 ≤ largeRho S := by
    apply Finset.prod_nonneg
    intro p hp
    have hnat : 1 ≤ p := by have := (hS p hp).1; omega
    have hq : (1:ℚ) ≤ p := by exact_mod_cast hnat
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℚ)<p)).mpr hq)
  have kpos : 0 ≤ K := by dsimp [K]; positivity
  have epos : 0 ≤ E := by dsimp [E]; positivity
  have hP {p : ℕ} (hp : p∈P) : 2<p ∧ p.Prime :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have notsq {p : ℕ} (hp : p∈P) : ¬p^2 ∣ n :=
    fun hd => (Finset.mem_sdiff.mp hp).2 ((hreg p (hP hp).1 (hP hp).2).mpr hd)
  have hterm (p : ℕ) (hp : p∈P) :
      ((hitSet n p D.ps J b).card:ℚ) ≤ (K*w p + 1) +
        (if p≤T then 2*E else 0) + (if T<p then 2*(J:ℚ)*w p else 0) := by
    obtain ⟨h2,hpr⟩ := hP hp
    by_cases hsmall : p≤T
    · have hl := hit_card_sifted D.ps J b hpr h2 (notsq hp) D.pair
        (fun q hq => (hS q ((D.mem q).mp hq)).2) (by rwa [D.rho])
        (fun d hd => ⟨prime_divisor_coprime D hS hpr (Finset.mem_sdiff.mp hp).2 hd,
          (prime_divisor_odd D hS hd).mul (hpr.odd_of_ne_two (by omega)).pow⟩)
      rw [D.rho,D.len] at hl
      simp only [hsmall,if_true,not_lt.mpr hsmall,if_false,add_zero,K,w,E]
      simp only [div_eq_mul_inv,one_mul] at hl ⊢
      linarith
    · have hraw : ((hitSet n p D.ps J b).card:ℚ) ≤ ((2*J/(p^2)+1:ℕ):ℚ) := by
        exact_mod_cast hit_card_raw D.ps hpr h2 (notsq hp) hb
      have hl := hraw.trans (nat_divide_cost J p hpr.pos)
      have hk : 0 ≤ K*w p := mul_nonneg kpos (by dsimp [w]; positivity)
      change ((hitSet n p D.ps J b).card:ℚ) ≤ 2*(J:ℚ)*w p+1 at hl
      simp only [hsmall,if_false,lt_of_not_ge hsmall,if_true,add_zero]
      linarith
  have hsumLo : (∑ p ∈ P, if p≤T then 2*E else 0) = (lo.card:ℚ)*(2*E) := by
    rw [← Finset.sum_filter]
    simp [lo, nsmul_eq_mul]
  have hsumHi : (∑ p ∈ P, if T<p then 2*(J:ℚ)*w p else 0)
      = 2*(J:ℚ)* ∑ p ∈ hi, w p := by rw [← Finset.sum_filter,Finset.mul_sum]
  have sumAll : (∑ p ∈ P, ((hitSet n p D.ps J b).card:ℚ)) ≤
      K*(∑ p ∈ P, w p) + (P.card:ℚ) + (lo.card:ℚ)*(2*E) + 2*(J:ℚ)*(∑ p ∈ hi,w p) := by
    have hh := Finset.sum_le_sum hterm
    simpa only [Finset.sum_add_distrib, ←Finset.mul_sum,hsumLo,hsumHi,
      Finset.sum_const, nsmul_eq_mul, mul_one] using hh
  have hcnt : P.card ≤ largePi (2*J+1) := Finset.card_le_card Finset.sdiff_subset
  have hlcnt : lo.card ≤ largePi T := by
    apply Finset.card_le_card
    intro p hm
    obtain ⟨hp,hpt⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hP hp⟩
  have hd : Disjoint P S := Finset.disjoint_left.mpr (fun _ hp hs => (Finset.mem_sdiff.mp hp).2 hs)
  have hw := oddPrimeReciprocalSum (P:=P) (S:=S) (fun _ hp => hP hp) hd
  have ht := oddPrimeReciprocalTail (P:=hi) (T:=T) hT
    (fun _ hp => hP (Finset.mem_filter.mp hp).1) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hq : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have tail : (2*(J:ℚ))*(∑ p ∈ hi,w p) ≤ (J:ℚ)/T := by
    calc
      _ ≤ (2*(J:ℚ))*(1/(2*(T:ℚ))) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by field_simp [ne_of_gt hq] <;> ring
  have main := mul_le_mul_of_nonneg_left hw kpos
  have c1 : (P.card:ℚ) ≤ (largePi (2*J+1):ℚ) := by exact_mod_cast hcnt
  have c2 : (lo.card:ℚ) ≤ (largePi T:ℚ) := by exact_mod_cast hlcnt
  have c3 := mul_le_mul_of_nonneg_right c2 (show 0 ≤ 2*E by positivity)
  change (∑ p ∈ P, ((hitSet n p D.ps J b).card:ℚ)) ≤
    K*(21/100 - if 3∈S then 1/9 else 0) + (largePi (2*J+1):ℚ)
      + 2*E*(largePi T:ℚ) + (J:ℚ)/T
  change K*(∑ p ∈ P,w p) ≤ _ at main
  linarith

end A085265InclusionExclusion

namespace A085265Sieve

private theorem square_product_dvd (n : ℕ) (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ p^2 ∣ n) : (∏ p ∈ S,p)^2 ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    obtain ⟨pp,hd⟩ := h p (by simp)
    have hT : ∀ q ∈ T, q.Prime ∧ q^2 ∣ n := fun q hq => h q (by simp [hq])
    have hc : p.Coprime (∏ q ∈ T,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply pp.coprime_iff_not_dvd.mpr
      exact fun hd => hp (((Nat.prime_dvd_prime_iff_eq pp (hT q hq).1).mp hd).symm ▸ hq)
    rw [Finset.prod_insert hp,mul_pow]
    exact ((hc.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd hd (ih hT)


end A085265Sieve

namespace A085265Sieve

end A085265Sieve

namespace A085265Sieve

private lemma level_budget_large {S : Finset ℕ} (hS : oddFactors S) {J k : ℕ}
    (hj : 1000000 ≤ J) (hkJ : 15*k^2 < J) (hB : (∏ p ∈ S, p) ≤ 2*J+2) (hten : 10 ≤ S.card) :
    16*S.card ≤ J ∧ (k:ℚ) + largeLoss S J (16*S.card) < (J:ℚ)*largeCoefficient S := by
  let r := S.card
  have hr : 10 ≤ r := hten
  have hrpos : 0 < (r:ℚ) := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
  have hcard : S.card = 10+t := ht
  obtain ⟨hprod,hrho⟩ := largeRankBounds t S hcard hS
  rw [← ht] at hprod hrho
  have hbase : 4*(r*8^r) ≤ J := by
    have hb := hprod.trans hB
    nlinarith only [hb]
  have hbaseQ : 4*((r:ℚ)*(8:ℚ)^r) ≤ J := by exact_mod_cast hbase
  have hJr : (1000000:ℚ) ≤ J := by exact_mod_cast hj
  have hJ0 : 0 ≤ (J:ℚ) := by positivity
  have h8 : 4 ≤ (8:ℕ)^r := by
    have hh : (8:ℕ)^1 ≤ 8^r := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  constructor
  · change 16*r ≤ J
    calc
      16*r = 4*(r*4) := by ring
      _ ≤ 4*(r*8^r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left r h8)
      _ ≤ J := hbase
  · have hexp : (2:ℕ)^(3*r) = 8^r := by rw [pow_mul] <;> rfl
    have cut := large_prime_cutoff (2*J+1) (3*r)
    rw [hexp] at cut
    have small := Nat.mul_le_mul_left (3*r) (largePi_le (8^r))
    have cutN : 3*(r*largePi (2*J+1)) ≤ 4*J+2+3*(r*8^r) := by
      nlinarith only [cut,small]
    have cutQ : 3*((r:ℚ)*(largePi (2*J+1):ℚ)) ≤ 4*(J:ℚ)+2+3*((r:ℚ)*(8:ℚ)^r) := by
      exact_mod_cast cutN
    have pbound : (r:ℚ)*(largePi (2*J+1):ℚ) ≤ (8/5:ℚ)*J := by linarith
    have hstep := pow4_big t
    rw [← ht] at hstep
    have hsmall : 1+2*largePi (16*r) ≤ 32*r+3 := by
      have := largePi_le (16*r)
      omega
    have herrN : 100*r*2^r*(1+2*largePi (16*r)) ≤ J := calc
      _ ≤ 100*r*2^r*(32*r+3) := Nat.mul_le_mul_left _ hsmall
      _ = (r*2^r)*(100*(32*r+3)) := by ring
      _ ≤ (r*2^r)*(4*4^r) := Nat.mul_le_mul_left _ hstep
      _ = 4*(r*8^r) := by
        rw [show (8:ℕ)^r = 2^r*4^r by rw [← mul_pow] <;> rfl]
        ring
      _ ≤ J := hbase
    have herr : 100*(r:ℚ)*(2:ℚ)^r*(1+2*(largePi (16*r):ℚ)) ≤ J := by exact_mod_cast herrN
    have main : (87/50:ℚ) ≤ (r:ℚ)*largeCoefficient S := by
      unfold largeCoefficient
      by_cases h3 : 3 ∈ S
      · rw [if_pos h3]
        nlinarith only [hrho]
      · rw [if_neg h3]
        nlinarith only [hrho]
    have four_le (s : ℕ) : 4*s ≤ 8^s := by
      induction s with
      | zero => decide
      | succ s ih =>
        rw [pow_succ]
        have : 0 < (8:ℕ)^s := by positivity
        omega
    have marginN : 400*r*k < 27*J := by
      by_cases h : r ≤ k
      · have hmul := Nat.mul_le_mul_right k h
        nlinarith only [hmul, hkJ, Nat.zero_le (k*k)]
      · have hkr : k ≤ r := by omega
        have hmul := Nat.mul_le_mul_left r hkr
        have hp := Nat.mul_le_mul_left r (four_le r)
        nlinarith only [hmul, hp, hbase, show 0 < r by omega,
          show 0 < r*r by positivity]
    have margin : 400*(r:ℚ)*(k:ℚ) < 27*J := by exact_mod_cast marginN
    apply lt_of_not_ge
    intro hcontra
    apply not_lt_of_ge (mul_le_mul_of_nonneg_left hcontra hrpos.le)
    change (r:ℚ)*((k:ℚ)+( (largePi (2*J+1):ℚ)+(2:ℚ)^r*(1+2*(largePi (16*r):ℚ))+
        (J:ℚ)/((16*r:ℕ):ℚ))) < (r:ℚ)*((J:ℚ)*largeCoefficient S)
    have htail : (r:ℚ)*((J:ℚ)/((16*r:ℕ):ℚ)) = (J:ℚ)/16 := by
      push_cast
      field_simp [hrpos.ne'] <;> ring
    have hm := mul_le_mul_of_nonneg_right main hJ0
    nlinarith only [htail, hJr, pbound, herr, hm, margin]

end A085265Sieve

namespace A085265InclusionExclusion

open A085265Sieve

/-- A retained index either gives a squarefree remainder or belongs to a
prime-square hit. The union bound therefore controls the lost cardinality. -/
theorem candidate_card_le_good_add_hits {n J b : ℕ} {S : Finset ℕ} (D : PrimeEnumeration S)
    (hreg : ∀ p : ℕ, 2<p → p.Prime → (p∈S ↔ p^2∣n))
    (hb : b=1 ∨ b=2) (hfit : ∀ x<J, (2*x+b)^2<n)
    (hupper : (n-1).sqrt ≤ 2*J+1) (hpar : ∀ x<J, ¬4∣n-(2*x+b)^2) :
    (candidateSet D.ps J b).card ≤
      ((Finset.range J).filter (fun x => Squarefree (n-(2*x+b)^2))).card +
      ∑ p ∈ (largePrimeSet (2*J+1)) \ S, (hitSet n p D.ps J b).card := by
  classical
  let good := (Finset.range J).filter (fun x => Squarefree (n-(2*x+b)^2))
  let P := (largePrimeSet (2*J+1)) \ S
  have sub : candidateSet D.ps J b ⊆ good ∪ P.biUnion (fun p => hitSet n p D.ps J b) := by
    intro x hx
    obtain ⟨hr,hc⟩ := Finset.mem_filter.mp hx
    have hlt := Finset.mem_range.mp hr
    have hsq := hfit x hlt
    by_cases hbad : Squarefree (n-(2*x+b)^2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hbad⟩)
    apply Finset.mem_union_right
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push_neg at hbad
    obtain ⟨p,hp,hpd⟩ := hbad
    have hd : p^2 ∣ n-(2*x+b)^2 := by simpa only [pow_two] using hpd
    have h2 : 2<p := by
      have := hp.two_le
      by_contra! hh
      have he : p=2 := by omega
      exact hpar x hlt (by simpa [he] using hpd)
    have hnmem : p∉S := by
      intro hpS
      have hpn := (hreg p h2 hp).mp hpS
      have hdiff := Nat.dvd_sub hpn hd
      have hback : n-(n-(2*x+b)^2)=(2*x+b)^2 := by omega
      rw [hback] at hdiff
      have hpk : p ∣ 2*x+b := by
        have hh : p ∣ (2*x+b)*(2*x+b) :=
          (Nat.dvd_mul_right p p).trans (by simpa only [pow_two] using hdiff)
        exact (hp.dvd_mul.mp hh).elim id id
      have hbprod : p ∣ D.ps.prod := by rw [D.product]; exact Finset.dvd_prod_of_mem id hpS
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hbprod hpk hc
    have ple := Nat.le_of_dvd (show 0<n-(2*x+b)^2 by omega) hd
    have hroot : p ≤ (n-1).sqrt := Nat.le_sqrt'.mpr (by
      have hk : 0<2*x+b := by rcases hb with rfl | rfl <;> omega
      have := pow_pos hk 2
      omega)
    have hpmem : p∈largePrimeSet (2*J+1) := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),h2,hp⟩
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hpmem,hnmem⟩,
      Finset.mem_filter.mpr ⟨hx,Nat.modEq_of_dvd' hsq.le hd⟩⟩
  calc
    _ ≤ (good ∪ P.biUnion (fun p => hitSet n p D.ps J b)).card := Finset.card_le_card sub
    _ ≤ good.card + (P.biUnion (fun p => hitSet n p D.ps J b)).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _


end A085265InclusionExclusion

namespace A085265Sieve
lemma level_budget_small_100 {S : Finset ℕ} (hS : oddFactors S) {J : ℕ}
    (hJ : 1000000 ≤ J) (hB : (∏ p ∈ S, p) ≤ 2*J+2) (hnine : S.card ≤ 9) :
    (100:ℚ) + largeLoss S J 128 < (J:ℚ)*largeCoefficient S := by
  obtain ⟨h6,h7,h9⟩ := smallRankCosts hS hnine
  obtain ⟨p7,p9⟩ := smallRankProduct hS hnine
  have hJ0 : 0 ≤ (J:ℚ) := by positivity
  have hJQ : (1000000:ℚ) ≤ J := by exact_mod_cast hJ
  have cut : 4*(largePi (2*J+1):ℚ) ≤ 4*22000+(J:ℚ)+1 := by
    exact_mod_cast primeCost16 J
  unfold largeLoss
  rw [show largePi 128=30 by decide +kernel]
  by_cases hsmall : S.card ≤ 6
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (h6 hsmall) hJ0)
    have powN : (2:ℕ)^S.card ≤ (2:ℕ)^6 := Nat.pow_le_pow_right (by decide) hsmall
    have powQ : (2:ℚ)^S.card ≤ 64 := by exact_mod_cast powN
    linarith
  · by_cases hseven : S.card = 7
    · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (h7 hseven) hJ0)
      have bp := (p7 hseven).trans hB
      have hJ7 : (2400000:ℚ) ≤ J := by exact_mod_cast (show 2400000 ≤ J by omega)
      rw [hseven]
      linarith
    · have he : 8 ≤ S.card := by omega
      apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (h9 he) hJ0)
      have bp := (p9 he).trans hB
      have hJ8 : (55000000:ℚ) ≤ J := by exact_mod_cast (show 55000000 ≤ J by omega)
      have cut18 : 18*(largePi (2*J+1):ℚ) ≤ 4*(J:ℚ)+4+18*262145 := by
        exact_mod_cast primeCost18 J
      have powN : (2:ℕ)^S.card ≤ (2:ℕ)^9 := Nat.pow_le_pow_right (by decide) hnine
      have powQ : (2:ℚ)^S.card ≤ 512 := by exact_mod_cast powN
      linarith

theorem large_sieve_budget_100 {S : Finset ℕ} {J : ℕ} (hJ : 1000000 ≤ J)
    (hS : ∀ p ∈ S, 2 < p ∧ p.Prime) (hB : (∏ p ∈ S, p) ≤ 2*J+2) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ J ∧
      (100:ℚ) + ((largePi (2*J+1):ℚ) + (2:ℚ)^S.card*(1+2*(largePi T:ℚ))+(J:ℚ)/T) <
      (J:ℚ)*(largeRho S*(29/50 + if 3 ∈ S then 2/9 else 0)) := by
  by_cases h : S.card ≤ 9
  · exact ⟨128,by decide,by omega,level_budget_small_100 hS hJ hB h⟩
  · have hh := level_budget_large (k := 100) hS hJ (by omega) hB (by omega)
    exact ⟨16*S.card,by omega,hh.1,hh.2⟩

end A085265Sieve

namespace A085265InclusionExclusion
open A085265Sieve
theorem level_count_100 {n J b g : ℕ} {S : Finset ℕ} (D : PrimeEnumeration S)
    (hJ : 1000000 ≤ J)
    (hb : b=1 ∨ b=2) (hS : ∀ p ∈ S, 2<p ∧ p.Prime)
    (hreg : ∀ p : ℕ, 2<p → p.Prime → (p∈S ↔ p^2∣n))
    (hB : (∏ p ∈ S,p) ≤ 2*J+2)
    (hcover : (candidateSet D.ps J b).card ≤ g +
      ∑ p ∈ (largePrimeSet (2*J+1)) \ S, (hitSet n p D.ps J b).card) : 100 < g := by
  classical
  obtain ⟨T,hT,_,budget⟩ := large_sieve_budget_100 hJ hS hB
  have hb2 : b ≤ 2 := by rcases hb with rfl | rfl <;> omega
  have loss := large_hit_total (J:=J) D hT hS hreg hb2
  have initial := initial_candidates D b J hS hb
  have error := error_le_pow S.card
  have hc : ((candidateSet D.ps J b).card:ℚ) ≤ (g:ℚ) +
      ∑ p ∈ (largePrimeSet (2*J+1)) \ S, ((hitSet n p D.ps J b).card:ℚ) := by
    exact_mod_cast hcover
  have combined := hc.trans (add_le_add (le_refl (g : ℚ)) loss)
  have strict : (100:ℚ) < g := by
    by_cases h3 : 3∈S <;> simp only [h3,if_true,if_false] at combined budget <;> nlinarith
  exact_mod_cast strict


end A085265InclusionExclusion

namespace A085265Sieve
open OMA.S_oeis_a085264_c2
theorem input_gt100_of_medium
    (hmedium : ∀ {n J b g : ℕ} {S : Finset ℕ}
      (D : A085265InclusionExclusion.PrimeEnumeration S),
      1601 ≤ J → J ≤ 1000000 → (b=1 ∨ b=2) →
      (∀ p ∈ S, 2<p ∧ p.Prime) →
      (∀ p : ℕ, 2<p → p.Prime → (p∈S ↔ p^2∣n)) →
      (∏ p ∈ S,p) ≤ 2*J+2 →
      (A085265InclusionExclusion.candidateSet D.ps J b).card ≤ g +
        ∑ p ∈ (largePrimeSet (2*J+1)) \ S,
          (A085265InclusionExclusion.hitSet n p D.ps J b).card → 100 < g)
    {n : ℕ} (hn : 0<n) (hbig : 10252804 < n) :
    100 < representations n := by
  classical
  let u := (n-1).sqrt
  let e : ℕ := if 4 ∣ n then 1 else 0
  let b : ℕ := if 4 ∣ n then 1 else 2
  let J := (u+e)/2
  let S := (Finset.range (n+1)).filter (fun p => 2<p ∧ p.Prime ∧ p^2∣n)
  have hupper : (n-1).sqrt ≤ 2*J+1 := by change u ≤ 2*((u+e)/2)+1; omega
  have hb : b=1 ∨ b=2 := by unfold b; split <;> simp
  have hfit (x : ℕ) (hx : x<J) : (2*x+b)^2 < n := by
    have hku : 2*x+b ≤ u := by
      by_cases hc : 4∣n <;> simp only [J,b,e,hc,if_true,if_false] at hx ⊢ <;> omega
    have hs := Nat.le_sqrt'.mp hku
    omega
  have hS : ∀ p ∈ S, 2<p ∧ p.Prime := by
    intro p hp
    obtain ⟨_,hl,pp,_⟩ := Finset.mem_filter.mp hp
    exact ⟨hl,pp⟩
  have hreg (p : ℕ) (hl : 2<p) (pp : p.Prime) : p∈S ↔ p^2∣n := by
    constructor
    · exact fun hp => (Finset.mem_filter.mp hp).2.2.2
    · intro hp
      have hpn : p ∣ n := (show p ∣ p^2 by simp [pow_two]).trans hp
      have := Nat.le_of_dvd hn hpn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hl,pp,hp⟩
  have hd := square_product_dvd n S (fun p hp => ⟨(hS p hp).2,(Finset.mem_filter.mp hp).2.2.2⟩)
  have hB : (∏ p ∈ S,p) ≤ 2*J+2 := by
    have hsq := Nat.le_of_dvd hn hd
    have hn' : n ≤ (u+1)^2 := by
      have := Nat.lt_succ_sqrt' (n-1)
      change n-1 < (u+1)^2 at this
      omega
    have hbu : (∏ p ∈ S,p) ≤ u+1 := by
      by_contra! hh
      have hbig := Nat.pow_le_pow_left (show u+2 ≤ ∏ p ∈ S,p by omega) 2
      nlinarith
    change u ≤ 2*J+1 at hupper
    omega
  have hpar (x : ℕ) (hx : x<J) : ¬4∣n-(2*x+b)^2 := by
    intro hbad
    have hlt := hfit x hx
    by_cases hc : 4∣n
    · have hs := Nat.dvd_sub hc hbad
      rw [show n-(n-(2*x+b)^2)=(2*x+b)^2 by omega] at hs
      have hb' : b=1 := by simp [b,hc]
      rw [hb',show (2*x+1)^2=4*(x*(x+1))+1 by ring] at hs
      omega
    · have hb' : b=2 := by simp [b,hc]
      have hs : 4 ∣ (2*x+b)^2 := ⟨(x+1)^2,by rw [hb']; ring⟩
      exact hc (by simpa only [Nat.sub_add_cancel hlt.le] using dvd_add hbad hs)
  have hN : n ≤ (u+1)^2 := by
    have h := Nat.lt_succ_sqrt' (n-1)
    change n-1 < (u+1)^2 at h
    omega
  have hJ : 1601 ≤ J := by
    by_contra! hs
    have hlen : u+1 ≤ 3202 := by
      change u ≤ 2*J+1 at hupper
      omega
    have hbound := hN.trans (Nat.pow_le_pow_left hlen 2)
    omega
  obtain ⟨D⟩ := A085265InclusionExclusion.prime_enumeration S hS
  have hcover := A085265InclusionExclusion.candidate_card_le_good_add_hits D hreg hb hfit hupper hpar
  have hg : 100 < ((Finset.range J).filter (fun x => Squarefree (n-(2*x+b)^2))).card := by
    by_cases hlarge : 1000000 ≤ J
    · exact A085265InclusionExclusion.level_count_100 D hlarge hb hS hreg hB hcover
    · exact hmedium D hJ (by omega) hb hS hreg hB hcover
  let good := (Finset.range J).filter fun x => Squarefree (n-(2*x+b)^2)
  let roots := (Finset.range (n.sqrt + 1)).filter fun w =>
    0 < w ∧ w^2 < n ∧ Squarefree (n-w^2)
  let emb : ℕ ↪ ℕ := ⟨fun x => 2*x+b, by
    intro x y h
    change 2*x+b = 2*y+b at h
    omega⟩
  have sub : good.map emb ⊆ roots := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hxr,hs⟩ := Finset.mem_filter.mp hx
    have hsq := hfit x (Finset.mem_range.mp hxr)
    have hsqrt : 2*x+b ≤ n.sqrt := Nat.le_sqrt'.mpr hsq.le
    change 2*x+b ∈ (Finset.range (n.sqrt + 1)).filter _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hsq, hs⟩
  have heq : roots.card = representations n := by
    unfold representations
    apply congrArg Finset.card
    ext w
    simp only [roots, Finset.mem_filter]
  have hle : good.card ≤ representations n := by
    simpa only [Finset.card_map, heq] using (Finset.card_le_card sub)
  change 100 < good.card at hg
  omega

end A085265Sieve

namespace A085265.DyadicPrimeCount
set_option maxRecDepth 10000 in
private theorem extraCountTo8255 : oddPrimeCount 8255 ≤ 1034 :=
  smallPrimeAdvanceUpper 8191 64 1027 7 0x40c105041c10304ec10d040c11d040010304ac105040c10004001030414113040c10004001030400107040c10004141030524125040c105
    smallCountTo8191 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8319 : oddPrimeCount 8319 ≤ 1043 :=
  smallPrimeAdvanceUpper 8255 64 1034 9 0x45c103042c100040c10704001030400105040c111041c1030414100040c1000400103040012b040c1130414103041c100040c1050400103
    extraCountTo8255 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8383 : oddPrimeCount 8383 ≤ 1048 :=
  smallPrimeAdvanceUpper 8319 64 1043 5 0x4d4107040c10b04001030434105040c11f044c1030414111040c107040010304f410d040c1000414103040010b040c10504001030444153
    extraCountTo8319 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8447 : oddPrimeCount 8447 ≤ 1056 :=
  smallPrimeAdvanceUpper 8383 64 1048 8 0x40c1000400103041c105040c125047c1030414107040c10d04bc103044c100040c10004141030400100040c105042c103045c100040c100
    extraCountTo8383 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8511 : oddPrimeCount 8511 ≤ 1059 :=
  smallPrimeAdvanceUpper 8447 64 1056 3 0x41c103053c105040c10b04001030414100040c12b0494103041c13d040c11104141030434107040c1050474103040010b040c12f050c103
    extraCountTo8447 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8575 : oddPrimeCount 8575 ≤ 1067 :=
  smallPrimeAdvanceUpper 8511 64 1059 8 0x400105040c10704001030414100040c113041c1030400100040c1000414103054c111040c10504ac103041c100040c10d042c1030400105
    extraCountTo8511 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8639 : oddPrimeCount 8639 ≤ 1074 :=
  smallPrimeAdvanceUpper 8575 64 1067 7 0x40c1170400103041411f040c10b04341030400100040c1070414103040014f040c105041c1030494100040c10004001030564105040c135
    extraCountTo8575 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8703 : oddPrimeCount 8703 ≤ 1083 :=
  smallPrimeAdvanceUpper 8639 64 1074 9 0x4001030414100040c1290444103042c107040c1000414103040010d040c10504001030400113040c10704001030400105040c100041c103
    extraCountTo8639 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8767 : oddPrimeCount 8767 ≤ 1092 :=
  smallPrimeAdvanceUpper 8703 64 1083 9 0x414100040c11f0400103045c100040c10b0414103041c100040c10504001030400107040c10004341030400105040c1130400103041410b
    extraCountTo8703 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8831 : oddPrimeCount 8831 ≤ 1099 :=
  smallPrimeAdvanceUpper 8767 64 1092 7 0x40c107047c103050c100040c1000414103042c13b040c105044c1030434100040c100045c103041c105040c10004001030414107040c100
    extraCountTo8767 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8895 : oddPrimeCount 8895 ≤ 1107 :=
  smallPrimeAdvanceUpper 8831 64 1099 8 0x42c1030400100040c12504141030400135040c10504441030400100040c100041c103044c105040c10d054c1030414100040c1110400103
    extraCountTo8831 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo8959 : oddPrimeCount 8959 ≤ 1112 :=
  smallPrimeAdvanceUpper 8895 64 1107 5 0x41c10b040c11d041410304ec107040c1050494103042c100040c14f04001030400105040c10704001030414117040c100041c1030434111
    extraCountTo8895 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9023 : oddPrimeCount 9023 ≤ 1120 :=
  smallPrimeAdvanceUpper 8959 64 1112 8 0x40c10004141030400100040c10504bc103041c10d040c10b05641030444105040c10004001030414100040c1000400103051c11d040c107
    extraCountTo8959 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9087 : oddPrimeCount 9087 ≤ 1126 :=
  smallPrimeAdvanceUpper 9023 64 1120 6 0x414103040010b040c105041c1030400100040c1530400103042c105040c10004341030414100040c12f04ac1030474107040c11f0414103
    extraCountTo9023 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9151 : oddPrimeCount 9151 ≤ 1133 :=
  smallPrimeAdvanceUpper 9087 64 1126 7 0x4f4100040c105042c103044c100040c10704001030434105040c10b041c1030414100040c1170400103040010d040c1290414103041c100
    extraCountTo9087 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9215 : oddPrimeCount 9215 ≤ 1141 :=
  smallPrimeAdvanceUpper 9151 64 1133 8 0x40c10504001030400107040c15904d41030400105040c14304001030414100040c10704741030444100040c1000414103040013d040c105
    extraCountTo9151 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9279 : oddPrimeCount 9279 ≤ 1147 :=
  smallPrimeAdvanceUpper 9215 64 1141 6 0x4341030400117040c100042c103041c105040c10004001030414107040c10b044c103040012f040c13b04141030434149040c1050400103
    extraCountTo9215 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9343 : oddPrimeCount 9343 ≤ 1156 :=
  smallPrimeAdvanceUpper 9279 64 1147 9 0x400100040c125041c1030400105040c111051c1030414129040c100050c103041c100040c1000414103044c107040c10504001030400100
    extraCountTo9279 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9407 : oddPrimeCount 9407 ≤ 1162 :=
  smallPrimeAdvanceUpper 9343 64 1156 6 0x40c10d040010304bc105040c107042c1030414111040c100041c1030400153040c10b041410304a4100040c1050400103041c100040c117
    extraCountTo9343 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9471 : oddPrimeCount 9471 ≤ 1172 :=
  smallPrimeAdvanceUpper 9407 64 1162 10 0x5841030400105040c1000400103041410b040c10004001030400100040c1070414103042c10d040c105041c1030400100040c1000444103
    extraCountTo9407 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9535 : oddPrimeCount 9535 ≤ 1179 :=
  smallPrimeAdvanceUpper 9471 64 1172 7 0x400105040c100044c1030414135040c100042c1030400107040c10d04141030494100040c105047c1030400159040c10704341030400105
    extraCountTo9471 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9599 : oddPrimeCount 9599 ≤ 1183 :=
  smallPrimeAdvanceUpper 9535 64 1179 4 0x40c100041c1030414100040c10004a4103044c10b040c1490414103041c111040c10504f4103042c107040c10004ac10304d4105040c11d
    extraCountTo9535 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9663 : oddPrimeCount 9663 ≤ 1192 :=
  smallPrimeAdvanceUpper 9599 64 1183 9 0x400103041410d040c107040010304ec100040c10004141030400100040c105045c103047c100040c10b0400103041c105040c10d0400103
    extraCountTo9599 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9727 : oddPrimeCount 9727 ≤ 1198 :=
  smallPrimeAdvanceUpper 9663 64 1192 6 0x414107040c11304441030400100040c1170414103040010b040c1050400103056411f040c111041c103042c105040c10004001030414147
    extraCountTo9663 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9791 : oddPrimeCount 9791 ≤ 1207 :=
  smallPrimeAdvanceUpper 9727 64 1198 9 0x40c1250400103041c100040c10004141030400107040c105042c10304ac10d040c10004001030474105040c10704001030414100040c100
    extraCountTo9727 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9855 : oddPrimeCount 9855 ≤ 1214 :=
  smallPrimeAdvanceUpper 9791 64 1207 7 0x41c1030584129040c10004141030444100040c1050400103041c10b040c11f04001030400105040c1000434103041412b040c10004ec103
    extraCountTo9791 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9919 : oddPrimeCount 9919 ≤ 1221 :=
  smallPrimeAdvanceUpper 9855 64 1214 7 0x400100040c1070414103051c100040c105041c10304a4100040c100042c1030434105040c11304001030414100040c10b045c10304bc107
    extraCountTo9855 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo9983 : oddPrimeCount 9983 ≤ 1228 :=
  smallPrimeAdvanceUpper 9919 64 1221 7 0x40c10004141030400100040c105044c103040013d040c10704001030494105040c117041c1030414100040c10d0400103042c111040c143
    extraCountTo9919 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10047 : oddPrimeCount 10047 ≤ 1232 :=
  smallPrimeAdvanceUpper 9983 64 1228 4 0x414103041c161040c10504341030524107040c10004001030444105040c12b042c1030414125040c107053c1030400100040c10b0414103
    extraCountTo9983 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10111 : oddPrimeCount 10111 ≤ 1241 :=
  smallPrimeAdvanceUpper 10047 64 1232 9 0x434113040c1050564103040011d040c1000400103041c105040c10004441030414107040c1000400103045c100040c1000414103042c100
    extraCountTo10047 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10175 : oddPrimeCount 10175 ≤ 1248 :=
  smallPrimeAdvanceUpper 10111 64 1241 7 0x40c105050c1030474135040c10d041c1030400105040c10004001030414149040c100042c103041c100040c10004141030400107040c105
    extraCountTo10111 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10239 : oddPrimeCount 10239 ≤ 1253 :=
  smallPrimeAdvanceUpper 10175 64 1248 5 0x4001030400111040c13d045c1030400105040c1070594103041413b040c100041c103044410b040c100041410304d410d040c1050474103
    extraCountTo10175 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10303 : oddPrimeCount 10303 ≤ 1263 :=
  smallPrimeAdvanceUpper 10239 64 1253 10 0x41c100040c10004941030400105040c100047c1030414100040c100040010304ac113040c10704141030400129040c105041c1030400100
    extraCountTo10239 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10367 : oddPrimeCount 10367 ≤ 1270 :=
  smallPrimeAdvanceUpper 10303 64 1263 7 0x40c10b04341030400105040c11104001030414117040c10004001030400107040c1000414103053c10b040c1050400103043412b040c107
    extraCountTo10303 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10431 : oddPrimeCount 10431 ≤ 1275 :=
  smallPrimeAdvanceUpper 10367 64 1270 5 0x400103042c105040c161041c103041410d040c100044c1030494100040c1650414103041c11d040c105042c1030444107040c1000400103
    extraCountTo10367 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10495 : oddPrimeCount 10495 ≤ 1282 :=
  smallPrimeAdvanceUpper 10431 64 1275 7 0x400105040c10b04d4103041411f040c10704001030400100040c1000414103044c125040c105040010304bc10b040c1000444103041c105
    extraCountTo10431 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10559 : oddPrimeCount 10559 ≤ 1288 :=
  smallPrimeAdvanceUpper 10495 64 1282 6 0x40c10004001030414107040c11704001030434143040c11104141030400100040c10504a4103054c10d040c135041c10304f4105040c100
    extraCountTo10495 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10623 : oddPrimeCount 10623 ≤ 1294 :=
  smallPrimeAdvanceUpper 10559 64 1288 6 0x4ec1030414100040c10b0584103041c147040c11304141030400107040c10504001030400117040c100059c1030400105040c1070434103
    extraCountTo10559 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10687 : oddPrimeCount 10687 ≤ 1302 :=
  smallPrimeAdvanceUpper 10623 64 1294 8 0x414100040c100041c103042c100040c11d0414103045c100040c1050400103041c100040c10004bc1030434105040c13b042c1030414100
    extraCountTo10623 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10751 : oddPrimeCount 10751 ≤ 1309 :=
  smallPrimeAdvanceUpper 10687 64 1302 7 0x40c1000444103044c10d040c10704141030400100040c105041c103051c100040c11104001030400105040c100045c103041410b040c10d
    extraCountTo10687 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10815 : oddPrimeCount 10815 ≤ 1314 :=
  smallPrimeAdvanceUpper 10751 64 1309 5 0x400103047c107040c12f0414103042c100040c10504341030400129040c107040010304ac105040c100041c1030414165040c113042c103
    extraCountTo10751 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10879 : oddPrimeCount 10879 ≤ 1321 :=
  smallPrimeAdvanceUpper 10815 64 1314 7 0x47411f040c14f0414103041c100040c10504001030494107040c100044c1030400105040c10004001030414100040c107054c103052410b
    extraCountTo10815 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo10943 : oddPrimeCount 10943 ≤ 1328 :=
  smallPrimeAdvanceUpper 10879 64 1321 7 0x40c10004141030400100040c1050444103042c100040c10d0400103041c105040c13d050c1030414107040c11104341030400100040c11f
    extraCountTo10879 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11007 : oddPrimeCount 11007 ≤ 1335 :=
  smallPrimeAdvanceUpper 10943 64 1328 7 0x414103040012f040c10504001030584113040c10b041c1030400105040c100053c1030414100040c11d0400103041c111040c1000414103
    extraCountTo10943 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11071 : oddPrimeCount 11071 ≤ 1341 :=
  smallPrimeAdvanceUpper 11007 64 1335 6 0x594107040c105045c103059c149040c10004a4103042c105040c10704f41030414100040c12b041c1030400100040c10d04141030400100
    extraCountTo11007 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11135 : oddPrimeCount 11135 ≤ 1348 :=
  smallPrimeAdvanceUpper 11071 64 1341 7 0x40c105042c103041c100040c10004341030400105040c10b0444103041411d040c12904001030400100040c1070414103047c100040c105
    extraCountTo11071 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11199 : oddPrimeCount 11199 ≤ 1355 :=
  smallPrimeAdvanceUpper 11135 64 1348 7 0x41c103043410b040c1470400103044c105040c1000400103041410d040c10004001030400107040c1350414103050c113040c1050400103
    extraCountTo11135 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11263 : oddPrimeCount 11263 ≤ 1361 :=
  smallPrimeAdvanceUpper 11199 64 1355 6 0x45c111040c107042c1030400105040c10d041c1030414167040c10b04bc1030444100040c1000414103041c100040c10504001030400107
    extraCountTo11199 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11327 : oddPrimeCount 11327 ≤ 1368 :=
  smallPrimeAdvanceUpper 11263 64 1361 7 0x40c11304ec1030400105040c10004741030414100040c107045c103042c100040c159041410304ac100040c1050400103040010d040c12f
    extraCountTo11263 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11391 : oddPrimeCount 11391 ≤ 1373 :=
  smallPrimeAdvanceUpper 11327 64 1368 5 0x400103041c105040c111042c1030414107040c100040010304a4125040c10b04141030400153040c105047c103044c100040c13b041c103
    extraCountTo11327 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11455 : oddPrimeCount 11455 ≤ 1380 :=
  smallPrimeAdvanceUpper 11391 64 1373 7 0x400105040c1000434103041410b040c1000594103041c113040c1000414103042c107040c10504001030444100040c10005ac1030434105
    extraCountTo11391 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11519 : oddPrimeCount 11519 ≤ 1388 :=
  smallPrimeAdvanceUpper 11455 64 1380 8 0x40c10705241030414100040c100041c103045c10d040c10004141030400100040c1050400103041c100040c12504441030474105040c100
    extraCountTo11455 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11583 : oddPrimeCount 11583 ≤ 1392 :=
  smallPrimeAdvanceUpper 11519 64 1388 4 0x4a41030414100040c10d044c103054c10b040c10704141030400100040c105041c103042c11f040c12b045c103051c105040c1000494103
    extraCountTo11519 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11647 : oddPrimeCount 11647 ≤ 1398 :=
  smallPrimeAdvanceUpper 11583 64 1392 6 0x414100040c14304001030400107040c12904141030434111040c1050400103040013b040c10704741030400105040c167041c1030414113
    extraCountTo11583 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11711 : oddPrimeCount 11711 ≤ 1404 :=
  smallPrimeAdvanceUpper 11647 64 1398 6 0x40c13d04ac1030400159040c16b0414103041c10b040c10504001030400107040c10d0400103042c105040c10004001030414117040c107
    extraCountTo11647 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11775 : oddPrimeCount 11775 ≤ 1408 :=
  smallPrimeAdvanceUpper 11711 64 1404 4 0x4341030400100040c11304141030494100040c105042c10304ec100040c111047c103041c105040c10b044c1030414107040c14f04f4103
    extraCountTo11711 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11839 : oddPrimeCount 11839 ≤ 1420 :=
  smallPrimeAdvanceUpper 11775 64 1408 12 0x400100040c1000414103040010d040c10504bc103040010b040c100041c1030400105040c13504001030414100040c1000400103041c100
    extraCountTo11775 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11903 : oddPrimeCount 11903 ≤ 1425 :=
  smallPrimeAdvanceUpper 11839 64 1420 5 0x40c10d04141030444107040c105051c1030474100040c100042c103047c105040c10705b41030414100040c10b041c1030400149040c100
    extraCountTo11839 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo11967 : oddPrimeCount 11967 ≤ 1433 :=
  smallPrimeAdvanceUpper 11903 64 1425 8 0x414103040012b040c1050444103041c100040c100053c1030400105040c1000400103041410d040c1110400103042c100040c1070414103
    extraCountTo11903 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12031 : oddPrimeCount 12031 ≤ 1439 :=
  smallPrimeAdvanceUpper 11967 64 1433 6 0x400100040c105041c1030400117040c100044c103050c105040c10d042c1030414100040c10004a410304f4107040c10b0414103045c135
    extraCountTo11967 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12095 : oddPrimeCount 12095 ≤ 1445 :=
  smallPrimeAdvanceUpper 12031 64 1439 6 0x40c10504001030400100040c10704001030444105040c11f041c103041410b040c1000400103043412f040c12b0414103041c16b040c105
    extraCountTo12031 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12159 : oddPrimeCount 12159 ≤ 1454 :=
  smallPrimeAdvanceUpper 12095 64 1445 9 0x4001030400107040c10004001030400105040c10004441030414143040c107042c10304d413d040c1000414103040011d040c1050400103
    extraCountTo12095 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12223 : oddPrimeCount 12223 ≤ 1459 :=
  smallPrimeAdvanceUpper 12159 64 1454 5 0x400100040c11704ac103041c105040c11304341030414107040c1490564103040010b040c10004141030474100040c105044c103042c111
    extraCountTo12159 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12287 : oddPrimeCount 12287 ≤ 1468 :=
  smallPrimeAdvanceUpper 12223 64 1459 9 0x40c100041c1030434105040c10004001030414125040c1000400103041c10d040c10004141030400107040c10504001030400147040c10b
    extraCountTo12223 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12351 : oddPrimeCount 12351 ≤ 1474 :=
  smallPrimeAdvanceUpper 12287 64 1468 6 0x400103044c105040c1070400103041411f040c10d041c10305b4161040c1000414103040010b040c1050434103041c100040c10004d4103
    extraCountTo12287 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12415 : oddPrimeCount 12415 ≤ 1481 :=
  smallPrimeAdvanceUpper 12351 64 1474 7 0x42c105040c11104bc1030414153040c15904001030400100040c10704141030434100040c105041c103040014f040c11304001030400105
    extraCountTo12351 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12479 : oddPrimeCount 12479 ≤ 1488 :=
  smallPrimeAdvanceUpper 12415 64 1481 7 0x40c10b04001030414111040c11f04001030400107040c117041410304ec100040c1050400103044410b040c10704941030400105040c100
    extraCountTo12415 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12543 : oddPrimeCount 12543 ≤ 1497 :=
  smallPrimeAdvanceUpper 12479 64 1488 9 0x41c1030414100040c1000434103040011d040c1000414103041c100040c1050400103044c107040c100042c103054c105040c1000400103
    extraCountTo12479 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12607 : oddPrimeCount 12607 ≤ 1504 :=
  smallPrimeAdvanceUpper 12543 64 1497 7 0x414100040c10704001030474113040c1110414103040010d040c1050400103045c100040c1290400103041c105040c12b04001030414107
    extraCountTo12543 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12671 : oddPrimeCount 12671 ≤ 1513 :=
  smallPrimeAdvanceUpper 12607 64 1504 9 0x40c1000400103042c100040c10d04141030524111040c1050400103040012f040c100041c1030400105040c100042c1030414135040c100
    extraCountTo12607 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12735 : oddPrimeCount 12735 ≤ 1518 :=
  smallPrimeAdvanceUpper 12671 64 1513 5 0x44c103041c11f040c10b04141030400107040c10504001030434100040c161051c1030400105040c1070400103041410b040c11d041c103
    extraCountTo12671 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12799 : oddPrimeCount 12799 ≤ 1525 :=
  smallPrimeAdvanceUpper 12735 64 1518 7 0x4bc100040c1000414103042c129040c1050400103041c100040c11105c410304d4105040c10d04001030414113040c100042c103050c100
    extraCountTo12735 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12863 : oddPrimeCount 12863 ≤ 1531 :=
  smallPrimeAdvanceUpper 12799 64 1525 6 0x40c10704141030400117040c105041c1030400100040c165040010304a4105040c1250400103041411d040c14704001030434107040c113
    extraCountTo12799 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12927 : oddPrimeCount 12927 ≤ 1539 :=
  smallPrimeAdvanceUpper 12863 64 1531 8 0x414103044413d040c105053c103042c10d040c10704001030400105040c100041c1030414100040c10004941030400100040c1000414103
    extraCountTo12863 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo12991 : oddPrimeCount 12991 ≤ 1546 :=
  smallPrimeAdvanceUpper 12927 64 1539 7 0x41c143040c10504441030400107040c10b045c1030400105040c10004341030414100040c1070400103044c100040c1000414103047c10b
    extraCountTo12927 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13055 : oddPrimeCount 13055 ≤ 1554 :=
  smallPrimeAdvanceUpper 12991 64 1546 8 0x40c10504a41030400100040c1000400103041c105040c12f04741030414107040c1530400103040010d040c1000414103040011f040c105
    extraCountTo12991 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13119 : oddPrimeCount 13119 ≤ 1559 :=
  smallPrimeAdvanceUpper 13055 64 1554 5 0x42c1030494100040c149041c1030444105040c10b059c1030414117040c10d0400103041c100040c10004141030400107040c1050434103
    extraCountTo13055 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13183 : oddPrimeCount 13183 ≤ 1568 :=
  smallPrimeAdvanceUpper 13119 64 1559 9 0x40010b040c100044c103045c105040c10704441030414100040c100041c10304ec100040c10004141030434100040c1050400103041c100
    extraCountTo13119 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13247 : oddPrimeCount 13247 ≤ 1573 :=
  smallPrimeAdvanceUpper 13183 64 1568 5 0x40c100042c103053c105040c14304ac103041412f040c10b05241030400100040c10704141030400165040c105041c1030400111040c10d
    extraCountTo13183 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13311 : oddPrimeCount 13311 ≤ 1579 :=
  smallPrimeAdvanceUpper 13247 64 1573 6 0x4001030474105040c10005641030414100040c1170434103042c107040c12504141030584100040c105040010304bc135040c1070400103
    extraCountTo13247 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13375 : oddPrimeCount 13375 ≤ 1585 :=
  smallPrimeAdvanceUpper 13311 64 1579 6 0x400105040c113041c1030414100040c100050c1030400100040c10b0414103041c10d040c105044c103047c107040c100047410304ac105
    extraCountTo13311 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13439 : oddPrimeCount 13439 ≤ 1591 :=
  smallPrimeAdvanceUpper 13375 64 1585 6 0x40c1110400103041410b040c10704ec1030400100040c10d0414103042c100040c1050400103040011f040c11d0434103041c105040c159
    extraCountTo13375 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13503 : oddPrimeCount 13503 ≤ 1599 :=
  smallPrimeAdvanceUpper 13439 64 1591 8 0x4001030414107040c100042c103040012b040c10004141030400113040c10504001030434161040c100041c103059c105040c100045c103
    extraCountTo13439 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13567 : oddPrimeCount 13567 ≤ 1604 :=
  smallPrimeAdvanceUpper 13503 64 1599 5 0x41410d040c13b0400103041c10b040c1000414103054c107040c1050400103042c11d040c11304441030400105040c107051c1030414100
    extraCountTo13503 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13631 : oddPrimeCount 13631 ≤ 1610 :=
  smallPrimeAdvanceUpper 13567 64 1604 6 0x40c129041c1030400125040c111041410305ac100040c1050400103041c13d040c10b047c1030400105040c10004d41030414100040c12b
    extraCountTo13567 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13695 : oddPrimeCount 13695 ≤ 1618 :=
  smallPrimeAdvanceUpper 13631 64 1610 8 0x4001030434117040c1070414103040010b040c105041c103044c10d040c14f0400103042c105040c10004001030414100040c1000400103
    extraCountTo13631 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13759 : oddPrimeCount 13759 ≤ 1627 :=
  smallPrimeAdvanceUpper 13695 64 1618 9 0x400107040c14704141030400100040c105042c1030400100040c1070400103047c105040c10b041c103041413b040c10004441030400100
    extraCountTo13695 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13823 : oddPrimeCount 13823 ≤ 1632 :=
  smallPrimeAdvanceUpper 13759 64 1627 5 0x40c1000414103041c12f040c105045c1030400107040c11104001030434105040c10004941030414100040c107044c10304a410d040c117
    extraCountTo13759 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13887 : oddPrimeCount 13887 ≤ 1640 :=
  smallPrimeAdvanceUpper 13823 64 1632 8 0x4141030400100040c1050594103040016d040c13d042c103041c105040c100054c1030414107040c10b04001030400100040c1000414103
    extraCountTo13823 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo13951 : oddPrimeCount 13951 ≤ 1647 :=
  smallPrimeAdvanceUpper 13887 64 1640 7 0x44411d040c10504341030400100040c100041c1030400105040c11f04001030414113040c1000400103041c135040c14904141030434107
    extraCountTo13887 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14015 : oddPrimeCount 14015 ≤ 1653 :=
  smallPrimeAdvanceUpper 13951 64 1647 6 0x40c1050444103045c100040c10004f41030564105040c107042c1030414147040c111041c1030400100040c10b04141030400100040c105
    extraCountTo13951 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14079 : oddPrimeCount 14079 ≤ 1658 :=
  smallPrimeAdvanceUpper 14015 64 1653 5 0x5ac103041c125040c10d04001030400105040c165044c103041410b040c10004341030400111040c1070414103042c100040c105041c103
    extraCountTo14015 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14143 : oddPrimeCount 14143 ≤ 1663 :=
  smallPrimeAdvanceUpper 14079 64 1658 5 0x400100040c10005241030444105040c11704ec1030414100040c167042c103044c107040c11d0414103051c10d040c105050c103053c100
    extraCountTo14079 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14207 : oddPrimeCount 14207 ≤ 1670 :=
  smallPrimeAdvanceUpper 14143 64 1663 7 0x40c10704001030400105040c100041c103041411f040c1250400103040010b040c10d0414103041c117040c1050400103042c107040c100
    extraCountTo14143 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14271 : oddPrimeCount 14271 ≤ 1674 :=
  smallPrimeAdvanceUpper 14207 64 1670 4 0x43410304f4105040c13b04001030414129040c10704ac103045c11d040c10004141030400100040c10504d41030434111040c10b044c103
    extraCountTo14207 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14335 : oddPrimeCount 14335 ≤ 1680 :=
  smallPrimeAdvanceUpper 14271 64 1674 6 0x41c105040c16d04001030414107040c11f0400103044414f040c100041410304a410b040c105059c1030400100040c100041c103042c105
    extraCountTo14271 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14399 : oddPrimeCount 14399 ≤ 1685 :=
  smallPrimeAdvanceUpper 14335 64 1680 5 0x40c10d04001030414100040c171047c103041c153040c13504141030400107040c105042c1030524113040c10004001030494105040c107
    extraCountTo14335 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14463 : oddPrimeCount 14463 ≤ 1695 :=
  smallPrimeAdvanceUpper 14399 64 1685 10 0x4001030414100040c100041c1030434100040c100041410304bc100040c1050400103041c10b040c10004001030584105040c1130400103
    extraCountTo14399 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14527 : oddPrimeCount 14527 ≤ 1699 :=
  smallPrimeAdvanceUpper 14463 64 1695 4 0x414111040c11d04a4103047c100040c1070414103040012b040c105041c1030444100040c159042c103045c105040c10004341030414149
    extraCountTo14463 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14591 : oddPrimeCount 14591 ≤ 1708 :=
  smallPrimeAdvanceUpper 14527 64 1699 9 0x40c10b04001030400107040c10004141030400100040c10504001030400100040c10704441030434105040c13d041c103041411d040c100
    extraCountTo14527 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14655 : oddPrimeCount 14655 ≤ 1715 :=
  smallPrimeAdvanceUpper 14591 64 1708 7 0x400103042c10d040c1110414103041c113040c10504bc1030400107040c10004001030400105040c100042c1030414161040c1070400103
    extraCountTo14591 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14719 : oddPrimeCount 14719 ≤ 1721 :=
  smallPrimeAdvanceUpper 14655 64 1715 6 0x40016b040c10b04141030400111040c105043410304d4100040c1130494103041c105040c10004f41030414107040c12f04001030400129
    extraCountTo14655 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14783 : oddPrimeCount 14783 ≤ 1732 :=
  smallPrimeAdvanceUpper 14719 64 1721 11 0x40c1000414103042c100040c10504001030400117040c100041c1030400105040c10004741030414100040c100042c103041c100040c100
    extraCountTo14719 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14847 : oddPrimeCount 14847 ≤ 1738 :=
  smallPrimeAdvanceUpper 14783 64 1732 6 0x414103045c107040c1050400103044c171040c10d04ec1030400105040c10704001030414100040c100041c103049410b040c1000414103
    extraCountTo14783 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14911 : oddPrimeCount 14911 ≤ 1745 :=
  smallPrimeAdvanceUpper 14847 64 1738 7 0x47c100040c105054c103041c159040c100040010305ac105040c100045c1030414100040c10004d4103040012f040c1070414103044410d
    extraCountTo14847 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo14975 : oddPrimeCount 14975 ≤ 1752 :=
  smallPrimeAdvanceUpper 14911 64 1745 7 0x40c105041c10304ac100040c10b040010305b4105040c100050c1030414100040c100044c1030400107040c10d0414103040010b040c105
    extraCountTo14911 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15039 : oddPrimeCount 15039 ≤ 1756 :=
  smallPrimeAdvanceUpper 14975 64 1752 4 0x444103051c100040c1070434103042c105040c135041c103041412b040c11104001030400117040c1530414103041c100040c105042c103
    extraCountTo14975 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15103 : oddPrimeCount 15103 ≤ 1763 :=
  smallPrimeAdvanceUpper 15039 64 1756 7 0x434107040c12905941030400105040c10b0400103041410d040c10704001030400111040c1000414103053c100040c105047c103040010b
    extraCountTo15039 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15167 : oddPrimeCount 15167 ≤ 1770 :=
  smallPrimeAdvanceUpper 15103 64 1763 7 0x40c1000474103041c105040c10d04001030414107040c10004941030400100040c1130414103040016d040c105045c103040013b040c11d
    extraCountTo15103 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15231 : oddPrimeCount 15231 ≤ 1776 :=
  smallPrimeAdvanceUpper 15167 64 1770 6 0x41c1030400105040c12b04441030414100040c10b0400103041c100040c1170414103050c107040c1050400103047c10d040c1000584103
    extraCountTo15167 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15295 : oddPrimeCount 15295 ≤ 1785 :=
  smallPrimeAdvanceUpper 15231 64 1776 9 0x400105040c1070400103041414f040c165041c103042c100040c10004141030400100040c1050400103041c111040c100040010304a4105
    extraCountTo15231 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15359 : oddPrimeCount 15359 ≤ 1793 :=
  smallPrimeAdvanceUpper 15295 64 1785 8 0x40c100042c1030414100040c13d04001030444100040c10704141030400100040c105041c103045c143040c16704001030434105040c100
    extraCountTo15295 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15423 : oddPrimeCount 15423 ≤ 1800 :=
  smallPrimeAdvanceUpper 15359 64 1793 7 0x400103041410b040c11304001030400107040c1000414103042c100040c10505641030400149040c107044c1030400105040c111041c103
    extraCountTo15359 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15487 : oddPrimeCount 15487 ≤ 1807 :=
  smallPrimeAdvanceUpper 15423 64 1800 7 0x414100040c10d042c10304ac100040c1000414103041c100040c10504341030400107040c100047c1030400105040c11705c41030414111
    extraCountTo15423 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15551 : oddPrimeCount 15551 ≤ 1813 :=
  smallPrimeAdvanceUpper 15487 64 1807 6 0x40c1070400103040010b040c12504141030434100040c10504ec103042c113040c10004d4103041c105040c12904001030414107040c100
    extraCountTo15487 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15615 : oddPrimeCount 15615 ≤ 1819 :=
  smallPrimeAdvanceUpper 15551 64 1813 6 0x59c10304bc100040c14f04141030400117040c10504941030400100040c10b041c103047c105040c11304001030414100040c1430434103
    extraCountTo15551 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15679 : oddPrimeCount 15679 ≤ 1829 :=
  smallPrimeAdvanceUpper 15615 64 1819 10 0x41c100040c11104141030400107040c105044c1030400100040c1000400103042c105040c10704001030414100040c100041c10304f4100
    extraCountTo15615 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15743 : oddPrimeCount 15743 ≤ 1835 :=
  smallPrimeAdvanceUpper 15679 64 1829 6 0x40c1000414103047410d040c105042c103041c129040c171045c103044c105040c10b053c1030414100040c10004001030400100040c107
    extraCountTo15679 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15807 : oddPrimeCount 15807 ≤ 1843 :=
  smallPrimeAdvanceUpper 15743 64 1835 8 0x4141030400113040c105041c103040010b040c10004341030400105040c11f04ac1030414100040c10004441030400107040c1000414103
    extraCountTo15743 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15871 : oddPrimeCount 15871 ≤ 1847 :=
  smallPrimeAdvanceUpper 15807 64 1843 4 0x400161040c10504001030434100040c107042c103051c105040c12f041c103041410d040c10b054c1030594100040c11d0414103041c13b
    extraCountTo15807 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15935 : oddPrimeCount 15935 ≤ 1856 :=
  smallPrimeAdvanceUpper 15871 64 1847 9 0x40c10504001030400107040c1000400103045c105040c10d04001030414100040c1070400103042c100040c10004141030444159040c105
    extraCountTo15871 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo15999 : oddPrimeCount 15999 ≤ 1861 :=
  smallPrimeAdvanceUpper 15935 64 1856 5 0x400103044c16b040c12504a4103041c105040c100042c1030414107040c10004001030434113040c10b041410304ec100040c1050444103
    extraCountTo15935 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo16063 : oddPrimeCount 16063 ≤ 1867 :=
  smallPrimeAdvanceUpper 15999 64 1861 6 0x40010d040c100041c103050c105040c1530494103041410b040c1110400103041c12b040c13d0414103042c107040c10504001030400100
    extraCountTo15999 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo16127 : oddPrimeCount 16127 ≤ 1876 :=
  smallPrimeAdvanceUpper 16063 64 1867 9 0x40c10004001030400105040c10704341030414100040c100041c1030400111040c10004141030564100040c105051c103041c117040c100
    extraCountTo16063 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo16191 : oddPrimeCount 16191 ≤ 1881 :=
  smallPrimeAdvanceUpper 16127 64 1876 5 0x5fc1030434105040c10004001030414143040c11f047410305ac10b040c1070414103044c167040c105041c103042c100040c1000400103
    extraCountTo16127 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo16255 : oddPrimeCount 16255 ≤ 1888 :=
  smallPrimeAdvanceUpper 16191 64 1881 7 0x400105040c16104441030414113040c10d047c1030400107040c10004141030400100040c105043410305b4125040c10704001030400105
    extraCountTo16191 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo16319 : oddPrimeCount 16319 ≤ 1892 :=
  smallPrimeAdvanceUpper 16255 64 1888 4 0x40c147041c1030414100040c135040010304a4149040c1130414103041c10b040c10504ac1030400107040c11704bc103042c105040c100
    extraCountTo16255 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem extraCountTo16383 : oddPrimeCount 16383 ≤ 1899 :=
  smallPrimeAdvanceUpper 16319 64 1892 7 0x44c103041411d040c10704001030444100040c13b04141030400153040c105042c1030400100040c10d0400103041c105040c10b0400103
    extraCountTo16319 (by decide +kernel)

end A085265.DyadicPrimeCount
namespace A085267.SameJ
open A085265.DyadicPrimeCount

private theorem improved_1601 (J : ℕ) (hlo : 1601 ≤ J) (hhi : J ≤ 2047) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (297/1000:ℚ)*(J:ℚ) := by
  by_cases h1667 : J ≤ 1667
  · exact from_seed (lo:=1601) (x:=3335) (cnt:=469) (num:=297) (den:=1000) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo3335 (by decide) (by decide)
  by_cases h1763 : J ≤ 1763
  · exact from_seed (lo:=1668) (x:=3527) (cnt:=491) (num:=297) (den:=1000) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo3527 (by decide) (by decide)
  by_cases h1853 : J ≤ 1853
  · exact from_seed (lo:=1764) (x:=3707) (cnt:=516) (num:=297) (den:=1000) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo3707 (by decide) (by decide)
  by_cases h1981 : J ≤ 1981
  · exact from_seed (lo:=1854) (x:=3963) (cnt:=547) (num:=297) (den:=1000) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo3963 (by decide) (by decide)
  exact from_seed (lo:=1982) (x:=4287) (cnt:=587) (num:=297) (den:=1000) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo4287 (by decide) (by decide)

private theorem improved_2048 (J : ℕ) (hlo : 2048 ≤ J) (hhi : J ≤ 4095) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (28/100:ℚ)*(J:ℚ) := by
  by_cases h2079 : J ≤ 2079
  · exact from_seed (lo:=2048) (x:=4159) (cnt:=572) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo4159 (by decide) (by decide)
  by_cases h2111 : J ≤ 2111
  · exact from_seed (lo:=2080) (x:=4223) (cnt:=577) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo4223 (by decide) (by decide)
  by_cases h2143 : J ≤ 2143
  · exact from_seed (lo:=2112) (x:=4287) (cnt:=587) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo4287 (by decide) (by decide)
  by_cases h2203 : J ≤ 2203
  · exact from_seed (lo:=2144) (x:=4407) (cnt:=598) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo4407 (by decide) (by decide)
  by_cases h2267 : J ≤ 2267
  · exact from_seed (lo:=2204) (x:=4535) (cnt:=614) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo4535 (by decide) (by decide)
  by_cases h2331 : J ≤ 2331
  · exact from_seed (lo:=2268) (x:=4663) (cnt:=630) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo4663 (by decide) (by decide)
  by_cases h2427 : J ≤ 2427
  · exact from_seed (lo:=2332) (x:=4855) (cnt:=649) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo4855 (by decide) (by decide)
  by_cases h2523 : J ≤ 2523
  · exact from_seed (lo:=2428) (x:=5047) (cnt:=674) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo5047 (by decide) (by decide)
  by_cases h2671 : J ≤ 2671
  · exact from_seed (lo:=2524) (x:=5343) (cnt:=705) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo5343 (by decide) (by decide)
  by_cases h2831 : J ≤ 2831
  · exact from_seed (lo:=2672) (x:=5663) (cnt:=745) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo5663 (by decide) (by decide)
  by_cases h3028 : J ≤ 3028
  · exact from_seed (lo:=2832) (x:=6057) (cnt:=789) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo6057 (by decide) (by decide)
  by_cases h3284 : J ≤ 3284
  · exact from_seed (lo:=3029) (x:=6569) (cnt:=848) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo6569 (by decide) (by decide)
  by_cases h3584 : J ≤ 3584
  · exact from_seed (lo:=3285) (x:=7169) (cnt:=915) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo7169 (by decide) (by decide)
  by_cases h3967 : J ≤ 3967
  · exact from_seed (lo:=3585) (x:=7935) (cnt:=1001) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.smallCountTo7935 (by decide) (by decide)
  exact from_seed (lo:=3968) (x:=8895) (cnt:=1107) (num:=28) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.extraCountTo8895 (by decide) (by decide)

private theorem improved_4096 (J : ℕ) (hlo : 4096 ≤ J) (hhi : J ≤ 8191) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (27/100:ℚ)*(J:ℚ) := by
  by_cases h4415 : J ≤ 4415
  · exact from_seed (lo:=4096) (x:=8831) (cnt:=1099) (num:=27) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.extraCountTo8831 (by decide) (by decide)
  by_cases h4831 : J ≤ 4831
  · exact from_seed (lo:=4416) (x:=9663) (cnt:=1192) (num:=27) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.extraCountTo9663 (by decide) (by decide)
  by_cases h5343 : J ≤ 5343
  · exact from_seed (lo:=4832) (x:=10687) (cnt:=1302) (num:=27) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.extraCountTo10687 (by decide) (by decide)
  by_cases h6015 : J ≤ 6015
  · exact from_seed (lo:=5344) (x:=12031) (cnt:=1439) (num:=27) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.extraCountTo12031 (by decide) (by decide)
  by_cases h6847 : J ≤ 6847
  · exact from_seed (lo:=6016) (x:=13695) (cnt:=1618) (num:=27) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.extraCountTo13695 (by decide) (by decide)
  by_cases h7935 : J ≤ 7935
  · exact from_seed (lo:=6848) (x:=15871) (cnt:=1847) (num:=27) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.extraCountTo15871 (by decide) (by decide)
  exact from_seed (lo:=7936) (x:=16383) (cnt:=1899) (num:=27) (den:=100) (by omega) (by omega) A085265.DyadicPrimeCount.extraCountTo16383 (by decide) (by decide)
end A085267.SameJ
namespace A085267.SameJ
open Finset A085265.DyadicPrimeCount
private theorem improved_8192 (J : ℕ) (hlo : 8192 ≤ J) (hhi : J ≤ 16383) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (289/1000:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 13 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/13 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := improved_4096 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/13 : ℕ) : ℚ)*13 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 13
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (8192 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

private theorem improved_16384 (J : ℕ) (hlo : 16384 ≤ J) (hhi : J ≤ 32767) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (288/1000:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 14 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/14 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := improved_8192 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/14 : ℕ) : ℚ)*14 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 14
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (16384 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

private theorem improved_32768 (J : ℕ) (hlo : 32768 ≤ J) (hhi : J ≤ 65535) :
    (oddPrimeCount (2*J+1) : ℚ) ≤ (278/1000:ℚ)*(J:ℚ) := by
  have step := dyadic_step J 15 (by decide) (by omega)
  have stepQ : (oddPrimeCount (2*J+1) : ℚ) ≤
      (oddPrimeCount (2*(J/2)+1) : ℚ) + (((2*J+1)/15 : ℕ) : ℚ) := by exact_mod_cast step
  have previous := improved_16384 (J/2) (by omega) (by omega)
  have divQ : (((2*J+1)/15 : ℕ) : ℚ)*15 ≤ 2*(J:ℚ)+1 := by
    exact_mod_cast Nat.div_mul_le_self (2*J+1) 15
  have halfQ : 2*((J/2 : ℕ) : ℚ) ≤ J := by
    exact_mod_cast (show 2*(J/2) ≤ J by omega)
  have lowQ : (32768 : ℚ) ≤ J := by exact_mod_cast hlo
  linarith only [stepQ, previous, divQ, halfQ, lowQ]

end A085267.SameJ

namespace A085267.SameJ
open scoped BigOperators
private def anchorProfile100 (row : ℕ × ℕ × ℚ × ℚ) : Prop :=
  ∀ A ∈ profilePrimes.powerset, ∀ t : Fin 5,
    firstProfileJ row.1 A t.val ≤ row.2.1 →
      0 ≤ profileSlope row.2.2.1 row.2.2.2 A t.val ∧
        101 + profileError (A.card+t.val) - (A.card:ℚ) <
          (firstProfileJ row.1 A t.val:ℚ) * profileSlope row.2.2.1 row.2.2.2 A t.val
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor1601 : anchorProfile100 (1601,2047,(297/1000:ℚ),(199283/1000000:ℚ)) := by
  unfold anchorProfile100
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor2048 : anchorProfile100 (2048,4095,(7/25:ℚ),(200323/1000000:ℚ)) := by
  unfold anchorProfile100
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor4096 : anchorProfile100 (4096,8191,(27/100:ℚ),(41/200:ℚ)) := by
  unfold anchorProfile100
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor8192 : anchorProfile100 (8192,16383,(289/1000:ℚ),(41/200:ℚ)) := by
  unfold anchorProfile100
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor16384 : anchorProfile100 (16384,32767,(288/1000:ℚ),(41/200:ℚ)) := by
  unfold anchorProfile100
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor32768 : anchorProfile100 (32768,65535,(278/1000:ℚ),(41/200:ℚ)) := by
  unfold anchorProfile100
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor65536 : anchorProfile100 (65536,131071,(2663/10000:ℚ),(41/200:ℚ)) := by
  unfold anchorProfile100
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor131072 : anchorProfile100 (131072,262143,(627/2500:ℚ),(41/200:ℚ)) := by
  unfold anchorProfile100
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor262144 : anchorProfile100 (262144,524287,(1183/5000:ℚ),(41/200:ℚ)) := by
  unfold anchorProfile100
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchor524288 : anchorProfile100 (524288,1000000,(559/2500:ℚ),(41/200:ℚ)) := by
  unfold anchorProfile100
  decide +kernel

theorem profile_all100 {lo hi J : ℕ} {α R : ℚ}
    (hanchor100 : anchorProfile100 (lo,hi,α,R)) (hlo : lo ≤ J) (hhi : J ≤ hi)
    (A : Finset ℕ) (hA : A ⊆ ({3,5,7,11,13,17} : Finset ℕ))
    (t : ℕ) (ht : t < 5) (hprod : (∏ p ∈ A, p) * 19^t ≤ 2*J+2) :
    (J:ℚ)*(α + 2*(R-A085265.SameJ.recip A)) - (A.card:ℚ) +
      (101+(if A.card+t = 0 then 0 else (2:ℚ)^(A.card+t-1))) <
      (J:ℚ)*(∏ p ∈ A, (1-1/(p:ℚ)))*(18/19:ℚ)^t := by
  have hmin : firstProfileJ lo A t ≤ J := by
    unfold firstProfileJ
    exact max_le hlo (by omega)
  have hmem : A ∈ profilePrimes.powerset := Finset.mem_powerset.mpr hA
  obtain ⟨hslope, hanchor⟩ :=
    hanchor100 A hmem ⟨t,ht⟩ (hmin.trans hhi)
  change 0 ≤ profileSlope α R A t at hslope
  change 101 + profileError (A.card+t) - (A.card:ℚ) <
    (firstProfileJ lo A t:ℚ) * profileSlope α R A t at hanchor
  have hq : (firstProfileJ lo A t:ℚ) ≤ (J:ℚ) := by exact_mod_cast hmin
  have gap := hanchor.trans_le (mul_le_mul_of_nonneg_right hq hslope)
  change (J:ℚ)*(α + 2*(R-A085265.SameJ.recip A)) - (A.card:ℚ) +
    (101+profileError (A.card+t)) < _
  calc
    _ = (J:ℚ)*(α + 2*(R-A085265.SameJ.recip A)) +
        (101+profileError (A.card+t)-(A.card:ℚ)) := by ring
    _ < (J:ℚ)*(α + 2*(R-A085265.SameJ.recip A)) +
        (J:ℚ)*profileSlope α R A t := by linarith only [gap]
    _ = _ := by unfold profileSlope; ring

end A085267.SameJ

namespace A085267.SameJ.Assembly
open scoped BigOperators
theorem combine100 {J : ℕ} {S : Finset ℕ} {α R : ℚ}
    (hlo : 1601 ≤ J) (hhi : J ≤ 1000000) (hS : ∀ p ∈ S, 2 < p ∧ p.Prime)
    (hB : (∏ p ∈ S, p) ≤ 2*J+2)
    (hcount : ((A085265.SameJ.oddPrimes (2*J+1)).card : ℚ) ≤ α*(J:ℚ))
    (hrecip : A085265.SameJ.recip (A085265.SameJ.active J) ≤ R)
    (hprofile : ∀ A : Finset ℕ, A ⊆ smallPrimes → ∀ t : ℕ, t < 5 →
      (∏ p ∈ A, p) * 19^t ≤ 2*J+2 →
      (J:ℚ)*(α + 2*(R-A085265.SameJ.recip A)) - (A.card:ℚ) + (101+err (A.card+t)) <
        (J:ℚ)*largeRho A*(18/19:ℚ)^t) :
    ((∑ p ∈ A085265.SameJ.oddPrimes (2*J+1) \ S, (2*J/(p^2)+1) : ℕ):ℚ) +
      (101+err S.card) < (J:ℚ)*largeRho S := by
  let A := S ∩ smallPrimes
  let T := S \ A
  have haS : A ⊆ S := Finset.inter_subset_left
  have hat : Disjoint A T := Finset.disjoint_left.mpr
    (fun _ ha ht => (Finset.mem_sdiff.mp ht).2 ha)
  have hsplit : A ∪ T = S := Finset.union_sdiff_of_subset haS
  have card : A.card+T.card = S.card := by rw [← Finset.card_union_of_disjoint hat,hsplit]
  have large (p : ℕ) (hp : p ∈ T) : 19 ≤ p := by
    obtain ⟨hs,ha⟩ := Finset.mem_sdiff.mp hp
    have tab : ∀ t : Fin 19, 2 < t.val → Nat.Prime t.val → t.val ∈ smallPrimes := by decide
    by_contra! h
    have prop := hS p hs
    exact ha (Finset.mem_inter.mpr ⟨hs,tab ⟨p,h⟩ prop.1 prop.2⟩)
  have pT : 19^T.card ≤ ∏ p ∈ T,p := by
    simpa only [Finset.prod_const] using (Finset.prod_le_prod' (fun p hp => large p hp))
  have pA : (∏ p ∈ A,p)*19^T.card ≤ 2*J+2 := calc
    _ ≤ _ := Nat.mul_le_mul_left (∏ p ∈ A,p) pT
    _ = ∏ p ∈ S,p := by rw [← Finset.prod_union hat,hsplit]
    _ ≤ _ := hB
  have pApos : 0 < ∏ p ∈ A,p := Finset.prod_pos (fun p hp => by have := (hS p (haS hp)).1; omega)
  have pTle : 19^T.card ≤ 2*J+2 := (Nat.le_mul_of_pos_left _ pApos).trans pA
  have ht : T.card < 5 := by
    by_contra! hk
    have high := Nat.pow_le_pow_right (by decide : 0 < 19) hk
    omega
  have hTρ : (18/19:ℚ)^T.card ≤ largeRho T := by
    have point (p : ℕ) (hp : p ∈ T) : (18/19:ℚ) ≤ 1-1/(p:ℚ) := by
      have pq : (19:ℚ) ≤ p := by exact_mod_cast large p hp
      have inf := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 19) pq
      linarith
    have bound (U : Finset ℕ) (hu : ∀ p ∈ U, (18/19:ℚ) ≤ 1-1/(p:ℚ)) :
        (18/19:ℚ)^U.card ≤ largeRho U := by
      induction U using Finset.induction_on with
      | empty => simp [largeRho]
      | @insert p U hp ih =>
        have hp' := hu p (Finset.mem_insert_self p U)
        have hi := ih (fun q hq => hu q (Finset.mem_insert_of_mem hq))
        have h := mul_le_mul hp' hi (by positivity)
          (by linarith only [hp'] : 0 ≤ 1-1/(p:ℚ))
        simpa [largeRho, hp, pow_succ, mul_comm] using h
    exact bound T point
  have hρA := rho_nonneg' (S := A) (fun p hp => (hS p (haS hp)).1)
  have hrho : largeRho A * largeRho T = largeRho S := by
    unfold largeRho
    rw [← Finset.prod_union hat,hsplit]
  have hright : (J:ℚ)*largeRho A*(18/19:ℚ)^T.card ≤ (J:ℚ)*largeRho S := calc
    _ = (J:ℚ)*(largeRho A*(18/19:ℚ)^T.card) := by ring
    _ ≤ (J:ℚ)*(largeRho A*largeRho T) := by gcongr
    _ = _ := by rw [hrho]
  have hsmall : A ⊆ smallPrimes := Finset.inter_subset_right
  have hactive : A ⊆ A085265.SameJ.active J := A085265.SameJ.mask_active (by omega) hsmall
  have lower := hprofile A hsmall T.card ht pA
  have upper := A085265.SameJ.cost haS hactive hcount hrecip
  rw [← card]
  exact ((add_le_add upper (le_refl (101+err (A.card+T.card)))).trans_lt lower).trans_le hright

theorem budget100 {J : ℕ} {S : Finset ℕ} (hlo : 1601 ≤ J) (hhi : J ≤ 1000000)
    (hS : ∀ p ∈ S, 2 < p ∧ p.Prime) (hB : (∏ p ∈ S, p) ≤ 2*J+2) :
    ((∑ p ∈ A085265.SameJ.oddPrimes (2*J+1) \ S, (2*J/(p^2)+1) : ℕ):ℚ) +
      (101+(if S.card=0 then 0 else (2:ℚ)^(S.card-1))) <
        (J:ℚ)*(∏ p ∈ S, (1-1/(p:ℚ))) := by
  by_cases h2047 : J ≤ 2047
  · apply combine100 (α := (297/1000:ℚ)) (R := (199283/1000000:ℚ)) hlo hhi hS hB
    · exact A085267.SameJ.improved_1601 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_2047 (by omega)
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor1601 (by omega) (by omega) A ha t ht hp
  by_cases h4095 : J ≤ 4095
  · apply combine100 (α := (7/25:ℚ)) (R := (200323/1000000:ℚ)) hlo hhi hS hB
    · simpa only [A085265.SameJ.oddPrimes, A085265.DyadicPrimeCount.oddPrimeCount, A085265.DyadicPrimeCount.oddPrimesUpTo, show (28/100:ℚ) = 7/25 by norm_num] using A085267.SameJ.improved_2048 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_4095 (by omega)
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor2048 (by omega) (by omega) A ha t ht hp
  by_cases h8191 : J ≤ 8191
  · apply combine100 (α := (27/100:ℚ)) (R := (41/200:ℚ)) hlo hhi hS hB
    · exact A085267.SameJ.improved_4096 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_global J
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor4096 (by omega) (by omega) A ha t ht hp
  by_cases h16383 : J ≤ 16383
  · apply combine100 (α := (289/1000:ℚ)) (R := (41/200:ℚ)) hlo hhi hS hB
    · exact A085267.SameJ.improved_8192 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_global J
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor8192 (by omega) (by omega) A ha t ht hp
  by_cases h32767 : J ≤ 32767
  · apply combine100 (α := (288/1000:ℚ)) (R := (41/200:ℚ)) hlo hhi hS hB
    · exact A085267.SameJ.improved_16384 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_global J
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor16384 (by omega) (by omega) A ha t ht hp
  by_cases h65535 : J ≤ 65535
  · apply combine100 (α := (278/1000:ℚ)) (R := (41/200:ℚ)) hlo hhi hS hB
    · exact A085267.SameJ.improved_32768 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_global J
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor32768 (by omega) (by omega) A ha t ht hp
  by_cases h131071 : J ≤ 131071
  · apply combine100 (α := (2663/10000:ℚ)) (R := (41/200:ℚ)) hlo hhi hS hB
    · exact A085267.SameJ.band_65536 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_global J
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor65536 (by omega) (by omega) A ha t ht hp
  by_cases h262143 : J ≤ 262143
  · apply combine100 (α := (627/2500:ℚ)) (R := (41/200:ℚ)) hlo hhi hS hB
    · exact A085267.SameJ.band_131072 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_global J
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor131072 (by omega) (by omega) A ha t ht hp
  by_cases h524287 : J ≤ 524287
  · apply combine100 (α := (1183/5000:ℚ)) (R := (41/200:ℚ)) hlo hhi hS hB
    · exact A085267.SameJ.band_262144 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_global J
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor262144 (by omega) (by omega) A ha t ht hp
  by_cases h1000000 : J ≤ 1000000
  · apply combine100 (α := (559/2500:ℚ)) (R := (41/200:ℚ)) hlo hhi hS hB
    · exact A085267.SameJ.band_524288 J (by omega) (by omega)
    · exact A085265.SameJ.active_recip_global J
    · intro A ha t ht hp
      exact A085267.SameJ.profile_all100 A085267.SameJ.anchor524288 (by omega) (by omega) A ha t ht hp
  omega
end A085267.SameJ.Assembly

namespace A085265InclusionExclusion
open A085265Sieve

theorem medium_count100 {n J b g : ℕ} {S : Finset ℕ} (D : PrimeEnumeration S)
    (hlo : 1601 ≤ J) (hhi : J ≤ 1000000) (hb : b=1 ∨ b=2)
    (hS : ∀ p ∈ S, 2<p ∧ p.Prime)
    (hreg : ∀ p : ℕ, 2<p → p.Prime → (p∈S ↔ p^2∣n))
    (hB : (∏ p ∈ S,p) ≤ 2*J+2)
    (hcover : (candidateSet D.ps J b).card ≤ g +
      ∑ p ∈ (largePrimeSet (2*J+1)) \ S, (hitSet n p D.ps J b).card) : 100 < g := by
  classical
  let P := (largePrimeSet (2*J+1)) \ S
  have budget := A085267.SameJ.Assembly.budget100 (S:=S) hlo hhi hS hB
  have hb2 : b ≤ 2 := by rcases hb with rfl | rfl <;> omega
  have initial := initial_candidates D b J hS hb
  have hh : (candidateSet D.ps J b).card ≤ g + ∑ p ∈ P, (2*J/(p^2)+1) := by
    refine hcover.trans (Nat.add_le_add_left ?_ _)
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hh,hno⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨h2,hpr⟩ := (Finset.mem_filter.mp hh).2
    exact hit_card_raw D.ps hpr h2 (fun h => hno ((hreg p h2 hpr).mpr h)) hb2
  have hcast : ((candidateSet D.ps J b).card:ℚ) ≤ (g:ℚ) + ((∑ p ∈ P, (2*J/(p^2)+1) : ℕ):ℚ) := by
    exact_mod_cast hh
  change ((∑ p ∈ P, (2*J/(p^2)+1) : ℕ):ℚ) + (101 + initialError S.card) < (J:ℚ)*largeRho S at budget
  have strict : (100:ℚ) < g := by linarith
  exact_mod_cast strict
end A085265InclusionExclusion


-- The underlying sieve is adapted from https://github.com/lefttosolve2/open-math-agents/pull/18396

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/691eea0cbcfbfe2fa96eaec21153ab45b8a9b32e/proofs/oeis-a085264.R1.H3.lean (via LTS Wiki)
-- Credit: @Genbox
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 8192 in
section

namespace OMA.PackedConvolution

open Finset

def pack (base count : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range count, f i * base^i

theorem pack_succ (base count : ℕ) (f : ℕ → ℕ) :
    pack base (count+1) f = f 0 + base * pack base count (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', add_comm, mul_sum]
  simp only [pow_zero, mul_one, add_right_inj]
  apply sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

theorem digit_pack {base count i : ℕ} (f : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ j < count, f j < base) (hi : i < count) :
    pack base count f / base^i % base = f i := by
  induction count generalizing f i with
  | zero => omega
  | succ count ih =>
    rw [pack_succ]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (bound 0 (by omega))
    | succ i =>
      have hzero : f 0 / base = 0 := Nat.div_eq_of_lt (bound 0 (by omega))
      rw [pow_succ' base i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ positive,
        hzero, Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => bound (j+1) (by omega)) (by omega)

def convolution (m n : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range m, ∑ j ∈ range n, if k = i+j then f i*g j else 0

theorem pack_mul (base m n : ℕ) (f g : ℕ → ℕ) :
    pack base m f * pack base n g = pack base (m+n) (convolution m n f g) := by
  unfold pack convolution
  rw [sum_mul]
  simp_rw [mul_sum]
  calc
    ∑ i ∈ range m, ∑ j ∈ range n, (f i*base^i)*(g j*base^j) =
        ∑ i ∈ range m, ∑ j ∈ range n, ∑ k ∈ range (m+n),
          (if k=i+j then f i*g j else 0)*base^k := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have ht : i+j ∈ range (m+n) := by
        have := mem_range.mp hi
        have := mem_range.mp hj
        rw [mem_range]
        omega
      simp_rw [ite_mul, zero_mul]
      rw [sum_ite_eq', if_pos ht, pow_add]
      ring
    _ = ∑ i ∈ range m, ∑ k ∈ range (m+n), ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ k ∈ range (m+n), ∑ i ∈ range m, ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := sum_comm
    _ = ∑ k ∈ range (m+n),
        (∑ i ∈ range m, ∑ j ∈ range n, if k=i+j then f i*g j else 0)*base^k := by
      simp_rw [sum_mul]

private theorem convolution_right (m n k : ℕ) (f g : ℕ → ℕ) :
    convolution m n f g k =
      ∑ j ∈ range n, if j ≤ k ∧ k - j < m then f (k-j)*g j else 0 := by
  unfold convolution
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ≤ k
  · have eq (i : ℕ) : k = i+j ↔ i = k-j := by omega
    simp_rw [eq]
    simp only [sum_ite_eq', Finset.mem_range, hj, true_and]
  · have ne (i : ℕ) : ¬ k = i+j := by omega
    simp [hj, ne]

def squarefreeDigit (i : ℕ) : ℕ := if Squarefree i then 1 else 0

def squareDigit (i : ℕ) : ℕ := if 0 < i ∧ i.sqrt^2 = i then 1 else 0

private def squareRoster (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun i => 0 < i ∧ i.sqrt^2 = i)

theorem squareRoster_card_le (N : ℕ) : (squareRoster N).card ≤ N.sqrt := by
  have h : (squareRoster N).card ≤ (Icc 1 N.sqrt).card := by
    apply card_le_card_of_injOn Nat.sqrt
    · intro i hi
      have hm := mem_filter.mp hi
      rw [Finset.mem_range] at hm
      exact Finset.mem_Icc.mpr
        ⟨Nat.sqrt_pos.mpr hm.2.1, Nat.sqrt_le_sqrt (by omega)⟩
    · intro i hi j hj e
      have hi := (mem_filter.mp hi).2.2
      have hj := (mem_filter.mp hj).2.2
      exact hi.symm.trans (e ▸ hj)
  simpa [Nat.card_Icc] using h

theorem convolution_square_bound (N k : ℕ) :
    convolution (N+1) (N+1) squarefreeDigit squareDigit k ≤ N.sqrt := by
  rw [convolution_right]
  calc
    _ ≤ ∑ j ∈ range (N+1), squareDigit j := by
      apply sum_le_sum
      intro j _
      by_cases pred : j ≤ k ∧ k-j<N+1
      · have h : squarefreeDigit (k-j) ≤ 1 := by unfold squarefreeDigit; split <;> omega
        simpa [pred] using Nat.mul_le_mul_right (squareDigit j) h
      · rw [if_neg pred]
        exact Nat.zero_le _
    _ = (squareRoster N).card := by simp [squareDigit,squareRoster]
    _ ≤ N.sqrt := squareRoster_card_le N

def representationCount (n : ℕ) : ℕ :=
  ((range (n.sqrt+1)).filter (fun k => 0 < k ∧ k^2 < n ∧ Squarefree (n-k^2))).card

theorem convolution_square_eq (N n : ℕ) (h : n ≤ N) :
    convolution (N+1) (N+1) squarefreeDigit squareDigit n = representationCount n := by
  rw [convolution_right]
  let good (j : ℕ) : Prop := 0<j ∧ j.sqrt^2=j ∧ j<n ∧ Squarefree (n-j)
  let (j : ℕ) : Decidable (good j) :=
    inferInstanceAs (Decidable (0<j ∧ j.sqrt^2=j ∧ j<n ∧ Squarefree (n-j)))
  let support := (range (N+1)).filter good
  have fold :
      (∑ j ∈ range (N+1), if j≤n ∧ n-j<N+1 then squarefreeDigit (n-j)*squareDigit j else 0) =
      support.card := by
    rw [show support.card = ∑ j ∈ range (N+1), (if good j then (1:ℕ) else 0) by
      simp [support]]
    apply sum_congr rfl
    intro j _
    by_cases hj : j < n
    · have hj' : j≤n ∧ n-j<N+1 := by omega
      by_cases jPow : 0<j ∧ j.sqrt^2=j <;> by_cases sf : Squarefree (n-j)
      all_goals simp [hj',hj,good,squarefreeDigit,squareDigit,jPow,sf]
    · by_cases he : j=n
      · subst j
        simp [good,squarefreeDigit, squareDigit]
      · have above : ¬ j≤n := by omega
        simp [good, hj, above]
  rw [fold, representationCount]
  refine card_bij' (fun j _ => j.sqrt) (fun k _ => k^2) ?forward ?backward ?left ?right
  case forward =>
    intro j hj
    have hx := (mem_filter.mp hj).2
    rcases hx with ⟨pos,square,below,sf⟩
    refine mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt below.le)
    · exact ⟨Nat.sqrt_pos.mpr pos, by rwa [square], by rwa [square]⟩
  case backward =>
    intro k hk
    have hx := (mem_filter.mp hk).2
    rcases hx with ⟨pos,below,sf⟩
    refine mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact ⟨by positivity, by simp [Nat.sqrt_eq'], below, sf⟩
  case left =>
    intro j hj
    exact (mem_filter.mp hj).2.2.1
  case right =>
    intro k _
    exact Nat.sqrt_eq' k

def truncatedSquareDigit (cap i : ℕ) : ℕ :=
  if 0 < i ∧ i.sqrt^2 = i ∧ i.sqrt ≤ cap then 1 else 0

private theorem truncatedSquare_sum_le (cap count : ℕ) :
    (∑ i ∈ range count, truncatedSquareDigit cap i) ≤ cap := by
  simp only [truncatedSquareDigit, sum_boole]
  have h :
      ((range count).filter (fun i => 0 < i ∧ i.sqrt^2 = i ∧ i.sqrt≤cap)).card ≤ (Icc 1 cap).card := by
    apply card_le_card_of_injOn Nat.sqrt
    · intro i hi
      have hm := (mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr ⟨Nat.sqrt_pos.mpr hm.1,hm.2.2⟩
    · intro i hi j hj e
      have hi := (mem_filter.mp hi).2.2.1
      have hj := (mem_filter.mp hj).2.2.1
      exact hi.symm.trans (e ▸ hj)
  simpa [Nat.card_Icc] using h

theorem convolution_truncated_bound (start m n cap k : ℕ) :
    convolution m n (fun i => squarefreeDigit (start+i)) (truncatedSquareDigit cap) k ≤ cap := by
  rw [convolution_right]
  refine le_trans (sum_le_sum (g := fun j => truncatedSquareDigit cap j) ?_)
    (truncatedSquare_sum_le cap n)
  intro j _
  by_cases pred : j ≤ k ∧ k - j < m
  · have small : squarefreeDigit (start+(k-j)) ≤ 1 := by
      unfold squarefreeDigit
      split <;> omega
    simpa only [if_pos pred, one_mul] using Nat.mul_le_mul_right (truncatedSquareDigit cap j) small
  · rw [if_neg pred]
    exact Nat.zero_le _

theorem convolution_truncated_le (start m n cap k : ℕ) :
    convolution m n (fun i => squarefreeDigit (start+i)) (truncatedSquareDigit cap) k ≤
      representationCount (start+k) := by
  rw [convolution_right]
  let good (j : ℕ) : Prop :=
    (j ≤ k ∧ k - j < m) ∧ (0 < j ∧ j.sqrt^2=j ∧ j.sqrt≤cap) ∧ Squarefree (start+(k-j))
  let (j : ℕ) : Decidable (good j) :=
    inferInstanceAs (Decidable ((j ≤ k ∧ k - j < m) ∧ (0 < j ∧ j.sqrt^2=j ∧ j.sqrt≤cap) ∧ Squarefree (start+(k-j))))
  let support := (range n).filter good
  have fold :
      (∑ j ∈ range n, if j ≤ k ∧ k - j < m then
        squarefreeDigit (start+(k-j))*truncatedSquareDigit cap j else 0) = support.card := by
    rw [show support.card = ∑ j ∈ range n, (if good j then (1:ℕ) else 0) by simp [support]]
    apply sum_congr rfl
    intro j _
    by_cases p : j≤k ∧ k - j < m
    by_cases q : 0 < j ∧ j.sqrt^2=j ∧ j.sqrt≤cap
    by_cases f : Squarefree (start+(k-j))
    all_goals simp [*, good, squarefreeDigit, truncatedSquareDigit]
  rw [fold, representationCount]
  apply card_le_card_of_injOn Nat.sqrt
  · intro j hj
    have jm := (mem_filter.mp hj).2
    obtain ⟨⟨loc,_⟩,⟨pos,sq,_⟩,sf⟩ := jm
    have nonzero : 0 < start+(k-j) := Nat.pos_of_ne_zero sf.ne_zero
    have jlt : j < start+k := by omega
    have eq : start+(k-j) = start+k-j := by omega
    refine mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩
    · exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt jlt.le)
    · exact ⟨Nat.sqrt_pos.mpr pos, by rwa [sq], by rwa [sq, ← eq]⟩
  · intro i hi j hj e
    have hi := (mem_filter.mp hi).2.2.1.2.1
    have hj := (mem_filter.mp hj).2.2.1.2.1
    exact hi.symm.trans (e ▸ hj)

theorem pack_add (base count : ℕ) (f g : ℕ → ℕ) :
    pack base count f + pack base count g = pack base count (fun i => f i + g i) := by
  simp only [pack, Nat.add_mul, sum_add_distrib]

theorem pack_const (base count c : ℕ) (large : 2 ≤ base) :
    pack base count (fun _ => c) = c * ((base^count-1)/(base-1)) := by
  simp only [pack, ← mul_sum, Nat.geomSum_eq large]

theorem pack_lt_pow {base count : ℕ} (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < base) :
    pack base count f < base^count := by
  induction count generalizing f with
  | zero => simp [pack]
  | succ count ih =>
    rw [pack_succ]
    let rest := pack base count (fun i => f (i+1))
    have tail : rest < base^count := ih _ (fun i hi => bound _ (by omega))
    have head : f 0 < base := bound 0 (by omega)
    change f 0 + base * rest < base^(count+1)
    calc
      _ < base + base*rest := Nat.add_lt_add_right head _
      _ = base*(rest+1) := by ring
      _ ≤ base*base^count := Nat.mul_le_mul_left _ (by omega)
      _ = base^(count+1) := (pow_succ' base count).symm

theorem pack_bit_in_lane (width count : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) {i bit : ℕ} (hi : i < count) (hb : bit < width) :
    (pack (2^width) count f).testBit (width*i+bit) = (f i).testBit bit := by
  let word := pack (2^width) count f
  calc
    word.testBit (width*i+bit) = (word / 2^(width*i)).testBit bit := by
      simpa only [Nat.add_comm] using (Nat.testBit_div_two_pow (n := width*i) word bit).symm
    _ = ((word / (2^width)^i)%2^width).testBit bit := by
      rw [Nat.pow_mul, Nat.testBit_mod_two_pow]
      simp [hb]
    _ = (f i).testBit bit := by
      rw [show word / (2^width)^i % 2^width = f i from digit_pack f (by positivity) bound hi]

theorem pack_testBit (width count : ℕ) (f : ℕ → ℕ)
    (widthPos : 0 < width) (bound : ∀ i < count, f i < 2^width) (j : ℕ) :
    (pack (2^width) count f).testBit j =
      if j/width<count then (f (j/width)).testBit (j%width) else false := by
  have address : width*(j/width)+j%width = j := by
    simpa [Nat.add_comm] using Nat.mod_add_div j width
  by_cases inside : j/width < count
  · rw [if_pos inside]
    calc
      _ = (pack (2^width) count f).testBit (width*(j/width)+j%width) :=
        congrArg (fun b => (pack (2^width) count f).testBit b) address.symm
      _ = _ := pack_bit_in_lane width count f bound inside (Nat.mod_lt _ widthPos)
  · rw [if_neg inside]
    have pos : width*count ≤ j := (Nat.mul_le_mul_left width (Nat.le_of_not_gt inside)).trans
      (by omega)
    apply Nat.testBit_lt_two_pow
    calc
      pack (2^width) count f < (2^width)^count := pack_lt_pow _ bound
      _ = 2^(width*count) := Nat.pow_mul 2 width count |>.symm
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pos

def repeated (width count c : ℕ) : ℕ :=
  c * ((2^((width+1)*count)-1)/(2^(width+1)-1))

theorem repeated_eq_pack (width count c : ℕ) :
    repeated width count c = pack (2^(width+1)) count (fun _ => c) := by
  unfold repeated
  rw [pack_const, Nat.pow_mul]
  exact Nat.one_lt_two_pow (by omega)

def thresholdBits (word padding guards : ℕ) : ℕ :=
  (word+padding) &&& guards

theorem thresholdBits_eq_of_padded (width count level : ℕ) (f : ℕ → ℕ)
    (padded : ∀ i < count, f i + (2^width-level) < 2^(width+1)) (levelBound : level ≤ 2^width) :
    thresholdBits (pack (2^(width+1)) count f)
      (repeated width count (2^width-level)) (repeated width count (2^width)) =
        pack (2^(width+1)) count (fun i => if level ≤ f i then 2^width else 0) := by
  have highSmall : 2^width < 2^(width+1) := by
    have p : 0 < 2^width := by positivity
    rw [pow_succ]
    omega
  have indicators (i : ℕ) (_ : i < count) :
      (if level≤f i then 2^width else 0) < 2^(width+1) := by
    split <;> omega
  rw [thresholdBits, repeated_eq_pack, repeated_eq_pack, pack_add]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,
    pack_testBit _ _ _ (by omega) padded j,
    pack_testBit _ _ _ (by omega) (fun _ _ => highSmall) j,
    pack_testBit _ _ _ (by omega) indicators j]
  by_cases inside : j/(width+1) < count
  · simp only [if_pos inside]
    by_cases high : j%(width+1) = width
    · rw [high, Nat.testBit_two_pow_self, Bool.and_true]
      by_cases marked : level ≤ f (j/(width+1))
      · rw [if_pos marked, Nat.testBit_two_pow_self]
        exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (padded _ inside)
      · rw [if_neg marked, Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow (by omega)
    · have hg : (2^width).testBit (j%(width+1)) = false :=
        Nat.testBit_two_pow_of_ne (Ne.symm high)
      by_cases marked : level ≤ f (j/(width+1)) <;> simp [hg,marked]
  · simp [inside]

theorem pack_append (base a b : ℕ) (f : ℕ → ℕ) :
    pack base (a+b) f = pack base a f + base^a*pack base b (fun i => f (a+i)) := by
  unfold pack
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

theorem pack_slice {base count offset width : ℕ} (f : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ i < count, f i < base) (within : offset+width ≤ count) :
    pack base count f / base^offset % base^width =
      pack base width (fun i => f (offset+i)) := by
  let tail := pack base (count-offset) (fun i => f (offset+i))
  have decomp : pack base count f = pack base offset f + base^offset*tail := by
    rw [← pack_append, Nat.add_sub_of_le (by omega)]
  have first : pack base offset f < base^offset := pack_lt_pow f (fun i hi => bound i (by omega))
  have quote : pack base count f / base^offset = tail := by
    rw [decomp, Nat.add_mul_div_left _ _ (pow_pos positive _), Nat.div_eq_of_lt first, zero_add]
  rw [quote]
  let slice := pack base width (fun i => f (offset+i))
  have sliceSmall : slice < base^width := pack_lt_pow _ (fun i hi => bound _ (by omega))
  have tailSplit : tail = slice + base^width*pack base (count-offset-width) (fun i => f (offset+(width+i))) := by
    dsimp only [tail,slice]
    rw [← pack_append, Nat.add_sub_of_le (by omega)]
  rw [tailSplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sliceSmall]

theorem threshold_full_iff_of_padded (width count level : ℕ) (f : ℕ → ℕ)
    (padded : ∀ i < count, f i + (2^width-level) < 2^(width+1)) (levelBound : level ≤ 2^width) :
    thresholdBits (pack (2^(width+1)) count f)
      (repeated width count (2^width-level)) (repeated width count (2^width)) =
        repeated width count (2^width) ↔
      ∀ i < count, level ≤ f i := by
  rw [thresholdBits_eq_of_padded _ _ _ _ padded levelBound, repeated_eq_pack]
  constructor
  · intro checked i hi
    have h := congrArg (fun n : ℕ => n / (2^(width+1))^i % 2^(width+1)) checked
    have positive : 0 < (2:ℕ)^(width+1) := by positivity
    have highSmall : 2^width < 2^(width+1) := by
      have p : 0 < 2^width := by positivity
      rw [pow_succ]
      omega
    have checkSmall (j : ℕ) (_ : j < count) :
        (if level ≤ f j then 2^width else 0) < 2^(width+1) := by
      split <;> omega
    rw [digit_pack _ positive checkSmall hi,
      digit_pack (fun _ => 2^width) positive (fun _ _ => highSmall) hi] at h
    by_contra bad
    rw [if_neg bad] at h
    exact (pow_ne_zero width (by decide : (2:ℕ) ≠ 0)) h.symm
  · intro h
    unfold pack
    apply sum_congr rfl
    intro i hi
    simp only [if_pos (h i (Finset.mem_range.mp hi))]

theorem representation_lower_window_padded {width start m n cap offset count level : ℕ}
    (capSmall : cap+(2^width-level) < 2^(width+1)) (levelSmall : level ≤ 2^width)
    (within : offset+count ≤ m+n)
    (checked :
      thresholdBits
        ((pack (2^(width+1)) m (fun i => squarefreeDigit (start+i)) *
            pack (2^(width+1)) n (truncatedSquareDigit cap)) /
          (2^(width+1))^offset % (2^(width+1))^count)
        (repeated width count (2^width-level)) (repeated width count (2^width)) =
          repeated width count (2^width)) :
    ∀ i < count, level ≤ representationCount (start+offset+i) := by
  let coefficients := convolution m n (fun i => squarefreeDigit (start+i)) (truncatedSquareDigit cap)
  have padded (i : ℕ) : coefficients i + (2^width-level) < 2^(width+1) :=
    (Nat.add_le_add_right (convolution_truncated_bound start m n cap i) _).trans_lt capSmall
  have wider (i : ℕ) (_ : i < m+n) : coefficients i < 2^(width+1) := by
    have := padded i
    omega
  have product :
      pack (2^(width+1)) m (fun i => squarefreeDigit (start+i)) *
        pack (2^(width+1)) n (truncatedSquareDigit cap) =
          pack (2^(width+1)) (m+n) coefficients := pack_mul _ _ _ _ _
  rw [product, pack_slice coefficients (by positivity) wider within] at checked
  have good := (threshold_full_iff_of_padded width count level (fun i => coefficients (offset+i))
    (fun i _ => padded (offset+i)) levelSmall).mp checked
  intro i hi
  exact (good i hi).trans (by
    simpa only [Nat.add_assoc] using convolution_truncated_le start m n cap (offset+i))

theorem pack_truncated_squares (base cap count : ℕ) (fits : cap^2 < count) :
    pack base count (truncatedSquareDigit cap) =
      ∑ k ∈ Icc 1 cap, base^(k^2) := by
  unfold pack
  simp only [truncatedSquareDigit, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_bij' (fun i _ => i.sqrt) (fun k _ => k^2) ?forward ?backward ?left ?right ?value
  case forward =>
    intro i hi
    have hm := (mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr ⟨Nat.sqrt_pos.mpr hm.1,hm.2.2⟩
  case backward =>
    intro k hk
    have hm := Finset.mem_Icc.mp hk
    refine mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩
    · exact (Nat.pow_le_pow_left hm.2 2).trans_lt fits
    · have positive : 0 < k := by omega
      exact ⟨pow_pos positive 2, by simp [Nat.sqrt_eq'], by simpa [Nat.sqrt_eq'] using hm.2⟩
  case left =>
    intro i hi
    exact (mem_filter.mp hi).2.2.1
  case right =>
    intro k _
    exact Nat.sqrt_eq' k
  case value =>
    intro i hi
    have eq := (mem_filter.mp hi).2.2.1
    simp only [eq]

end OMA.PackedConvolution

namespace OMA.PackedConvolution

open Finset

/-- Every radix place has residue one modulo one less than the radix. -/
theorem pack_mod_pred {base count : ℕ} (f : ℕ → ℕ) (hp : 0 < base) :
    pack base count f % (base-1) = (∑ i ∈ range count, f i) % (base-1) := by
  have residue (a b : ℕ) : (a + base*b) % (base-1) = (a+b) % (base-1) := by
    have split : base*b = b+(base-1)*b := by
      calc
        base*b = ((base-1)+1)*b := congrArg (fun t => t*b) (by omega)
        _ = _ := by ring
    rw [split, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  induction count generalizing f with
  | zero => simp [pack]
  | succ count ih =>
    rw [pack_succ, residue, sum_range_succ']
    calc
      _ = (f 0 % (base-1) + pack base count (fun i => f (i+1)) % (base-1)) % (base-1) :=
        Nat.add_mod _ _ _
      _ = _ := by rw [ih, ← Nat.add_mod, add_comm (f 0)]

theorem level_cardinality {base mask count : ℕ} (f : ℕ → ℕ)
    (hp : 0 < base) (hdigits : ∀ i < count, f i ≤ 1) (hcount : count < base-1)
    (hpack : mask = pack base count f) :
    ((range count).filter (fun i => f i = 1)).card = mask % (base-1) := by
  have hsum : (∑ i ∈ range count, f i) = ((range count).filter (fun i => f i = 1)).card := by
    calc
      _ = ∑ i ∈ range count, if f i = 1 then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        have h := hdigits i (mem_range.mp hi)
        split <;> omega
      _ = _ := by simp
  have hcard : ((range count).filter (fun i => f i = 1)).card < base-1 := by
    exact (card_filter_le _ _).trans_lt (by simpa using hcount)
  rw [hpack, pack_mod_pred f hp, hsum, Nat.mod_eq_of_lt hcard]

/-- A unit digit in a radix of size `2^lane` is detected at its first bit. -/
theorem lane_bit_eq_one {lane mask count i : ℕ} (f : ℕ → ℕ)
    (hlane : 0 < lane) (hdigits : ∀ j < count, f j ≤ 1) (hi : i < count)
    (hpack : mask = pack (2^lane) count f) : mask.testBit (lane*i) = true ↔ f i = 1 := by
  have hbase : 1 < (2 : ℕ)^lane := Nat.one_lt_two_pow (by omega)
  have hdiv : 2 ∣ (2 : ℕ)^lane := dvd_pow_self 2 (by omega)
  have hread : pack (2^lane) count f / (2^lane)^i % (2^lane) = f i :=
    digit_pack f (by omega) (fun j hj => (hdigits j hj).trans_lt hbase) hi
  rw [hpack, Nat.testBit_eq_decide_div_mod_eq, pow_mul, ← Nat.mod_mod_of_dvd _ hdiv,
    hread, Nat.mod_eq_of_lt (by have := hdigits i hi; omega), decide_eq_true_eq]

theorem maximal_index_of_bits {lane mask count endpoint : ℕ} (f : ℕ → ℕ)
    (hlane : 0 < lane) (hdigits : ∀ i < count, f i ≤ 1) (hend : endpoint < count)
    (hpack : mask = pack (2^lane) count f)
    (present : mask.testBit (lane*endpoint) = true)
    (after : mask >>> (lane*(endpoint+1)) = 0) :
    IsGreatest (((range count).filter (fun i => f i = 1)) : Set ℕ) endpoint := by
  constructor
  · exact mem_filter.mpr ⟨mem_range.mpr hend, (lane_bit_eq_one f hlane hdigits hend hpack).mp present⟩
  · intro i hi
    obtain ⟨hin, hval⟩ := mem_filter.mp hi
    by_contra! hgt
    have hle : lane*(endpoint+1) ≤ lane*i := Nat.mul_le_mul_left lane (by omega)
    let offset := lane*i-lane*(endpoint+1)
    have hz := congrArg (fun mask : ℕ => mask.testBit offset) after
    change (mask >>> (lane*(endpoint+1))).testBit offset = (0 : ℕ).testBit offset at hz
    rw [Nat.testBit_shiftRight, Nat.zero_testBit,
      show lane*(endpoint+1)+offset=lane*i by dsimp [offset]; omega] at hz
    have ht := (lane_bit_eq_one f hlane hdigits (mem_range.mp hin) hpack).mpr hval
    rw [hz] at ht
    contradiction

end OMA.PackedConvolution

namespace OMA.PackedConvolution

open Finset

private abbrev lowSize : ℕ := 187426
private abbrev lowBase : ℕ := 2^18
private abbrev lowHigh : ℕ := 2^17

def positiveLowLevel (coefficients ones level : ℕ) : ℕ :=
  let guard := (ones - 1) <<< 17
  let atLeast (j : ℕ) := (coefficients + (lowHigh-j)*ones) &&& guard
  (atLeast level ^^^ atLeast (level+1)) >>> 17

def lowFinset (level : ℕ) : Finset ℕ :=
  (Icc 1 187425).filter (fun n => representationCount n = level)

private def indicator (level i : ℕ) : ℕ :=
  if 0 < i ∧ representationCount i = level then 1 else 0

private theorem cutoff_root : (187425 : ℕ).sqrt ≤ 432 :=
  Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))

private theorem repr_small (i : ℕ) (hi : i < lowSize) : representationCount i ≤ 432 := by
  have hi' : i < 187425+1 := hi
  rw [← convolution_square_eq 187425 i (by omega)]
  exact (convolution_square_bound 187425 i).trans cutoff_root

private theorem coefficients_mod {base N cap squarefree squares : ℕ}
    (baseBound : N.sqrt < base) (capBound : N.sqrt ≤ cap) (fits : cap^2<N+1)
    (hsf : squarefree = pack base (N+1) squarefreeDigit)
    (hsq : squares = ∑ k ∈ Icc 1 cap, base^(k^2)) :
    squarefree*squares % base^(N+1) = pack base (N+1) representationCount := by
  have eq (i : ℕ) (hi : i < N+1) :
      truncatedSquareDigit cap i = squareDigit i := by
    have size := (Nat.sqrt_le_sqrt (by omega : i ≤ N)).trans capBound
    simp [truncatedSquareDigit, squareDigit, size]
  have hsq' : squares = pack base (N+1) squareDigit := by
    rw [hsq, ← pack_truncated_squares base cap (N+1) fits]
    unfold pack
    apply sum_congr rfl
    intro i hi
    rw [eq i (mem_range.mp hi)]
  rw [hsf, hsq', pack_mul]
  have subword := pack_slice (base := base) (count := (N+1)+(N+1))
    (offset := 0) (width := N+1) (convolution (N+1) (N+1) squarefreeDigit squareDigit)
    (by omega) (fun i _ => (convolution_square_bound N i).trans_lt baseBound) (by omega)
  simp only [pow_zero, Nat.div_one, zero_add] at subword
  rw [subword]
  unfold pack
  apply sum_congr rfl
  intro i hi
  change convolution (N+1) (N+1) squarefreeDigit squareDigit i * base^i = _
  have hi' := mem_range.mp hi
  rw [convolution_square_eq N i (by omega)]

theorem low_coefficients_mod {squarefree squares : ℕ}
    (hsf : squarefree = pack lowBase lowSize squarefreeDigit)
    (hsq : squares = ∑ k ∈ Icc 1 432, lowBase^(k^2)) :
    squarefree*squares % lowBase^lowSize = pack lowBase lowSize representationCount :=
  coefficients_mod (N := 187425) (cutoff_root.trans_lt (by decide))
    cutoff_root (by decide) hsf hsq

theorem low_coefficients_of_product {coefficients squarefree squares : ℕ}
    (product : coefficients = squarefree*squares)
    (hsf : squarefree = pack lowBase lowSize squarefreeDigit)
    (hsq : squares = ∑ k ∈ Icc 1 432, lowBase^(k^2)) :
    coefficients % lowBase^lowSize = pack lowBase lowSize representationCount := by
  rw [product]
  exact low_coefficients_mod hsf hsq

private theorem pack_remove_first (base n : ℕ) :
    pack base (n+1) (fun _ => 1) - 1 = pack base (n+1) (fun i => if 0 < i then 1 else 0) := by
  simp only [pack_succ, Nat.lt_irrefl, if_false, Nat.zero_add, Nat.zero_lt_succ,
    if_true, Nat.add_sub_cancel_left]

private theorem repeated_remove_first (w n : ℕ) :
    repeated w (n+1) 1 - 1 = pack (2^(w+1)) (n+1) (fun i => if 0 < i then 1 else 0) := by
  rw [repeated_eq_pack]
  exact pack_remove_first _ _

private theorem positive_repeated_remove_first (w n : ℕ) (positive : 0<n) :
    repeated w n 1 - 1 = pack (2^(w+1)) n (fun i => if 0 < i then 1 else 0) := by
  cases n with
  | zero => omega
  | succ n => exact repeated_remove_first w n

private theorem low_ones_sub {ones : ℕ} (ho : ones = repeated 17 lowSize 1) :
    ones - 1 = pack lowBase lowSize (fun i => if 0 < i then 1 else 0) := by
  rw [ho]
  exact positive_repeated_remove_first 17 lowSize (by decide)

private theorem bit_one (i : ℕ) : (1 : ℕ).testBit i = decide (i=0) := by
  change (2^0 : ℕ).testBit i = _
  rw [Nat.testBit_two_pow]
  by_cases h : i=0
  · subst i; rfl
  · have he : 0 ≠ i := Ne.symm h
    simp [h,he]

private theorem rank_threshold {coefficients ones level bit : ℕ}
    (hc : coefficients % lowBase^lowSize = pack lowBase lowSize representationCount)
    (ho : ones = repeated 17 lowSize 1)
    (hle : level ≤ lowHigh)
    (hit : bit/18 < lowSize ∧ 0 < bit/18 ∧ bit%18=0) :
    (coefficients + (lowHigh-level)*ones).testBit (17+bit) =
      decide (level ≤ representationCount (bit/18)) := by
  let pad := lowHigh-level
  have hlevel : level ≤ 131072 := hle
  have hp : pad*ones = pack lowBase lowSize (fun _ => pad) := by
    rw [ho, repeated_eq_pack]
    change pad * pack lowBase lowSize (fun _ => 1) = pack lowBase lowSize (fun _ => pad)
    simp only [pack_const _ _ _ (by decide : 2 ≤ lowBase), Nat.one_mul]
  have hb (i : ℕ) (hi : i < lowSize) : representationCount i+pad < lowBase := by
    have h := repr_small i hi
    change representationCount i + (131072-level) < 262144
    omega
  have padBound (i : ℕ) (hi : i < lowSize) : pad < lowBase :=
    (Nat.le_add_left pad (representationCount i)).trans_lt (hb i hi)
  have sum : (coefficients+pad*ones) % lowBase^lowSize =
      pack lowBase lowSize (fun i => representationCount i+pad) := by
    rw [Nat.add_mod, hc, hp, Nat.mod_eq_of_lt (pack_lt_pow _ padBound),
      pack_add, Nat.mod_eq_of_lt (pack_lt_pow _ hb)]
  have bitSmall : 17+bit < 18*lowSize := by omega
  have bitAddress : 17+bit = 18*(bit/18)+17 := by omega
  have eq := congrArg (fun w : ℕ => w.testBit (17+bit)) sum
  change ((coefficients+pad*ones) % (2^18)^lowSize).testBit (17+bit) =
    (pack (2^18) lowSize (fun i => representationCount i+pad)).testBit (17+bit) at eq
  rw [← Nat.pow_mul, Nat.testBit_mod_two_pow] at eq
  simp only [bitSmall, decide_true, Bool.true_and] at eq
  change (coefficients+pad*ones).testBit (17+bit) = _
  calc
    _ = (pack lowBase lowSize (fun i => representationCount i+pad)).testBit (17+bit) := eq
    _ = (representationCount (bit/18)+pad).testBit 17 := by
      conv_lhs => rw [bitAddress]
      exact pack_bit_in_lane 18 lowSize _ hb hit.1 (by decide)
    _ = _ := by
      by_cases h : level ≤ representationCount (bit/18)
      · simp only [h, decide_true]
        refine Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ?_ (hb _ hit.1)
        change 131072 ≤ representationCount (bit/18)+(131072-level)
        omega
      · simp only [h, decide_false]
        apply Nat.testBit_lt_two_pow
        change representationCount (bit/18)+(131072-level) < 131072
        omega

private theorem low_level_pack {coefficients ones level : ℕ}
    (hc : coefficients % lowBase^lowSize = pack lowBase lowSize representationCount)
    (ho : ones = repeated 17 lowSize 1) (hle : level ≤ 100) :
    positiveLowLevel coefficients ones level = pack lowBase lowSize (indicator level) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  change (positiveLowLevel coefficients ones level).testBit bit =
    (pack (2^18) lowSize (indicator level)).testBit bit
  unfold positiveLowLevel
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
  have h19 : 17 ≤ 17+bit := by omega
  simp only [h19, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
  have guard :
      (ones-1).testBit bit =
      decide (bit/18 < lowSize ∧ 0 < bit/18 ∧ bit%18=0) := by
    rw [low_ones_sub ho, pack_testBit 18 lowSize (fun i => if 0 < i then 1 else 0)
      (by decide) (fun i _ => by split <;> decide)]
    by_cases i : bit/18 < lowSize <;> by_cases p : 0 < bit/18 <;>
      simp only [i,p,if_true,if_false, true_and, false_and, Nat.zero_testBit, bit_one,decide_false]
  rw [guard, pack_testBit 18 lowSize (indicator level) (by decide)
    (fun i _ => by unfold indicator; split <;> decide)]
  by_cases hit : bit/18 < lowSize ∧ 0 < bit/18 ∧ bit%18=0
  · have h1' : level ≤ lowHigh := by change level ≤ 131072; omega
    have h2' : level+1 ≤ lowHigh := by change level+1 ≤ 131072; omega
    rw [rank_threshold hc ho h1' hit, rank_threshold hc ho h2' hit]
    rw [if_pos hit.1]
    simp only [hit]
    by_cases eq : representationCount (bit/18) = level
    · have he : 0 < bit/18 ∧ representationCount (bit/18) = level := ⟨hit.2.1,eq⟩
      rw [indicator, if_pos he, bit_one]
      simp [eq]
    · have he : ¬(0 < bit/18 ∧ representationCount (bit/18) = level) := fun h => eq h.2
      rw [indicator, if_neg he, Nat.zero_testBit]
      by_cases lt : representationCount (bit/18) < level
      · have h1 : ¬ level ≤ representationCount (bit/18) := by omega
        have h2 : ¬ level+1 ≤ representationCount (bit/18) := by omega
        simp [h1,h2]
      · have h1 : level ≤ representationCount (bit/18) := by omega
        have h2 : level+1 ≤ representationCount (bit/18) := by omega
        simp [h1,h2]
  · simp only [hit, decide_false, Bool.and_false, Bool.false_xor]
    by_cases inRange : bit/18 < lowSize
    · rw [if_pos inRange, indicator]
      by_cases inside : 0 < bit/18 ∧ representationCount (bit/18) = level
      · have outside : bit%18 ≠ 0 := by omega
        rw [if_pos inside, bit_one, decide_eq_false outside]
      · rw [if_neg inside, Nat.zero_testBit]
    · rw [if_neg inRange]

private theorem indicator_set (level : ℕ) :
    (range lowSize).filter (fun i => indicator level i = 1) = lowFinset level := by
  ext i
  simp only [mem_filter,mem_range,mem_Icc,lowFinset,indicator,ite_eq_left_iff,
    zero_ne_one,imp_false,not_not]
  change i < 187426 ∧ (0 < i ∧ representationCount i = level) ↔ _
  omega

theorem low_data_from_gates (coefficients ones : ℕ)
    (hc : coefficients % lowBase^lowSize = pack lowBase lowSize representationCount)
    (ho : ones = repeated 17 lowSize 1)
    (freq last : List ℕ) (hf : freq.length ≤ 101) (hl : last.length ≤ 101)
    (validLast : ∀ i : Fin last.length, last.get i < lowSize)
    (counts : (List.range 101).all (fun v =>
      positiveLowLevel coefficients ones v % (lowBase-1) == freq[v]!) = true)
    (endpoints : (List.range last.length).all (fun v =>
      let mask := positiveLowLevel coefficients ones v
      let endpoint := last[v]!
      mask.testBit (18*endpoint) && (mask >>> (18*(endpoint+1)) == 0)) = true)
    (zeros : positiveLowLevel coefficients ones 0 = (1 <<< 18) + (1 <<< (13*18)))
    (freqZero : freq[0]! = 2) :
    lowFinset 0 = {1,13} ∧
      (∀ i : Fin last.length, IsGreatest (lowFinset i.val : Set ℕ) (last.get i)) ∧
      (∀ i : Fin freq.length, (lowFinset i.val).card = freq.get i) := by
  have digits (l i : ℕ) (_ : i < lowSize) : indicator l i ≤ 1 := by
    unfold indicator
    split <;> decide
  have cardEq (j : ℕ) (hj : j < 101) :
      (lowFinset j).card = positiveLowLevel coefficients ones j % (lowBase-1) := by
    rw [← indicator_set]
    exact level_cardinality (indicator j) (by decide) (digits j) (by decide)
      (low_level_pack hc ho (by omega))
  have getCount (j : ℕ) (hj : j < 101) :
      positiveLowLevel coefficients ones j % (lowBase-1) = freq[j]! := by
    exact beq_iff_eq.mp (List.all_eq_true.mp counts j (List.mem_range.mpr hj))
  refine ⟨?_,?_,?_⟩
  · have card : (lowFinset 0).card = 2 := (cardEq 0 (by decide)).trans
      ((getCount 0 (by decide)).trans freqZero)
    have has (i : ℕ) (hi : i=1 ∨ i=13) : i ∈ lowFinset 0 := by
      have bound : i < lowSize := by change i < 187426; omega
      have tested : (positiveLowLevel coefficients ones 0).testBit (18*i) = true := by
        rw [zeros]
        rcases hi with rfl | rfl <;> decide +kernel
      have h := (lane_bit_eq_one (indicator 0) (by decide) (digits 0) bound
        (low_level_pack hc ho (by decide))).mp tested
      rw [← indicator_set]
      exact mem_filter.mpr ⟨mem_range.mpr bound,h⟩
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      exact has i (by simpa using hi)
    · rw [card]
      decide
  · intro i
    have h := List.all_eq_true.mp endpoints i.val (List.mem_range.mpr i.isLt)
    have e : last[i.val]! = last.get i := getElem!_pos last i.val i.isLt
    simp only [e, Bool.and_eq_true_iff, beq_iff_eq] at h
    rw [← indicator_set]
    exact maximal_index_of_bits (indicator i.val) (by decide) (digits i.val) (validLast i)
      (low_level_pack hc ho (by have := i.isLt; omega)) h.1 h.2
  · intro i
    exact (cardEq i.val (by have := i.isLt; omega)).trans
      ((getCount _ (by have := i.isLt; omega)).trans (getElem!_pos freq i.val i.isLt))

end OMA.PackedConvolution

namespace OMA.SquarefreeRepresentation

def primeRoster : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]

def repeatedBits (stride count : ℕ) : ℕ :=
  match count with
  | 0 => 0
  | 1 => 1
  | 2 => 1 + (1 <<< stride)
  | 3 => 1 + (1 <<< stride) + (1 <<< (2 * stride))
  | m + 4 => ((1 <<< (stride * (m + 4))) - 1) / ((1 <<< stride) - 1)

open Finset

theorem repeatedBits_eq_sum {stride : ℕ} (positive : 0 < stride) (count : ℕ) :
    repeatedBits stride count = ∑ i ∈ range count, 2^(stride*i) := by
  match count with
  | 0 => simp [repeatedBits]
  | 1 => simp [repeatedBits]
  | 2 => simp [repeatedBits, sum_range_succ, Nat.shiftLeft_eq]
  | 3 => simp [repeatedBits, sum_range_succ, Nat.shiftLeft_eq, Nat.mul_comm stride 2]
  | n + 4 =>
    have hb : 2 ≤ 2 ^ stride := Nat.one_lt_two_pow (Nat.ne_of_gt positive)
    simp only [repeatedBits, Nat.shiftLeft_eq, one_mul]
    rw [pow_mul, ← Nat.geomSum_eq hb]
    simp only [pow_mul]

private theorem geometric_lt {stride : ℕ} (positive : 0 < stride) (count : ℕ) :
    (∑ i ∈ range count, 2^(stride*i)) < 2^(stride*count) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    calc
      (∑ i ∈ range count, 2^(stride*i)) + 2^(stride*count) < 2^(stride*count)*2 := by omega
      _ ≤ 2^(stride*count)*2^stride := Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (Nat.ne_of_gt positive))

private theorem testBit_geometric {stride : ℕ} (positive : 0 < stride) (count index : ℕ) :
    (∑ i ∈ range count, 2^(stride*i)).testBit index = true ↔
      ∃ i < count, stride*i = index := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ, Nat.add_comm]
    rw [← Nat.mul_one (2^(stride*count)),
      Nat.testBit_two_pow_mul_add 1 (geometric_lt positive count)]
    by_cases before : index < stride*count
    · rw [if_pos before, ih]
      constructor
      · rintro ⟨i, hi, eq⟩
        exact ⟨i, by omega, eq⟩
      · rintro ⟨i, hi, eq⟩
        refine ⟨i, ?_, eq⟩
        by_contra! ge
        exact (Nat.not_lt_of_ge (eq ▸ Nat.mul_le_mul_left stride ge)) before
    · rw [if_neg before, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · intro diff
        exact ⟨count, Nat.lt_succ_self _, by omega⟩
      · rintro ⟨i, hi, eq⟩
        by_contra! diff
        have bound := Nat.mul_le_mul_left stride (show i ≤ count by omega)
        omega

theorem testBit_repeatedBits {stride : ℕ} (positive : 0 < stride) (count index : ℕ) :
    (repeatedBits stride count).testBit index = true ↔ ∃ i < count, stride*i = index := by
  rw [repeatedBits_eq_sum positive]
  exact testBit_geometric positive count index

def firstMultiple (start square : ℕ) : ℕ := (square - start % square) % square

def sieveBandStep (lane start last acc p : ℕ) : ℕ :=
  let square := p*p
  let offset := firstMultiple start square
  if offset ≤ last then
    let multiples := (repeatedBits (square * lane) ((last - offset)/square + 1)) <<< (lane * offset)
    acc ^^^ (acc &&& multiples)
  else acc

def squarefreeBand (lane start last : ℕ) : ℕ :=
  let all := repeatedBits lane (last + 1)
  primeRoster.foldl (sieveBandStep lane start last) (if start = 0 then all ^^^ 1 else all)

theorem firstMultiple_iff {square start i : ℕ} (positive : 0 < square) :
    square ∣ start+i ↔ ∃ q, i = firstMultiple start square + square*q := by
  have below : firstMultiple start square < square := Nat.mod_lt _ positive
  have startBelow := Nat.mod_lt start positive
  have divides : square ∣ start + firstMultiple start square := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    unfold firstMultiple
    by_cases z : start % square = 0
    · simp [z]
    · have offsetLt : square - start % square < square := by omega
      have total : start % square + (square - start % square) = square := by omega
      rw [Nat.mod_mod, Nat.mod_eq_of_lt offsetLt, total, Nat.mod_self]
  constructor
  · intro h
    have eq := Nat.ModEq.add_left_cancel' start
      ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr divides).symm)
    change i%square = firstMultiple start square % square at eq
    rw [Nat.mod_eq_of_lt below] at eq
    exact ⟨i/square, by simpa only [eq] using (Nat.mod_add_div i square).symm⟩
  · rintro ⟨q, eq⟩
    rw [eq, ← Nat.add_assoc]
    exact dvd_add divides (dvd_mul_right square q)

theorem sieveBandStep_true {lane start last acc p i : ℕ} (lanePos : 0 < lane)
    (pPos : 0 < p) (within : i ≤ last) :
    (sieveBandStep lane start last acc p).testBit (lane*i) = true ↔
      acc.testBit (lane*i) = true ∧ ¬p*p ∣ start+i := by
  let square := p*p
  let offset := firstMultiple start square
  have squarePos : 0 < square := Nat.mul_pos pPos pPos
  change (if offset ≤ last then
    acc ^^^ (acc &&& ((repeatedBits (square*lane) ((last-offset)/square+1)) <<< (lane*offset)))
    else acc).testBit (lane*i) = true ↔
      acc.testBit (lane*i) = true ∧ ¬square ∣ start+i
  by_cases enters : offset ≤ last
  · rw [if_pos enters, Nat.testBit_xor, Nat.testBit_and]
    have repeated :
        ((repeatedBits (square*lane) ((last-offset)/square+1)) <<< (lane*offset)).testBit (lane*i) = true ↔
        square ∣ start+i := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, firstMultiple_iff squarePos,
        testBit_repeatedBits (Nat.mul_pos squarePos lanePos)]
      constructor
      · rintro ⟨ordered, q, _, equation⟩
        have iGe : offset ≤ i := Nat.le_of_mul_le_mul_left ordered lanePos
        have same : lane*(i-offset) = (square*lane)*q := by
          rw [Nat.mul_sub_left_distrib, ← equation]
        have after : i-offset = square*q := Nat.eq_of_mul_eq_mul_left lanePos (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using same)
        exact ⟨q, by omega⟩
      · rintro ⟨q, equation⟩
        have iGe : offset ≤ i := by omega
        have after : i-offset = square*q := by omega
        refine ⟨Nat.mul_le_mul_left lane iGe, q, ?_, ?_⟩
        · have subMono : i-offset ≤ last-offset := Nat.sub_le_sub_right within offset
          rw [after] at subMono
          have : q ≤ (last-offset)/square := (Nat.le_div_iff_mul_le squarePos).2 (by
            simpa only [Nat.mul_comm] using subMono)
          omega
        · rw [← Nat.mul_sub_left_distrib, after]
          ac_rfl
    cases a : acc.testBit (lane*i) <;>
      cases b : (((repeatedBits (square*lane) ((last-offset)/square+1)) <<< (lane*offset)).testBit (lane*i)) <;>
      simp_all
  · rw [if_neg enters]
    have clean : ¬square ∣ start+i := by
      rintro h
      obtain ⟨q, eq⟩ := (firstMultiple_iff squarePos).1 h
      change i = offset + square*q at eq
      omega
    simp [clean]

theorem sieveBandFold_true {lane start last i : ℕ} (lanePos : 0 < lane)
    (within : i ≤ last) (ps : List ℕ) (positives : ∀ p ∈ ps, 0 < p) (acc : ℕ) :
    (ps.foldl (sieveBandStep lane start last) acc).testBit (lane*i) = true ↔
      acc.testBit (lane*i) = true ∧ ∀ p ∈ ps, ¬p*p ∣ start+i := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih (fun q hq => positives q (List.mem_cons_of_mem _ hq)),
      sieveBandStep_true lanePos (positives p (List.mem_cons_self ..)) within, and_assoc]

def sparseMask (indices : List ℕ) : ℕ :=
  indices.foldl (fun acc j => acc ||| (1 <<< j)) 0

private theorem sparseFold_true (indices : List ℕ) (acc index : ℕ) :
    (indices.foldl (fun n j => n ||| (1 <<< j)) acc).testBit index = true ↔
      acc.testBit index = true ∨ index ∈ indices := by
  induction indices generalizing acc with
  | nil => simp
  | cons i indices ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
    simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    constructor <;> aesop

theorem sparseMask_true (indices : List ℕ) (index : ℕ) :
    (sparseMask indices).testBit index = true ↔ index ∈ indices := by
  simp [sparseMask, sparseFold_true]

private def rosterWord : ℕ := 0x8820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
private def divisorWord : ℕ := 0x20c21c25c20c27c20020c20021420c20022c20c21424c20c20020020c20027420c21c21420c25c2bc20c21421c20c2ac20020c23427c20c2d421420c20020020c21422c20c20023420c27421c20c24c21420c22c20020c21420020c20024420c21c29420c20021420c20021c20c2142ac20c20022c20c24420020c20021420c21c23420c21420020c20021c20c25c20020c27c21420c20020020c2142a420c21c27420c24c22c20c23421420c20020020c21420020c22c20020c20023420c21c21420c24420020c21421c20c27420020c29425c20c20021420c2a420020c21420020c23420020c22c21c20c20021420c2ac20020c21423420c24c2bc20c21c20020c20021420c20021c20c21420020c24420020c20024c20c22c21420c21c20020c21427420c2d421c20c20020020c20021420c20020020c21422c20c21c20020c2bc24420c20021420c22c27c20c21420020c2002a420c23420020c21c21420c20020020c21421c20c20022c20c20020020c20021420c29420020c21420020c20020020c20021c20c20021420c20024420c21420020c20020020c21c22c20c20021420c24c21c20c21420020c22c29420c2ac20020c20021420c21c20020c21424c20c25c21c20c20020020c23421420c27420020c21427c20c21c24420c22c23420c20021420c20020020c21420020c2002ac20c24420020c21c21420c20022c20c21421c20c23425c20c2002a420c22c21420c2bc24c20c21423420c29420020c20021c20c20021420c25c20020c21422c20c27c20020c21c20020c20021420c22c21c20c21420020c2a420020c24c20020c27421420c21c20020c21420020c20021c20c20020020c20021420c20025c20c21424420c21c20020c23420020c20021420c20020020c21420020c24423420c25c22c20c21c21420c20020020c21421c20c22c20020c20027420c20021420c2002ac20c21420020c20020020c27c21c20c29421420c20023420c21420020c20020020c21c25c20c24421420c20021c20c21420020c2bc20020c20027c20c23421420c21c22c20c21429420c20021c20c2a423420c22c21420c20024420c21420020c21c24c20c20020020c20021420c20020020c21422c20c23427420c20020020c21c21420c22c20020c21421c20c20020020c20020020c27c21420c24c20020c21420020c27422c20c20021c20c25c21420c23420020c21424c20c20020020c21c2ac20c20021420c20021c20c21420020c20020020c20022c20c20021420c21c20020c21420020c22c21c20c23429420c24c21420c20020020c21427420c21c23420c20020020c2a421420c24424c20c21420020c25c20020c22c20020c21c21420c27c20020c21421c20c20020020c20020020c20021420c20022c20c21424420c2ac20020c24c21c20c22c21420c20027c20c21420020c24425c20c21c20020c23421420c20021c20c21422c20c20020020c20023420c20021420c21c27420c2142a420c20021c20c20024420c20021420c20029420c21420020c21c22c20c20020020c24421420c27420020c21423420c20020020c20024c20c21c21420c2a425c20c21421c20c20020020c20022c20c20021420c23424420c21427c20c22c20020c25c21c20c20021420c20020020c21420020c20020020c21c20020c20021420c29421c20c21420020c20024c20c22c20020c20021420c21c20020c21420020c20021c20c20025c20c27421420c20022c20c21420020c21c29420c24420020c22c21420c24c20020c21420020c20020020c20020020c21c21420c20023420c21421c20c20027c20c20020020c20021420c22c20020c21420020c20020020c20021c20c23421420c24420020c21425c20c20022c20c21c23420c24c21420c20021c20c21420020c29420020c27420020c25c21420c21c24c20c21424420c23421c20c27c22c20c20021420c20020020c21423420c21c20020c20020020c20021420c20020020c21420020c20020020c24c27c20c21c21420c23420020c21421c20c20027420c22c24420c20021420c20020020c21420020c25c20020c20021c20c24421420c20022c20c21420020c27420020c21c20020c22c21420c20021c20c21420020c24c23420c20020020c27c21420c21c24420c21422c20c20021c20c20024c20c20021420c22c20020c21420020c21c20020c20020020c20021420c25c23420c21427420c20022c20c20020020c21c21420c20020020c21421c20c20024420c20020020c23421420c20020020c21420020c20024c20c24421c20c20021420c20025c20c21420020c22c20020c21c20020c20021420c27c21c20c21420020c23420020c25c20020c20021420c21c20020c21423420c20021c20c22c20020c20021420c24427420c21424c20c21c20020c20020020c20021420c23422c20c21420020c20020020c20025c20c21c21420c27420020c21421c20c20020020c20020020c24c21420c20020020c21422c20c24420020c23421c20c20021420c22c24c20c21420020c20023420c21c20020c20021420c20021c20c21420020c20022c20c20024420c20021420c21c20020c21425c20c20021c20c24c20020c24421420c20023420c21420020c21c20020c20022c20c25c21420c20020020c21420020c22c20020c20020020c21c21420c20024420c21421c20c20020020c20023420c20021420c20020020c21420020c24c20020c22c21c20c20021420c20020020c21420020c23420020c21c24c20c20021420c20021c20c21423420c25c24420c20020020c22c21420c21c20020c21420020c20021c20c24420020c20021420c23420020c21422c20c21c20020c20020020c20021420c22c20020c21420020c20024c20c20020020c21c21420c20020020c21421c20c20022c20c23420020c20021420c24420020c21420020c20023420c20021c20c20021420c24c20020c21420020c20020020c21c22c20c20021420c20021c20c21424420c22c20020c20020020c20021420c21c23420c21420020c24421c20c20020020c20021420c20020020c21420020c21c20020c22c20020c23421420c20020020c21420020c20020020c20023420c21c21420c20022c20c21421c20c20020020c20020020c22c21420c20020020c21420020c23420020c20021c20c20021420c20020020c21422c20c20020020c21c20020c20021420c22c21c20c21420020c20020020c20020020c20021420c21c20020c21420020c20021c20c20020020c20021420c20020020c21420020c21c20020c20020020c20021420c20020020c21420020c20020020c20020020c2002002000000
private def divisorDigit (p : ℕ) : ℕ := (divisorWord >>> (6*p)) % 64

private theorem rosterWord_eq : sparseMask primeRoster = rosterWord := by decide +kernel

private def rosterCondition (p : ℕ) : Bool :=
  decide (p < 2) || (rosterWord.testBit p ||
    (decide (2 ≤ divisorDigit p) && decide (divisorDigit p < p) && decide (p % divisorDigit p = 0)))

private theorem rosterGate : (List.range 3203).all rosterCondition = true := by decide +kernel

private theorem rosterLowerGate : primeRoster.all (fun p => 2 ≤ p) = true := by decide +kernel

theorem roster_contains {p : ℕ} (prime : Nat.Prime p) (bound : p < 3203) : p ∈ primeRoster := by
  have gate := List.all_eq_true.mp rosterGate p (List.mem_range.mpr bound)
  simp only [rosterCondition, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at gate
  rcases gate with smaller | present | ⟨⟨nontrivial, proper⟩, divides⟩
  · exact (Nat.not_lt_of_ge prime.two_le smaller).elim
  · rw [← rosterWord_eq] at present
    exact (sparseMask_true primeRoster p).1 present
  · rcases (Nat.dvd_prime prime).1 ((Nat.dvd_iff_mod_eq_zero).2 divides) with one | same
    · omega
    · omega

theorem roster_lower {p : ℕ} (member : p ∈ primeRoster) : 2 ≤ p :=
  of_decide_eq_true (List.all_eq_true.mp rosterLowerGate p member)

theorem sieveBandFold_nonzero_bit {lane start last index : ℕ} (ps : List ℕ) (acc : ℕ) :
    (ps.foldl (sieveBandStep lane start last) acc).testBit index = true →
      acc.testBit index = true := by
  induction ps generalizing acc with
  | nil => exact id
  | cons p ps ih =>
    rw [List.foldl_cons]
    intro h
    replace h := ih _ h
    by_cases small : firstMultiple start (p*p) ≤ last
    · simp only [sieveBandStep, if_pos small, Nat.testBit_xor, Nat.testBit_and] at h
      cases hb : acc.testBit index <;> simp_all
    · simpa only [sieveBandStep, if_neg small] using h

private theorem initial_true {lane start last index : ℕ} (width : 0 < lane) :
    (if start = 0 then repeatedBits lane (last+1) ^^^ 1 else repeatedBits lane (last+1)).testBit
        index = true ↔ ∃ i ≤ last, 0 < start+i ∧ lane*i = index := by
  by_cases zero : start = 0
  · subst start
    rw [if_pos (rfl : (0 : ℕ) = 0), Nat.testBit_xor]
    simp only [Nat.zero_add]
    by_cases low : index = 0
    · subst index
      have b : (repeatedBits lane (last+1)).testBit 0 = true :=
        (testBit_repeatedBits width _ _).2 ⟨0,by omega,by simp⟩
      rw [b, Nat.testBit_one_zero]
      change false = true ↔ ∃ i ≤ last, 0 < i ∧ lane*i = 0
      constructor
      · intro impossible
        contradiction
      · rintro ⟨i, _, hi, eq⟩
        exact ((Nat.ne_of_gt (Nat.mul_pos width hi)) eq).elim
    · have b : (1 : ℕ).testBit index = false := by
        cases h : (1 : ℕ).testBit index <;> simp_all [Nat.testBit_one_eq_true_iff_self_eq_zero]
      simp only [b, Bool.xor_false, testBit_repeatedBits width]
      constructor
      · rintro ⟨i, bound, eq⟩
        have hi : 0 < i := by
          by_contra! hn
          have : i = 0 := by omega
          exact low (by simpa [this] using eq.symm)
        exact ⟨i,by omega,hi,eq⟩
      · rintro ⟨i, bound, _, eq⟩
        exact ⟨i,by omega,eq⟩
  · simp only [if_neg zero, testBit_repeatedBits width]
    constructor
    · rintro ⟨i, bound, eq⟩
      exact ⟨i,by omega,by omega,eq⟩
    · rintro ⟨i, bound, _, eq⟩
      exact ⟨i,by omega,eq⟩

theorem squarefreeBand_true {lane start last i : ℕ} (width : 0 < lane)
    (absoluteBound : start+last ≤ 10252804) (within : i ≤ last) :
    (squarefreeBand lane start last).testBit (lane*i) = true ↔ Squarefree (start+i) := by
  unfold squarefreeBand
  rw [sieveBandFold_true width within _ (fun _ hm => lt_of_lt_of_le Nat.zero_lt_two (roster_lower hm))]
  rw [initial_true width]
  have localPos :
      (∃ j ≤ last, 0 < start+j ∧ lane*j = lane*i) ↔ 0 < start+i := by
    constructor
    · rintro ⟨j, _, positive, equal⟩
      simpa only [Nat.eq_of_mul_eq_mul_left width equal] using positive
    · intro positive
      exact ⟨i, within, positive, rfl⟩
  rw [localPos]
  constructor
  · rintro ⟨positive, hs⟩
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p prime divides
    have pBound : p < 3203 := by
      by_contra! h
      have huge := Nat.mul_le_mul h h
      have small := Nat.le_of_dvd positive divides
      omega
    exact hs p (roster_contains prime pBound) divides
  · intro sf
    refine ⟨Nat.pos_of_ne_zero sf.ne_zero, ?_⟩
    intro p inRoster divides
    have unit : IsUnit p := sf p divides
    have e : p = 1 := Nat.isUnit_iff.mp unit
    have h := roster_lower inRoster
    omega

theorem squarefreeBand_support {lane start last index : ℕ} (width : 0 < lane) :
    (squarefreeBand lane start last).testBit index = true →
      ∃ i ≤ last, 0 < start+i ∧ lane*i = index := by
  intro h
  exact (initial_true width).1 (sieveBandFold_nonzero_bit primeRoster _ h)

open OMA.PackedConvolution

theorem squarefreeBand_pack {lane start last : ℕ} (width : 0 < lane)
    (absoluteBound : start+last ≤ 10252804) :
    squarefreeBand lane start last =
      pack (2^lane) (last+1) (fun i => squarefreeDigit (start+i)) := by
  have large : 1 < 2^lane := Nat.one_lt_two_pow width.ne'
  have bound (i : ℕ) (_ : i < last+1) : squarefreeDigit (start+i) < 2^lane := by
    unfold squarefreeDigit
    split <;> omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [pack_testBit lane (last+1) _ width bound]
  have address : j%lane+lane*(j/lane)=j := Nat.mod_add_div j lane
  have forced (present : (squarefreeBand lane start last).testBit j = true) :
      j/lane < last+1 ∧ j%lane = 0 := by
    obtain ⟨i, hi, _, maskIndex⟩ := squarefreeBand_support width present
    rw [← maskIndex, Nat.mul_div_cancel_left _ width, Nat.mul_mod_right]
    exact ⟨by omega,rfl⟩
  by_cases inside : j/lane < last+1
  · rw [if_pos inside]
    by_cases aligned : j%lane = 0
    · rw [aligned]
      have physical : lane*(j/lane)=j := by simpa [aligned] using address
      have coord := squarefreeBand_true width absoluteBound (show j/lane ≤ last by omega)
      rw [physical] at coord
      apply Bool.eq_iff_iff.mpr
      rw [coord]
      by_cases sf : Squarefree (start+j/lane) <;> simp [squarefreeDigit, sf]
    · have none : (squarefreeBand lane start last).testBit j = false := by
        cases h : (squarefreeBand lane start last).testBit j
        · rfl
        · exact (aligned (forced h).2).elim
      rw [none]
      unfold squarefreeDigit
      split
      · cases h : (1:ℕ).testBit (j%lane)
        · rfl
        · exact (aligned (Nat.testBit_one_eq_true_iff_self_eq_zero.1 h)).elim
      · simp
  · rw [if_neg inside]
    cases h : (squarefreeBand lane start last).testBit j
    · rfl
    · exact (inside (forced h).1).elim

end OMA.SquarefreeRepresentation

namespace OMA.PackedConvolution

open Finset

private theorem pack_bitwise (width count : ℕ) (op : Bool → Bool → Bool)
    (opZero : op false false = false) (f g : ℕ → ℕ) (positive : 0 < width)
    (hf : ∀ i < count, f i < 2^width) (hg : ∀ i < count, g i < 2^width) :
    Nat.bitwise op (pack (2^width) count f) (pack (2^width) count g) =
      pack (2^width) count (fun i => Nat.bitwise op (f i) (g i)) := by
  have hfg : ∀ i < count, Nat.bitwise op (f i) (g i) < 2^width :=
    fun i hi => Nat.bitwise_lt_two_pow (hf i hi) (hg i hi)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_bitwise opZero, pack_testBit _ _ _ positive hf,
    pack_testBit _ _ _ positive hg, pack_testBit _ _ _ positive hfg]
  by_cases h : j/width < count
  · simp [h,Nat.testBit_bitwise opZero]
  · simp [h,opZero]

private theorem pack_and (width count : ℕ) (f g : ℕ → ℕ) (positive : 0 < width)
    (hf : ∀ i < count, f i < 2^width) (hg : ∀ i < count, g i < 2^width) :
    (pack (2^width) count f) &&& (pack (2^width) count g) =
      pack (2^width) count (fun i => f i &&& g i) :=
  pack_bitwise width count Bool.and rfl f g positive hf hg

private theorem pack_or (width count : ℕ) (f g : ℕ → ℕ) (positive : 0 < width)
    (hf : ∀ i < count, f i < 2^width) (hg : ∀ i < count, g i < 2^width) :
    (pack (2^width) count f) ||| (pack (2^width) count g) =
      pack (2^width) count (fun i => f i ||| g i) :=
  pack_bitwise width count Bool.or rfl f g positive hf hg

theorem pack_shiftLeft (base count shift : ℕ) (f : ℕ → ℕ) :
    (pack base count f) <<< shift = pack base count (fun i => f i <<< shift) := by
  simp only [pack,Nat.shiftLeft_eq,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

private theorem shifted_lt {x old shift cap : ℕ} (hx : x < 2^old) (hcap : old+shift ≤ cap) :
    x <<< shift < 2^cap := by
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2^old*2^shift := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2^(old+shift) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hcap

private theorem high_half {x block : ℕ} (bound : x < 2^(2*block)) :
    x &&& ((2^block-1) <<< block) = (x >>> block) <<< block := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases hb : block ≤ j
  · simp only [hb,decide_true,Bool.true_and,show block+(j-block)=j by omega]
    by_cases hj : j-block < block
    · simp [hj]
    · have hx : x < 2^j := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
      simp [Nat.testBit_lt_two_pow hx]
  · simp [hb]

/-- Regroup the low and high halves of each radix digit as consecutive digits. -/
theorem pack_pairs (base count : ℕ) (low high : ℕ → ℕ) :
    pack (base^2) count (fun i => low i + base*high i) =
      pack base (2*count) (fun i => if i%2=0 then low (i/2) else high (i/2)) := by
  induction count generalizing low high with
  | zero => simp [pack]
  | succ count ih =>
    let pair := fun i : ℕ => if i%2=0 then low (i/2) else high (i/2)
    have hzero : pair 0 = low 0 := by simp [pair]
    have hone : pair (0+1) = high 0 := by simp [pair]
    have shift : (fun i => pair (i+1+1)) =
        (fun i => if i%2=0 then low (i/2+1) else high (i/2+1)) := by
      funext i
      simp only [pair, show (i+1+1)%2=i%2 by omega, show (i+1+1)/2=i/2+1 by omega]
    change pack (base^2) (count+1) (fun i => low i + base*high i) = pack base (2*(count+1)) pair
    rw [show 2*(count+1)=(2*count+1)+1 by omega,
      pack_succ (base^2) count, pack_succ base (2*count+1), pack_succ base (2*count),
      hzero, hone, shift, ← ih (fun i => low (i+1)) (fun i => high (i+1))]
    ring

/-- Expand each pair of adjacent blocks to two separate radix positions. -/
theorem spreadStep_eq_of_mask {lane block groups guard : ℕ} (f : ℕ → ℕ)
    (hlane : 0<lane) (hblock : 0<block) (hf : ∀ i < groups, f i < 2^(2*block))
    (hguard : guard = pack (2^(lane*(2*block))) groups (fun _ => 2^block-1)) :
    let word := pack (2^(lane*(2*block))) groups f
    (word &&& guard) ||| ((word &&& (guard <<< block)) <<< ((lane-1)*block)) =
      pack (2^(lane*block)) (2*groups)
        (fun i => if i%2=0 then f (i/2)%2^block else f (i/2)/2^block) := by
  let w := lane*block
  let width := lane*(2*block)
  let base := (2 : ℕ)^width
  let half := (2 : ℕ)^block
  have hw : block ≤ w := by
    simpa only [one_mul] using Nat.mul_le_mul_right block (show 1 ≤ lane by omega)
  have hwidth : width = 2*w := by dsimp [width,w]; ring
  have len : 0 < width := by dsimp [width]; positivity
  have half_lt : half-1 < half := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have extend : 2*block ≤ width := by rw [hwidth]; omega
  have grow : block+(lane-1)*block=w := by
    dsimp [w]
    rw [Nat.sub_mul,one_mul]
    change block ≤ lane*block at hw
    omega
  have fits : ∀ i < groups, f i < 2^width :=
    fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) extend)
  have maskFits : ∀ _i : ℕ, _i < groups → half-1 < 2^width :=
    fun _ _ => half_lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  have hiMaskFits : ∀ _i : ℕ, _i < groups → (half-1) <<< block < 2^width :=
    fun _ _ => shifted_lt half_lt (by omega)
  let lo := fun i => f i % half
  let hi := fun i => (f i / half) <<< w
  have hlo (i : ℕ) : lo i < 2^w :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hw)
  have hlo' (i : ℕ) (_ : i<groups) : lo i < 2^width :=
    (hlo i).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  have hhi (i : ℕ) (hin : i<groups) : hi i < 2^width := by
    apply shifted_lt _ (by omega : block+w ≤ width)
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add]
    simpa only [two_mul] using hf i hin
  have lower : (pack base groups f) &&& guard = pack base groups lo := by
    rw [show guard = pack (2^width) groups (fun _ => half-1) from hguard]
    rw [pack_and width groups f (fun _ => half-1) len fits maskFits]
    simp only [lo,half,base,Nat.and_two_pow_sub_one_eq_mod]
  have upper : ((pack base groups f) &&& (guard <<< block)) <<< ((lane-1)*block) = pack base groups hi := by
    rw [show guard = pack (2^width) groups (fun _ => half-1) from hguard,pack_shiftLeft,
      pack_and width groups f (fun _ => (half-1) <<< block) len fits hiMaskFits,pack_shiftLeft]
    unfold pack
    apply sum_congr rfl
    intro i hmem
    change ((f i &&& ((half-1) <<< block)) <<< ((lane-1)*block))*base^i = hi i*base^i
    rw [show f i &&& ((half-1) <<< block) = (f i >>> block) <<< block from high_half (hf i (mem_range.mp hmem))]
    apply congrArg (fun value => value*base^i)
    simp only [hi,half,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_assoc,← pow_add,grow]
  have both : (pack base groups lo) ||| (pack base groups hi) =
      pack base groups (fun i => lo i + 2^w*(f i / half)) := by
    rw [pack_or width groups lo hi len hlo' hhi]
    unfold pack
    apply sum_congr rfl
    intro i _
    change (lo i ||| ((f i / half) <<< w))*base^i = (lo i + 2^w*(f i / half))*base^i
    rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (hlo i),Nat.shiftLeft_eq]
    congr 1
    ring
  change ((pack base groups f) &&& guard) |||
      (((pack base groups f) &&& (guard <<< block)) <<< ((lane-1)*block)) = _
  rw [lower,upper,both,show base=(2^w)^2 by dsimp [base]; rw [hwidth,Nat.mul_comm 2 w,Nat.pow_mul]]
  exact pack_pairs (2^w) groups lo (fun i => f i / half)

end OMA.PackedConvolution

namespace OMA.SquarefreeRepresentation

open Finset OMA.PackedConvolution

def spreadStep (lane bits scale word : ℕ) : ℕ :=
  let block := 1 <<< scale
  let groups := 1 <<< (bits - 1 - scale)
  let guard := ((1 <<< block) - 1) * repeatedBits (lane * (2 * block)) groups
  (word &&& guard) ||| ((word &&& (guard <<< block)) <<< ((lane-1)*block))

def spread (lane bits word : ℕ) : ℕ :=
  (List.range bits).reverse.foldl (spreadStep lane bits |> fun step n i => step i n) word

private def rawDigit (source block i : ℕ) : ℕ := source / 2^(block*i) % 2^block

private theorem split_rawDigit (source block i : ℕ) :
    (if i%2=0 then rawDigit source (2*block) (i/2) % 2^block
      else rawDigit source (2*block) (i/2) / 2^block) = rawDigit source block i := by
  have address : block*i = 2*block*(i/2) + block*(i%2) := by
    calc
      block*i = block*(2*(i/2)+i%2) := congrArg (fun n => block*n) (by omega)
      _ = _ := by ring
  have splitPower : (2:ℕ)^(2*block) = 2^block*2^block := by rw [two_mul,pow_add]
  by_cases even : i%2=0
  · rw [if_pos even]
    simp only [even,mul_zero,add_zero] at address
    unfold rawDigit
    rw [address,splitPower,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  · rw [if_neg even]
    have odd : i%2=1 := by omega
    simp only [odd,mul_one] at address
    unfold rawDigit
    rw [splitPower,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_add,address]

private theorem guard_pack (lane block groups : ℕ) (positive : 0 < lane*(2*block)) :
    (2^block-1) * repeatedBits (lane*(2*block)) groups =
      pack (2^(lane*(2*block))) groups (fun _ => 2^block-1) := by
  rw [repeatedBits_eq_sum positive,mul_sum]
  unfold pack
  simp only [pow_mul]

private theorem spreadStep_eq (lane bits scale source : ℕ) (hlane : 0<lane) :
    spreadStep lane bits scale
      (pack (2^(lane*(2*2^scale))) (2^(bits-1-scale)) (rawDigit source (2*2^scale))) =
      pack (2^(lane*2^scale)) (2*2^(bits-1-scale)) (rawDigit source (2^scale)) := by
  unfold spreadStep
  have powerShift (n : ℕ) : (1 : ℕ) <<< n = 2^n := by simp [Nat.shiftLeft_eq]
  simp only [powerShift]
  let block := (2:ℕ)^scale
  let groups := (2:ℕ)^(bits-1-scale)
  have hp : 0<block := Nat.two_pow_pos _
  have hg := guard_pack lane block groups (by positivity)
  have hf : ∀ i < groups, rawDigit source (2*block) i < 2^(2*block) :=
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  change _ = pack (2^(lane*block)) (2*groups) (rawDigit source block)
  refine (spreadStep_eq_of_mask (rawDigit source (2*block)) hlane hp hf hg).trans ?_
  exact congrArg (pack (2^(lane*block)) (2*groups)) (funext (split_rawDigit source block))

private theorem spread_fold (lane bits stages source : ℕ) (hlane : 0<lane) (hstages : stages≤bits) :
    (List.range stages).reverse.foldl (fun word i => spreadStep lane bits i word)
      (pack (2^(lane*2^stages)) (2^(bits-stages)) (rawDigit source (2^stages))) =
      pack (2^lane) (2^bits) (rawDigit source 1) := by
  induction stages with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    have step : spreadStep lane bits i
        (pack (2^(lane*2^(i+1))) (2^(bits-(i+1))) (rawDigit source (2^(i+1)))) =
        pack (2^(lane*2^i)) (2^(bits-i)) (rawDigit source (2^i)) := by
      rw [show (2:ℕ)^(i+1)=2*2^i by exact pow_succ' 2 i,
        show bits-(i+1)=bits-1-i by omega, spreadStep_eq _ _ _ _ hlane]
      rw [show bits-i=(bits-1-i)+1 by omega,pow_succ']
    rw [step]
    exact ih (by omega)

theorem spread_eq_pack (lane bits source : ℕ) (hlane : 0<lane) (hsize : source < 2^(2^bits)) :
    spread lane bits source = pack (2^lane) (2^bits) (fun i => source / 2^i % 2) := by
  have start : source = pack (2^(lane*2^bits)) (2^(bits-bits)) (rawDigit source (2^bits)) := by
    simp [pack,rawDigit,Nat.mod_eq_of_lt hsize]
  unfold spread
  calc
    _ = (List.range bits).reverse.foldl (fun word i => spreadStep lane bits i word)
        (pack (2^(lane*2^bits)) (2^(bits-bits)) (rawDigit source (2^bits))) :=
      congrArg ((List.range bits).reverse.foldl (fun word i => spreadStep lane bits i word)) start
    _ = pack (2^lane) (2^bits) (rawDigit source 1) := spread_fold lane bits bits source hlane le_rfl
    _ = pack (2^lane) (2^bits) (fun i => source / 2^i % 2) :=
      congrArg (pack (2^lane) (2^bits)) (funext (fun i => by simp [rawDigit]))

theorem spread_pack (lane bits count : ℕ) (f : ℕ → ℕ) (hlane : 0<lane) (hcount : count≤2^bits)
    (hf : ∀ i < count, f i < 2) :
    spread lane bits (pack 2 count f) = pack (2^lane) count f := by
  let source := pack 2 count f
  have small : source < 2^count := pack_lt_pow f hf
  rw [spread_eq_pack _ _ _ hlane (small.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hcount))]
  change pack (2^lane) (2^bits) (fun i => source / 2^i % 2) = _
  change (∑ i ∈ range (2^bits), (source / 2^i % 2)*(2^lane)^i) = ∑ i ∈ range count, f i*(2^lane)^i
  calc
    _ = ∑ i ∈ range count, (source / 2^i % 2)*(2^lane)^i := by
      symm
      apply sum_subset (range_subset_range.mpr hcount)
      intro i _ out
      have above : count ≤ i := by simpa [Finset.mem_range] using out
      have hz : source/2^i = 0 := Nat.div_eq_of_lt
        (small.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) above))
      simp [hz]
    _ = _ := by
      apply sum_congr rfl
      intro i hin
      rw [show source/2^i%2=f i from digit_pack f (by decide) hf (Finset.mem_range.mp hin)]

end OMA.SquarefreeRepresentation

namespace OMA.SquarefreeRepresentation

open Finset OMA.PackedConvolution

theorem expandedSquarefreeBand {lane start last : ℕ} (width : 0 < lane)
    (absolute : start+last ≤ 10252804) :
    spread lane (Nat.log2 last+1) (squarefreeBand 1 start last) = squarefreeBand lane start last := by
  let f := fun i => squarefreeDigit (start+i)
  have binary : squarefreeBand 1 start last = pack 2 (last+1) f :=
    squarefreeBand_pack (by decide) absolute
  have expanded : squarefreeBand lane start last = pack (2^lane) (last+1) f :=
    squarefreeBand_pack width absolute
  have size : last+1 ≤ 2^(Nat.log2 last+1) := Nat.succ_le_of_lt Nat.lt_log2_self
  have digit (i : ℕ) (_ : i < last+1) : f i < 2 := by
    unfold f squarefreeDigit
    split <;> decide
  rw [binary, spread_pack lane (Nat.log2 last+1) (last+1) f width size digit, ← expanded]

end OMA.SquarefreeRepresentation

namespace OMA.SquarefreeRepresentation

open Finset OMA.PackedConvolution

def squarefreeMask (lane last : ℕ) : ℕ :=
  spread lane (Nat.log2 last+1) (squarefreeBand 1 0 last)

def squaresMask (lane count : ℕ) : ℕ :=
  (List.range count).foldl (fun acc i => acc ||| (1 <<< (lane * (i + 1)^2))) 0

def cutoff : ℕ := 187425
def lowLane : ℕ := 18
def lowOnes : ℕ := repeatedBits lowLane (cutoff + 1)
def lowCoefficients : ℕ := squarefreeMask lowLane cutoff * squaresMask lowLane 432

def lowThreshold (value : ℕ) : ℕ :=
  let highShift := lowLane - 1
  let positions := (lowOnes - 1) <<< highShift
  (lowCoefficients + ((1 <<< highShift) - value) * lowOnes) &&& positions

def lowLevel (value : ℕ) : ℕ :=
  ((lowThreshold value) ^^^ (lowThreshold (value + 1))) >>> (lowLane - 1)

def expectedCounts : List ℕ := [2, 9, 19, 27, 38, 36, 57, 63, 62, 74, 94, 86, 101, 112, 123, 113, 139, 140, 146, 170, 155, 202, 167, 196, 204, 213, 213, 215, 233, 232, 255, 249, 276, 261, 278, 310, 321, 300, 302, 336, 347, 325, 325, 350, 375, 367, 413, 393, 377, 384, 427, 435, 440, 447, 434, 472, 445, 476, 470, 518, 482, 499, 510, 542, 519, 550, 506, 553, 591, 572, 626, 586, 582, 585, 598, 623, 623, 656, 595, 697, 641, 672, 702, 689, 733, 696, 661, 718, 738, 757, 755, 739, 820, 734, 717, 834, 792, 811, 780, 831, 867]
def expectedLast : List ℕ := [13, 61, 85, 196, 225, 441, 621, 909, 1089, 1125, 1521, 2025, 2700, 2200, 2925, 3969, 3825, 4500, 5625, 4869, 6084, 8100, 11025, 7425, 9900, 9981, 10584, 11925, 12825, 14400, 13500, 14625, 18081, 18225, 17424, 20925, 22500, 27225, 21825, 25425, 27000, 28224, 27900, 38025, 44100, 33300, 35721, 35325, 39825, 37044, 39600, 40725, 44325, 55125, 50625, 53100, 52200, 54000, 60300, 65025, 63900, 60025, 63504, 64125, 74529, 81225, 77400, 99225, 88200, 76500, 79200, 87525, 90000, 108900, 88425, 91800, 95400, 96300, 100125, 107325, 132300]

theorem allCounts :
    (List.range 101).all (fun value =>
      lowLevel value % ((1 <<< lowLane) - 1) == expectedCounts[value]!) = true := by
  decide +kernel

theorem allEndpoints :
    (List.range 81).all (fun value =>
      let mask := lowLevel value
      let endpoint := expectedLast[value]!
      mask.testBit (lowLane * endpoint) && (mask >>> (lowLane * (endpoint + 1)) == 0)) = true := by
  decide +kernel

theorem zeros : lowLevel 0 = (1 <<< lowLane) + (1 <<< (13 * lowLane)) := by
  decide +kernel

end OMA.SquarefreeRepresentation

namespace OMA.SquarefreeRepresentation

open Finset OMA.PackedConvolution

private theorem power_square_fold (lane : ℕ) (positive : 0 < lane) (n : ℕ) :
    squaresMask lane n = ∑ i ∈ range n, (2^lane)^((i+1)^2) ∧
    squaresMask lane n < 2^(lane*((n+1)^2)) := by
  induction n with
  | zero => simp [squaresMask]
  | succ n ih =>
    have step : squaresMask lane (n+1) = squaresMask lane n + 2^(lane*((n+1)^2)) := by
      unfold squaresMask
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.or_two_pow_eq_add_of_lt ih.2
    constructor
    · rw [step, Finset.sum_range_succ, ih.1, Nat.pow_mul]
    · rw [step]
      calc
        _ < 2^(lane*((n+1)^2)) + 2^(lane*((n+1)^2)) := Nat.add_lt_add_right ih.2 _
        _ = 2^(lane*((n+1)^2)+1) := by rw [pow_succ]; omega
        _ ≤ 2^(lane*((n+1+1)^2)) := by
          have sq : (n+1)^2 < (n+1+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
          have monotone := Nat.mul_lt_mul_of_pos_left sq positive
          exact Nat.pow_le_pow_right (by decide) (by omega)

theorem squaresMask_sum (lane n : ℕ) (positive : 0 < lane) :
    squaresMask lane n = ∑ k ∈ Icc 1 n, (2^lane)^(k^2) := by
  rw [(power_square_fold lane positive n).1]
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ e
    omega
  · intro i hi
    obtain ⟨lo,hi⟩ := mem_Icc.mp hi
    exact ⟨i-1, mem_range.mpr (by omega), by omega⟩

private theorem lowOnes_pack : lowOnes = repeated 17 187426 1 := by
  change ((1 <<< (18*187426))-1) / ((1 <<< 18)-1) = repeated 17 187426 1
  simp only [Nat.shiftLeft_eq, Nat.one_mul, repeated]

theorem lowIntervalData
    (hsf : squarefreeMask lowLane cutoff = pack (2^18) 187426 squarefreeDigit) :
    let T := fun j => (Icc 1 187425).filter
      (fun n => OMA.S_oeis_a085264_c2.representations n = j)
    T 0 = {1,13} ∧
    (∀ i : Fin OMA.S_oeis_a085264_c2.lastTable.length,
      IsGreatest (T i.val : Set ℕ) (OMA.S_oeis_a085264_c2.lastTable.get i)) ∧
    (∀ i : Fin expectedCounts.length,
      (T i.val).card = expectedCounts.get i) := by
  have hs : squaresMask lowLane 432 = ∑ k ∈ Icc 1 432, (2^18)^(k^2) := by
    simpa only [lowLane] using squaresMask_sum lowLane 432 (by decide)
  have hc := low_coefficients_of_product (coefficients := lowCoefficients)
    (show lowCoefficients = squarefreeMask lowLane cutoff * squaresMask lowLane 432 from rfl) hsf hs
  have counts : (List.range 101).all (fun value =>
      positiveLowLevel lowCoefficients lowOnes value % ((2^18)-1) ==
        expectedCounts[value]!) = true := allCounts
  have lasts : (List.range OMA.S_oeis_a085264_c2.lastTable.length).all (fun value =>
      let mask := positiveLowLevel lowCoefficients lowOnes value
      let endpoint := OMA.S_oeis_a085264_c2.lastTable[value]!
      mask.testBit (18 * endpoint) && (mask >>> (18 * (endpoint + 1)) == 0)) =
      true := allEndpoints
  have freqLength : expectedCounts.length ≤ 101 := by decide
  have lastLength : OMA.S_oeis_a085264_c2.lastTable.length ≤ 101 := by decide
  have goodLast : ∀ i : Fin OMA.S_oeis_a085264_c2.lastTable.length,
      OMA.S_oeis_a085264_c2.lastTable.get i < 187426 := by decide +kernel
  have hz : positiveLowLevel lowCoefficients lowOnes 0 = (1 <<< 18) + (1 <<< (13*18)) := zeros
  have fz : expectedCounts[0]! = 2 := by decide
  change lowFinset 0 = {1,13} ∧
    (∀ i : Fin OMA.S_oeis_a085264_c2.lastTable.length,
      IsGreatest (lowFinset i.val : Set ℕ) (OMA.S_oeis_a085264_c2.lastTable.get i)) ∧
    (∀ i : Fin expectedCounts.length,
      (lowFinset i.val).card = expectedCounts.get i)
  exact low_data_from_gates lowCoefficients lowOnes hc lowOnes_pack
    expectedCounts OMA.S_oeis_a085264_c2.lastTable
    freqLength lastLength goodLast counts lasts hz fz

end OMA.SquarefreeRepresentation

namespace OMA.SquarefreeRepresentation

open Finset OMA.PackedConvolution OMA.S_oeis_a085264_c2

theorem finiteIntervalData
    (hsf : squarefreeMask lowLane cutoff = pack (2^18) 187426 squarefreeDigit)
    (tail : ∀ n : ℕ, 187425 < n → n ≤ 10252804 → 100 < representations n) :
    let T := fun j => (Icc 1 10252804).filter (fun n => representations n = j)
    T 0 = {1,13} ∧
    (∀ i : Fin lastTable.length, IsGreatest (T i.val : Set ℕ) (lastTable.get i)) ∧
    (∀ i : Fin expectedCounts.length, (T i.val).card = expectedCounts.get i) := by
  let T := fun j => (Icc 1 10252804).filter (fun n => representations n = j)
  have low (j : ℕ) (hj : j≤100) : T j = lowFinset j := by
    ext n
    change n ∈ (Icc 1 10252804).filter (fun n => representations n = j) ↔
      n ∈ (Icc 1 187425).filter (fun n => representations n = j)
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hp,hu⟩,he⟩
      have h := fun hn => tail n hn hu
      exact ⟨⟨hp,by omega⟩,he⟩
    · rintro ⟨⟨hp,hu⟩,he⟩
      exact ⟨⟨hp,by omega⟩,he⟩
  obtain ⟨hzero, hlast, hfreq⟩ := lowIntervalData hsf
  change lowFinset 0 = {1,13} at hzero
  change (∀ i : Fin lastTable.length, IsGreatest (lowFinset i.val : Set ℕ) (lastTable.get i)) at hlast
  change (∀ i : Fin expectedCounts.length, (lowFinset i.val).card = expectedCounts.get i) at hfreq
  change T 0 = {1,13} ∧ _ ∧ _
  refine ⟨(low 0 (by decide)).trans hzero, ?_, ?_⟩
  · intro i
    have hi : i.val < 81 := i.isLt
    change IsGreatest (T i.val : Set ℕ) (lastTable.get i)
    rw [low i.val (by omega)]
    exact hlast i
  · intro i
    have hi : i.val < 101 := i.isLt
    change (T i.val).card = expectedCounts.get i
    rw [low i.val (by omega)]
    exact hfreq i

end OMA.SquarefreeRepresentation

namespace OMA.SquarefreeRepresentation

open Finset OMA.PackedConvolution

theorem repeatedBits_quotient {width : ℕ} (positive : 0 < width) (count : ℕ) :
    repeatedBits width count = (2^(width*count)-1)/(2^width-1) := by
  rw [repeatedBits_eq_sum positive]
  simpa only [Nat.pow_mul] using Nat.geomSum_eq (Nat.one_lt_two_pow (Nat.ne_of_gt positive)) count

def thresholdWindowGate (width cap level first last mask : ℕ) : Prop :=
  let lane := width+1
  let start := first - cap^2
  let offset := first - start
  let count := last + 1 - first
  let all := repeatedBits lane count
  let coefficients := mask * squaresMask lane cap
  let window := (coefficients >>> (lane * offset)) % (1 <<< (lane * count))
  ((window + (2^width-level) * all) &&& (2^width * all)) = 2^width * all

theorem thresholdWindow_sound {width cap level first last mask : ℕ}
    (capSmall : cap+(2^width-level) < 2^(width+1)) (levelSmall : level ≤ 2^width)
    (ordered : first ≤ last) (absolute : last ≤ 10252804)
    (input : mask = squarefreeBand (width+1) (first-cap^2) (last-(first-cap^2)))
    (checked : thresholdWindowGate width cap level first last mask) :
    ∀ q, first ≤ q → q ≤ last → level ≤ representationCount q := by
  let start := first-cap^2
  let offset := first-start
  let count := last+1-first
  let m := last-start+1
  let n := cap^2+1
  have startLt : start ≤ first := Nat.sub_le _ _
  have startEnd : start ≤ last := startLt.trans ordered
  have bound : start+(last-start) ≤ 10252804 := by omega
  have positive : 0 < width+1 := Nat.succ_pos width
  have exactInput : mask = pack (2^(width+1)) m (fun i => squarefreeDigit (start+i)) :=
    input.trans (squarefreeBand_pack positive bound)
  have exactFactor : squaresMask (width+1) cap = pack (2^(width+1)) n (truncatedSquareDigit cap) :=
    (squaresMask_sum (width+1) cap positive).trans
      (pack_truncated_squares (2^(width+1)) cap n (by simp [n])).symm
  have range : offset+count ≤ m+n := by
    dsimp [offset,count,m]
    omega
  have checked' :
      thresholdBits
        ((pack (2^(width+1)) m (fun i => squarefreeDigit (start+i)) *
            pack (2^(width+1)) n (truncatedSquareDigit cap)) /
          (2^(width+1))^offset % (2^(width+1))^count)
        (repeated width count (2^width-level)) (repeated width count (2^width)) =
          repeated width count (2^width) := by
    rw [← exactInput, ← exactFactor]
    unfold thresholdBits repeated
    have gate := checked
    dsimp only [thresholdWindowGate] at gate
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
      repeatedBits_quotient positive] at gate
    simpa only [Nat.pow_mul] using gate
  have good := representation_lower_window_padded capSmall levelSmall range checked'
  intro q lo hi
  have idx : q-first < count := by dsimp [count]; omega
  have pass := good (q-first) idx
  have equal : start+offset+(q-first) = q := by dsimp [offset]; omega
  exact equal ▸ pass

def tailWindowGate (first last mask : ℕ) : Prop :=
  thresholdWindowGate 9 512 101 first last mask

theorem tailWindow_sound {first last mask : ℕ} (ordered : first ≤ last)
    (absolute : last ≤ 10252804)
    (input : mask = squarefreeBand 10 (first-512^2) (last-(first-512^2)))
    (checked : tailWindowGate first last mask) :
    ∀ n, first ≤ n → n ≤ last → 101 ≤ representationCount n :=
  thresholdWindow_sound (width := 9) (cap := 512) (level := 101)
    (by decide) (by decide) ordered absolute input checked

def bandMask (first last : ℕ) : Prop :=
  let lane := 10
  let start := first - 512^2
  let lastIndex := last - start
  let firstIndex := first - start
  let count := last + 1 - first
  let all := repeatedBits lane count
  let coefficients := spread lane (Nat.log2 lastIndex+1) (squarefreeBand 1 start lastIndex) * squaresMask lane 512
  let window := (coefficients >>> (lane * firstIndex)) % (1 <<< (lane * count))
  ((window + 411 * all) &&& (512 * all)) = 512 * all

instance (first last : ℕ) : Decidable (bandMask first last) := by unfold bandMask; infer_instance

def firstOfBand (index : ℕ) : ℕ := 187426 + 786432 * index
def lastOfBand (index : ℕ) : ℕ := min 10252804 (firstOfBand index + 786431)

private def bandCertificate : PLift ((List.range 13).all (fun index => decide (bandMask (firstOfBand index) (lastOfBand index))) = true) := ⟨by decide +kernel⟩

theorem allBands : (List.range 13).all (fun index => decide (bandMask (firstOfBand index) (lastOfBand index))) = true := bandCertificate.down

private theorem bandMask_window (first last : ℕ) :
    bandMask first last ↔
      tailWindowGate first last
        (spread 10 (Nat.log2 (last-(first-512^2))+1)
          (squarefreeBand 1 (first-512^2) (last-(first-512^2)))) :=
  Iff.rfl

theorem highIntervalData
    (expandCorrect : ∀ first last : ℕ, first ≤ last → last ≤ 10252804 →
      let start := first-512^2
      let lastIndex := last-start
      spread 10 (Nat.log2 lastIndex+1) (squarefreeBand 1 start lastIndex) =
        squarefreeBand 10 start lastIndex)
    (checked : (List.range 13).all
      (fun index => decide (bandMask (firstOfBand index) (lastOfBand index))) = true) :
    ∀ n, 187425 < n → n ≤ 10252804 → 100 < representationCount n := by
  intro n lower upper
  let index := (n-187426)/786432
  have indexBound : index < 13 := by
    dsimp only [index]
    omega
  have decomposition : (n-187426)%786432 + 786432*index = n-187426 :=
    Nat.mod_add_div (n-187426) 786432
  have remainder : (n-187426)%786432 < 786432 := Nat.mod_lt _ (by decide)
  have firstBound : firstOfBand index ≤ n := by
    unfold firstOfBand
    omega
  have lastBound : n ≤ lastOfBand index := by
    unfold lastOfBand
    refine le_min upper ?_
    unfold firstOfBand
    omega
  have ordered := firstBound.trans lastBound
  have absolute : lastOfBand index ≤ 10252804 := min_le_left _ _
  have band := of_decide_eq_true
    (List.all_eq_true.mp checked index (List.mem_range.mpr indexBound))
  exact tailWindow_sound ordered absolute
    (expandCorrect (firstOfBand index) (lastOfBand index) ordered absolute)
    ((bandMask_window _ _).mp band) n firstBound lastBound

theorem expandedWindow (first last : ℕ) (ordered : first ≤ last) (absolute : last ≤ 10252804) :
    let start := first-512^2
    let lastIndex := last-start
    spread 10 (Nat.log2 lastIndex+1) (squarefreeBand 1 start lastIndex) =
      squarefreeBand 10 start lastIndex := by
  dsimp only
  apply expandedSquarefreeBand (by decide : 0 < 10)
  have bound : first-512^2 ≤ last := (Nat.sub_le _ _).trans ordered
  omega

theorem lowInputExact : squarefreeMask lowLane cutoff = pack (2^18) 187426 squarefreeDigit := by
  have shift : (fun i => squarefreeDigit (0+i)) = squarefreeDigit :=
    funext (fun i => congrArg squarefreeDigit (Nat.zero_add i))
  have expand := expandedSquarefreeBand (lane:=18) (start:=0) (last:=187425) (by decide) (by decide)
  have packed := squarefreeBand_pack (lane:=18) (start:=0) (last:=187425) (by decide) (by decide)
  exact expand.trans (packed.trans (congrArg (pack (2^18) 187426) shift))

theorem tailRangeExact :
    ∀ n : ℕ, 187425 < n → n ≤ 10252804 → 100 < OMA.S_oeis_a085264_c2.representations n :=
  highIntervalData expandedWindow allBands

end OMA.SquarefreeRepresentation


open OMA.S_oeis_a085264_c2 OMA.SquarefreeRepresentation

theorem OMA.solution : type_of% @OMA.S_oeis_a085264_c2.main := by
  intro i
  have hi : i.val < 81 := i.isLt
  have h := (finiteIntervalData lowInputExact tailRangeExact).2.1 i
  have same : level i.val =
      (↑((Finset.Icc 1 10252804).filter (fun n => representations n = i.val)) : Set ℕ) := by
    ext n
    change (0 < n ∧ representations n = i.val) ↔ n ∈
      (Finset.Icc 1 10252804).filter (fun n => representations n = i.val)
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hn, he⟩
      refine ⟨⟨hn, ?_⟩, he⟩
      by_contra! big
      have many := A085265Sieve.input_gt100_of_medium
        (@A085265InclusionExclusion.medium_count100) hn big
      omega
    · exact fun hmem => ⟨hmem.1.1, hmem.2⟩
  rw [same]
  exact h
