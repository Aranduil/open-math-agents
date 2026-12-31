import OMAReductions.R_fractran_23_no323_R1

-- Credit: @mikkolaaks0

/-!
# Binary certificates for an excessive gap between odd visits

The ceiling sequence and the passage to its odd visits are due to @Antimony67
in fractran-23-no323.R1, building on the statement by @thatoneguy006.
Source: https://wiki.bbchallenge.org/wiki/Fractran

At the first late odd visit, write j for the position of the preceding odd
visit, and r for the number of earlier odd entries. The bit at j is one
and the bits from j+1 through 3r+3 are zero. Remove this entire suffix,
including the one. The remaining j binary digits encode an integer

    W = 3^j + sum i<j, 2^i 3^(j-1-i) d_i.

Exactly one binary prefix of each length has W divisible by 2^j. Its
quotient is the ceiling sequence at j. The removed suffix is therefore
tested by a single divisibility condition on 3W + 2^j. For j = 3r
this reduces to one residue of W/2^j modulo 16. For j < 3r the size
of W gives an additional lower cut on the possible prefix length.
The converse below proves that both finite-word exclusions are necessary.
-/

namespace OMA.R_fractran_23_no323_R1_H2_R1

open Finset
open OMA.R_fractran_23_no323_R1 (orbit_exists sampled same_odd window_power)

/-- Balanced prefixes. A final one followed by three zeros would require
the quotient at the end of the prefix to be 5 modulo 16. -/
def H1 : Prop :=
  ∀ (r : ℕ) (d : ℕ → ℕ), 0 < r →
    (∀ i < 3*r, d i ≤ 1) →
    (∀ i ≤ 3*r, i ≤ 3 * ∑ t ∈ range i, d t) →
    (∑ i ∈ range (3*r), d i) = r →
    ∀ b : ℕ, 3^(3*r) + (∑ i ∈ range (3*r), 2^i * 3^(3*r-1-i) * d i) ≠
      2^(3*r) * (16*b+5)

/-- Shorter prefixes. The missing suffix can be arbitrarily long.
The modulus depends only on the number of ones. -/
def H2 : Prop :=
  ∀ (r j : ℕ) (d : ℕ → ℕ), 0 < r → j < 3*r → 2^(3*r+3) < 3^(j+1) →
    (∀ i < j, d i ≤ 1) →
    (∀ i ≤ j, i ≤ 3 * ∑ t ∈ range i, d t) →
    (∑ i ∈ range j, d i) = r →
    ¬ 2^(3*r+4) ∣
      3 * (3^j + (∑ i ∈ range j, 2^i * 3^(j-1-i) * d i)) + 2^j

private lemma append_digit (d : ℕ → ℕ) (n : ℕ) :
    3^(n+1) + (∑ i ∈ range (n+1), 2^i * 3^(n+1-1-i) * d i) =
      3 * (3^n + (∑ i ∈ range n, 2^i * 3^(n-1-i) * d i)) + 2^n * d n := by
  have h : (∑ i ∈ range n, 2^i * 3^(n-i) * d i) =
      3 * ∑ i ∈ range n, 2^i * 3^(n-1-i) * d i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n-i = n-1-i+1 by omega, pow_succ]
    ring
  rw [sum_range_succ, Nat.add_sub_cancel, h, Nat.sub_self, pow_zero, pow_succ]
  ring

section Digits

variable (a : ℕ → ℕ) (az : a 0 = 1)
  (step : ∀ n, 2*a (n+1) = 3*a n + a n%2)
include az step

private lemma encode (n : ℕ) :
    3^n + (∑ i ∈ range n, 2^i * 3^(n-1-i) * (a i%2)) = 2^n * a n := by
  induction n with
  | zero => simp [az]
  | succ n ih =>
    rw [append_digit (fun i => a i%2) n, ih, pow_succ 2, mul_assoc, step]
    ring

/-- Reading a divisible numerator from the low end forces every bit. -/
private lemma decode (d : ℕ → ℕ) (n : ℕ) (bits : ∀ i < n, d i ≤ 1)
    (div : 2^n ∣ 3^n + (∑ i ∈ range n, 2^i * 3^(n-1-i) * d i)) :
    3^n + (∑ i ∈ range n, 2^i * 3^(n-1-i) * d i) = 2^n * a n ∧
      ∀ i < n, d i = a i%2 := by
  induction n with
  | zero => simp [az]
  | succ n ih =>
    rw [append_digit d n] at div ⊢
    have cp : Nat.Coprime (2^n) 3 := Nat.Coprime.pow_left _ (by decide)
    have dv := (pow_dvd_pow 2 (Nat.le_succ n)).trans div
    have prev := cp.dvd_of_dvd_mul_left
      ((Nat.dvd_add_left (dvd_mul_right (2^n) (d n))).mp dv)
    obtain ⟨eq, agree⟩ := ih (fun i hi => bits i (by omega)) prev
    rw [eq, mul_left_comm 3, ← mul_add, pow_succ 2] at div
    have ev := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^n) div
    have h := bits n (by omega)
    have last : d n = a n%2 := by omega
    constructor
    · rw [eq, last, pow_succ 2, mul_assoc, step]
      ring
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
      · exact agree i e
      · exact last

private lemma upper (n : ℕ) : 2^n * (a n+1) ≤ 2 * 3^n := by
  induction n with
  | zero => simp [az]
  | succ n ih =>
    have := step n
    rw [pow_succ 2, pow_succ 3, mul_assoc (2^n)]
    nlinarith only [ih, Nat.mul_le_mul_left (2^n)
      (show 2*(a (n+1)+1) ≤ 3*(a n+1) by omega)]

end Digits

private lemma count_bits (a c : ℕ → ℕ) (cz : c 0 = 0)
    (cs : ∀ n, c (n+1) = c n + a n%2) (n : ℕ) :
    (∑ i ∈ range n, a i%2) = c n := by
  induction n with
  | zero => simp [cz]
  | succ n ih => rw [sum_range_succ, ih, cs]

private lemma visits (a c I : ℕ → ℕ) (cs : ∀ n, c (n+1) = c n + a n%2)
    (ho : ∀ n, a (I n)%2 = 1) (cnt : ∀ n, c (I n) = n) (i : ℕ) :
    i ≤ I (c i) ∧ (a i%2 = 1 → I (c i) = i) := by
  have mono : Monotone c := monotone_nat_of_le_succ fun n => by rw [cs]; omega
  have le : i ≤ I (c i) := by
    by_contra! h
    have h' := mono (Nat.succ_le_of_lt h)
    rw [cs, cnt, ho] at h'
    omega
  refine ⟨le, fun odd => le_antisymm ?_ le⟩
  by_contra! h
  have h' := mono (Nat.succ_le_of_lt h)
  rw [cs, cnt, odd] at h'
  omega

theorem main : H1 → H2 → OMA.R_fractran_23_no323_R1.H2 := by
  intro balanced short z w hz hodd hw m
  obtain ⟨a,c,az,cz,step,cs⟩ := orbit_exists
  obtain ⟨I,v,h0,hi,_,ho,cnt,gap⟩ := sampled a az step c cz cs
  have hz' := same_odd z (fun n => a (I n)) w v (by rw [h0,az,hz]) hodd ho
    (fun n => (hw n).2) gap m
  rw [hz']
  apply (window_power a az step m (I m)).mp
  suffices safe : ∀ n, I n ≤ 3*n from safe m
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ r =>
      have prev := ih r (Nat.lt_succ_self _)
      by_contra! late
      have cp : Nat.Coprime (2^(v r)) (3^(v r-1)) :=
        Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
      have dv : 2^(v r) ∣ 3*a (I r)+1 :=
        cp.dvd_of_dvd_mul_left ⟨_,(gap r).symm⟩
      have big : 3*r+4 ≤ I r + v r := by have := hi r; omega
      have tail : 16 ∣ 3*a (I r)+1 :=
        (pow_dvd_pow 2 (show 4 ≤ v r by omega)).trans dv
      have hr : 0 < r := by
        by_contra! h
        rw [show r = 0 by omega, h0, az] at tail
        omega
      have bits (i : ℕ) (_ : i < I r) : a i%2 ≤ 1 := by omega
      have total : (∑ i ∈ range (I r), a i%2) = r :=
        (count_bits a c cz cs _).trans (cnt r)
      have budget (i : ℕ) (h : i ≤ I r) :
          i ≤ 3 * ∑ t ∈ range i, a t%2 := by
        rw [count_bits a c cz cs]
        have mono : Monotone c := monotone_nat_of_le_succ fun j => by rw [cs]; omega
        have hci := mono h
        rw [cnt] at hci
        exact (visits a c I cs ho cnt i).1.trans (ih (c i) (by omega))
      have enc := encode a az step (I r)
      rcases lt_or_eq_of_le prev with lt | eq
      · have d : 2^(3*r+4) ∣ 2^(I r) * (3*a (I r)+1) := by
          apply (pow_dvd_pow 2 big).trans
          rw [pow_add]
          exact Nat.mul_dvd_mul_left _ dv
        have size : 2^(3*r+3) < 3^(I r+1) := by
          have lb := Nat.le_of_dvd (by positivity) d
          have ub := upper a az step (I r)
          rw [pow_succ 2 (3*r+3)] at lb
          rw [pow_succ 3 (I r)]
          nlinarith only [lb, ub, (show 0 < 2^(I r) by positivity)]
        apply short r (I r) (fun i => a i%2) hr lt size bits budget total
        rw [enc, show 3 * (2^(I r) * a (I r)) + 2^(I r) =
          2^(I r) * (3*a (I r)+1) by ring]
        exact d
      · rw [eq] at bits budget total enc
        apply balanced r (fun i => a i%2) hr bits budget total (a (I r)/16)
        rw [enc, ← eq, show 16*(a (I r)/16)+5 = a (I r) by omega]

/-- Reconstruct the odd visit from any candidate prefix. Its next odd
visit would have to be at least one step beyond the prescribed window. -/
theorem necessary (bound : OMA.R_fractran_23_no323_R1.H2) : H1 ∧ H2 := by
  obtain ⟨a,c,az,cz,step,cs⟩ := orbit_exists
  obtain ⟨I,v,h0,hi,hp,ho,cnt,gap⟩ := sampled a az step c cz cs
  have safe (r : ℕ) : I r ≤ 3*r :=
    (window_power a az step r (I r)).mpr
      (bound (fun n => a (I n)) v (by rw [h0,az]) ho (fun n => ⟨hp n,gap n⟩) r)
  have exclude (r j : ℕ) (d : ℕ → ℕ) (le : j ≤ 3*r)
      (bits : ∀ i < j, d i ≤ 1) (total : (∑ i ∈ range j, d i) = r)
      (bad : 2^(3*r+4) ∣
        3 * (3^j + (∑ i ∈ range j, 2^i * 3^(j-1-i) * d i)) + 2^j) : False := by
    have cp : Nat.Coprime (2^j) 3 := Nat.Coprime.pow_left _ (by decide)
    have low := (pow_dvd_pow 2 (show j ≤ 3*r+4 by omega)).trans bad
    have dv := cp.dvd_of_dvd_mul_left
      ((Nat.dvd_add_left (dvd_refl (2^j))).mp low)
    obtain ⟨eq, agree⟩ := decode a az step d j bits dv
    have count : c j = r := by
      rw [← count_bits a c cz cs, ← total]
      exact sum_congr rfl fun i h => (agree i (mem_range.mp h)).symm
    rw [eq, show 3 * (2^j * a j) + 2^j = 2^j * (3*a j+1) by ring] at bad
    have factor (k : ℕ) (hk : j+k ≤ 3*r+4) : 2^k ∣ 3*a j+1 := by
      have h := (pow_dvd_pow 2 hk).trans bad
      rw [pow_add] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^j) h
    have parity := factor 1 (by omega)
    have odd : a j%2 = 1 := by rw [pow_one] at parity; omega
    have index := (visits a c I cs ho cnt j).2 odd
    rw [count] at index
    have next := safe (r+1)
    rw [hi, index] at next
    have large := factor (v r+1) (by omega)
    have hgap := gap r
    rw [index] at hgap
    have impossible : 2^(v r+1) ∣ 2^(v r)*a (I (r+1)) := by
      rw [hgap]
      exact dvd_mul_of_dvd_right large _
    rw [pow_succ] at impossible
    have even := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(v r)) impossible
    have := ho (r+1)
    omega
  constructor
  · intro r d _ bits _ total b eq
    refine exclude r (3*r) d le_rfl bits total ?_
    rw [eq, pow_add 2 (3*r) 4]
    exact ⟨3*b+1, by ring⟩
  · intro r j d _ lt _ bits _ total
    exact exclude r j d lt.le bits total

end OMA.R_fractran_23_no323_R1_H2_R1
