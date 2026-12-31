import OMAReductions.R_oeis_a121510_R1

-- Reduction oeis-a121510.R1.H1.R1 of step oeis-a121510.R1.H1
-- Credit: @MonMothma1ABY

/-!
# Integer Collatz cycles and two sparse divisibility tests

Write o for the number of odd steps and e for the number of halvings.
Each remaining test is about an increasing sequence of exponents in [0,e).
For fixed o the power window leaves at most 13 choices of e on each side.
The first sum bounds the weight before any exponent sets are enumerated.

A cycle meeting the interval from -32768 to 32768 has one of the five
listed periods. Outside that interval, local growth and rational bounds
on the slope imply o + e ≥ 791 on the positive side and ≥ 928 on the
negative side. A dyadic estimate bounds the logarithmic error uniformly.
Finally, rotate at minimum prefix discrepancy to get the rank constraint
and expand the affine recurrence to recover the divisibility condition.

The two nondivisibility assertions remain open. For a given pair of counts
one can test odd multiples of D up to the first sum. In any representation
of such a multiple, the lowest occupied binary place determines the next
exponent. Subtract its term with the prescribed power of three and repeat.
-/

namespace OMA.R_oeis_a121510_R1_H1_R1

/-- The case in which the power of two is larger. -/
def H1 : Prop :=
  ∀ (o e : ℕ), 306 ≤ o → 485 ≤ e →
    84 * o < 53 * e → 253 * e < 401 * o →
    (98303:ℤ)^o ≤ 32768^o * 2^e → (32768:ℤ)^o * 2^e ≤ 98305^o →
    (3:ℤ)^o < 2^e → (2:ℤ)^e < 2^13 * 3^o →
    let D := (2:ℤ)^e - 3^o
    32768 * D < (∑ j ∈ Finset.range o, (3:ℤ)^(o-1-j) * 2^(e*j/o)) →
    ∀ A : Finset ℕ, A ⊆ Finset.range e → A.card = o → 0 ∈ A →
      (∀ i ∈ A, i * o ≤ e * (A.filter (· < i)).card) →
      let W := ∑ i ∈ A, (3:ℤ) ^ (A.filter (i < ·)).card * 2^i
      32768 * D < W → ¬ D ∣ W

/-- The case in which the power of three is larger. -/
def H2 : Prop :=
  ∀ (o e : ℕ), 359 ≤ o → 569 ≤ e →
    84 * o < 53 * e → 253 * e < 401 * o →
    (98303:ℤ)^o ≤ 32768^o * 2^e → (32768:ℤ)^o * 2^e ≤ 98305^o →
    (2:ℤ)^e < 3^o → (3:ℤ)^o < 2^13 * 2^e →
    let D := (3:ℤ)^o - 2^e
    32768 * D < (∑ j ∈ Finset.range o, (3:ℤ)^(o-1-j) * 2^(e*j/o)) →
    ∀ A : Finset ℕ, A ⊆ Finset.range e → A.card = o → 0 ∈ A →
      (∀ i ∈ A, i * o ≤ e * (A.filter (· < i)).card) →
      let W := ∑ i ∈ A, (3:ℤ) ^ (A.filter (i < ·)).card * 2^i
      32768 * D < W → ¬ D ∣ W

open Function Finset OMA.S_oeis_a121510

/- A minimum in absolute value is odd off the zero orbit, and is 3 mod 4
unless it is 1. The finite test stops at the first strict descent. -/

lemma rotate_min {x : ℤ} (h : x ∈ periodicPts collatz) :
    ∃ y : ℤ, y ∈ periodicPts collatz ∧ minimalPeriod collatz y = minimalPeriod collatz x ∧
      ∀ n : ℕ, y.natAbs ≤ (collatz^[n] y).natAbs := by
  classical
  let P := fun a : ℕ => ∃ i : ℕ, (collatz^[i] x).natAbs = a
  have hex : ∃ a, P a := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  refine ⟨collatz^[i] x, ?_, minimalPeriod_apply_iterate h i, ?_⟩
  · exact (minimalPeriod_pos_iff_mem_periodicPts).mp (by
      rw [minimalPeriod_apply_iterate h i]
      exact minimalPeriod_pos_of_mem_periodicPts h)
  · intro n
    rw [hi, ← iterate_add_apply]
    exact Nat.find_min' hex ⟨n+i, rfl⟩

lemma period_one {x : ℤ} (h : collatz x = x) : minimalPeriod collatz x = 1 := by
  exact Nat.eq_one_of_dvd_one (IsPeriodicPt.minimalPeriod_dvd (f:=collatz) (x:=x) (n:=1) h)

lemma min_odd {x : ℤ} (hn : x ≠ 0) (h : ∀ n : ℕ, x.natAbs ≤ (collatz^[n] x).natAbs) :
    x % 2 = 1 := by
  have h1 : x.natAbs ≤ (collatz x).natAbs := h 1
  by_contra! he
  rw [collatz, if_pos (show x % 2 = 0 by omega)] at h1
  omega

lemma certify (x : ℤ) (p : ℕ) (hp : 0 < p) (hx : x ∈ periodicPts collatz)
    (h : collatz^[p] x = x)
    (hs : ((List.range p).all fun i => decide (i = 0 ∨ collatz^[i] x ≠ x)) = true) :
    minimalPeriod collatz x = p := by
  have hper : IsPeriodicPt collatz p x := h
  refine (hper.minimalPeriod_le hp).antisymm (le_of_not_gt ?_)
  intro hlt
  have ht := List.all_eq_true.mp hs _ (List.mem_range.mpr hlt)
  exact (of_decide_eq_true ht).resolve_left (minimalPeriod_pos_of_mem_periodicPts hx).ne' |>
    fun hn => hn iterate_minimalPeriod

lemma min_mod {x : ℤ} (hn : x ≠ 0) (hu : x ≠ 1)
    (h : ∀ n : ℕ, x.natAbs ≤ (collatz^[n] x).natAbs) : x % 4 = 3 := by
  have hodd := min_odd hn h
  by_contra! hc
  have h3 : x.natAbs ≤ (collatz (collatz (collatz x))).natAbs := h 3
  simp only [collatz, if_neg (show ¬x % 2 = 0 by omega),
    if_pos (show (3*x+1) % 2 = 0 by omega), if_pos (show (3*x+1)/2 % 2 = 0 by omega)] at h3
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma min_small {x : ℤ} (hm : x % 4 = 3) (hb : x.natAbs ≤ 32768)
    (h : ∀ n : ℕ, x.natAbs ≤ (collatz^[n] x).natAbs) :
    x = -1 ∨ x = -5 ∨ x = -17 := by
  let desc := fun b : ℕ => Nat.rec (motive := fun _ => ℤ → Bool)
    (fun _ => false) (fun _ prev z => decide (z.natAbs < b) || prev (collatz z))
  have hc : ∀ j : ℕ, j < 16 → ((List.range 1024).all fun i =>
      let z := 4 * ((1024 * j + i : ℕ) : ℤ) - 32765
      decide (z = -1 ∨ z = -5 ∨ z = -17) || desc z.natAbs 210 z) = true := by
    intro j hj
    interval_cases j <;> decide +kernel
  have hd : ∀ k i : ℕ, desc x.natAbs k (collatz^[i] x) = false := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro i
      change (decide ((collatz^[i] x).natAbs < x.natAbs) ||
        desc x.natAbs k (collatz (collatz^[i] x))) = false
      rw [← iterate_succ_apply' collatz, ih, decide_eq_false (h i).not_gt]
      rfl
  let k := ((x + 32765) / 4).toNat
  have hk : k < 16384 := by unfold k; omega
  have he : 4 * (k : ℤ) - 32765 = x := by unfold k; omega
  have ht := List.all_eq_true.mp (hc (k / 1024) (by omega)) (k % 1024)
    (List.mem_range.mpr (by omega))
  have hd' : desc x.natAbs 210 x = false := hd 210 0
  simpa only [Nat.div_add_mod, he, hd', Bool.or_false, decide_eq_true_eq] using ht

lemma small_period {x : ℤ} (hx : x ∈ periodicPts collatz)
    (h : ∀ n : ℕ, x.natAbs ≤ (collatz^[n] x).natAbs) (hb : x.natAbs ≤ 32768) :
    minimalPeriod collatz x ∈ ({1, 2, 3, 5, 18} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hz : x = 0
  · subst x
    exact Or.inl (period_one (by decide))
  by_cases hu : x = 1
  · subst x
    exact Or.inr (Or.inr (Or.inl (certify 1 3 (by decide) hx (by decide) (by decide))))
  rcases min_small (min_mod hz hu h) hb h with rfl | rfl | rfl
  · exact Or.inr (Or.inl (certify (-1) 2 (by decide) hx (by decide) (by decide)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (certify (-5) 5 (by decide) hx (by decide) (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (certify (-17) 18 (by decide) hx (by decide) (by decide)))))

/- Start the cyclic word where e times the odd count minus o times the
halving count is smallest. Every prefix then has nonnegative discrepancy. -/

lemma least_rotation (x : ℤ) (hx : x ∈ periodicPts collatz) (e o : ℕ)
    (hlen : e + o = minimalPeriod collatz x)
    (hc : o = ((range (e+o)).filter fun j => collatz^[j] x % 2 ≠ 0).card) :
    ∃ y : ℤ, collatz^[e+o] y = y ∧
      (∀ n : ℕ, n ≤ e+o →
        o * n ≤ (e+o) * ((range n).filter fun j => collatz^[j] y % 2 ≠ 0).card) ∧
      o = ((range (e+o)).filter fun j => collatz^[j] y % 2 ≠ 0).card ∧
      ∃ i : ℕ, y = collatz^[i] x := by
  let p := e+o
  let w := fun i : ℕ => if collatz^[i] x % 2 ≠ 0 then (1:ℕ) else 0
  let a := fun k : ℕ => ∑ i ∈ range k, w i
  have hp : 0 < p := by unfold p; rw [hlen]; exact minimalPeriod_pos_of_mem_periodicPts hx
  have ha : a p = o := by unfold a w p; rw [sum_boole]; exact hc.symm
  have hper : ∀ i : ℕ, a (p+i) = o + a i := by
    intro i
    unfold a
    rw [sum_range_add, show (∑ j ∈ range p, w j) = o from ha]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold w p
    rw [add_comm (e+o), iterate_add_apply, hlen, iterate_minimalPeriod]
  let d := fun i : ℕ => (p:ℤ) * a i - (o:ℤ) * i
  obtain ⟨b,hb,hmin⟩ := exists_min_image (range p) d ⟨0,mem_range.mpr hp⟩
  have hb' := mem_range.mp hb
  have hrot : ∀ n : ℕ, a (b+n) =
      a b + ((range n).filter fun j => collatz^[j] (collatz^[b] x) % 2 ≠ 0).card := by
    intro n
    unfold a
    rw [sum_range_add, card_filter]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold w
    rw [add_comm b, iterate_add_apply]
  refine ⟨collatz^[b] x, ?_, ?_, ?_, b, rfl⟩
  · rw [← iterate_add_apply, add_comm (e+o), iterate_add_apply, hlen, iterate_minimalPeriod]
  · intro n hn
    have h : d b ≤ d (b+n) := by
      by_cases hlt : b+n < p
      · exact hmin _ (mem_range.mpr hlt)
      · have hmin' := hmin (b+n-p) (mem_range.mpr (by change n ≤ p at hn; omega))
        have he : b+n = p + (b+n-p) := by omega
        conv_rhs => rw [he]
        unfold d
        rw [hper]
        push_cast
        unfold d at hmin'
        linarith
    unfold d at h
    rw [hrot n] at h
    push_cast at h
    change o*n ≤ p * _
    zify
    linarith
  · have h := hrot p
    rw [add_comm b, hper] at h
    change o = ((range p).filter fun j => collatz^[j] (collatz^[b] x) % 2 ≠ 0).card
    omega

/- Record the number of halvings preceding each odd step. Appending an
odd step multiplies the old weight by 3 and adds the new power of two. -/

lemma add_bit (A : Finset ℕ) (e : ℕ) (ha : ∀ i ∈ A, i < e) :
    (∑ i ∈ insert e A, (3:ℤ) ^ ((insert e A).filter (i < ·)).card * 2^i) =
    2^e + 3 * ∑ i ∈ A, (3:ℤ) ^ (A.filter (i < ·)).card * 2^i := by
  have he : e ∉ A := fun h => (ha e h).false
  have hm : ((insert e A).filter (e < ·)) = ∅ := by
    ext i
    simp only [mem_filter, mem_insert, notMem_empty, iff_false]
    rintro ⟨rfl | hi, lt⟩
    · omega
    · exact (ha i hi).not_gt lt
  rw [sum_insert he, hm, card_empty, pow_zero, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [filter_insert, if_pos (ha i hi), card_insert_of_notMem (fun h => he (mem_filter.mp h).1),
      pow_succ]
  ring

lemma trace_orbit (x : ℤ) (E O n : ℕ)
    (hbal : ∀ m : ℕ, m ≤ n → O*m ≤ (E+O) * ((range m).filter fun j => collatz^[j] x % 2 ≠ 0).card) :
    ∃ (e : ℕ) (A : Finset ℕ),
      e + A.card = n ∧
      A.card = ((range n).filter fun j => collatz^[j] x % 2 ≠ 0).card ∧
      (∀ i ∈ A, i ≤ e) ∧
      (collatz^[n] x % 2 ≠ 0 → ∀ i ∈ A, i < e) ∧
      (x % 2 ≠ 0 → n ≠ 0 → 0 ∈ A) ∧
      (∀ i ∈ A, i * O ≤ E * (A.filter (· < i)).card) ∧
      (2:ℤ)^e * collatz^[n] x = 3^A.card * x +
        ∑ i ∈ A, (3:ℤ) ^ (A.filter (i < ·)).card * 2^i := by
  induction n with
  | zero => exact ⟨0, ∅, by simp⟩
  | succ n ih =>
    obtain ⟨e,A,hlen,hcard,hb,he,hzero,hpre,h⟩ := ih (fun m hm => hbal m (by omega))
    rw [range_add_one, filter_insert]
    have hn : n ∉ (range n).filter (fun j => collatz^[j] x % 2 ≠ 0) := by simp
    by_cases hz : collatz^[n] x % 2 = 0
    · rw [if_neg (not_not.mpr hz), iterate_succ_apply', collatz, if_pos hz]
      refine ⟨e+1, A, by omega, hcard, ?_, ?_, ?_, hpre, ?_⟩
      · exact fun i hi => Nat.le_succ_of_le (hb i hi)
      · exact fun _ i hi => Nat.lt_succ_of_le (hb i hi)
      · intro ho _
        exact hzero ho (by rintro rfl; exact ho hz)
      · rw [pow_succ, mul_assoc, show 2 * (collatz^[n] x / 2) = collatz^[n] x by omega, h]
    · have hlt := he hz
      have he' : e ∉ A := fun hi => (hlt e hi).false
      rw [if_pos hz, card_insert_of_notMem hn, iterate_succ_apply', collatz, if_neg hz]
      refine ⟨e, insert e A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem he']; omega
      · rw [card_insert_of_notMem he', hcard]
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact le_rfl
        · exact hb i hi
      · intro hh; omega
      · intro ho _
        rcases eq_or_ne n 0 with hn0 | hn0
        · exact mem_insert.mpr (.inl (by omega))
        · exact mem_insert_of_mem (hzero ho hn0)
      · intro i hi
        rw [filter_insert, if_neg (show ¬e < i by
          rcases mem_insert.mp hi with rfl | hi
          · exact lt_irrefl _
          · exact (hlt i hi).not_gt)]
        rcases mem_insert.mp hi with rfl | hi
        · rw [filter_true_of_mem hlt]
          have ht := hbal n (by omega)
          rw [← hcard, ← hlen] at ht
          linarith
        · exact hpre i hi
      · rw [add_bit A e hlt, card_insert_of_notMem he', pow_succ]
        linear_combination 3 * h

/- Outside the finite interval each odd step changes the magnitude by a
factor between 98303/32768 and 98305/32768. Compare with neighboring
fractions 84/53 and 401/253, and with 485/306 on the negative side. -/

lemma growth (x : ℤ) (hb : ∀ i : ℕ, 32768 < (collatz^[i] x).natAbs)
    (n e o : ℕ) (hlen : e + o = n)
    (hc : o = ((range n).filter fun j => collatz^[j] x % 2 ≠ 0).card) :
    (98303:ℤ)^o * |x| ≤ 32768^o * 2^e * |collatz^[n] x| ∧
    (32768:ℤ)^o * 2^e * |collatz^[n] x| ≤ 98305^o * |x| := by
  induction n generalizing e o with
  | zero =>
    obtain rfl : e = 0 := by omega
    obtain rfl : o = 0 := by omega
    simp
  | succ n ih =>
    have h1 := hb n
    rw [range_add_one, filter_insert] at hc
    by_cases hz : collatz^[n] x % 2 = 0
    · rw [if_neg (not_not.mpr hz)] at hc
      have he := card_filter_le (range n) (fun j => collatz^[j] x % 2 ≠ 0)
      rw [card_range] at he
      cases e with
      | zero => omega
      | succ e =>
        have hq : 2 * |collatz^[n] x / 2| = |collatz^[n] x| := by
          rcases le_total 0 (collatz^[n] x) with hp | hp
          · rw [abs_of_nonneg (by omega : 0 ≤ collatz^[n] x / 2), abs_of_nonneg hp]; omega
          · rw [abs_of_nonpos (by omega : collatz^[n] x / 2 ≤ 0), abs_of_nonpos hp]; omega
        rw [iterate_succ_apply', collatz, if_pos hz, pow_succ (2:ℤ),
            ← mul_assoc, mul_assoc (_ * (2:ℤ)^e), hq]
        exact ih e o (by omega) hc
    · rw [if_pos hz, card_insert_of_notMem (by simp)] at hc
      cases o with
      | zero => omega
      | succ o =>
        obtain ⟨hlo,hhi⟩ := ih e o (by omega) (by omega)
        have hh : 98303 * |collatz^[n] x| ≤ 32768 * |3 * collatz^[n] x + 1| ∧
            32768 * |3 * collatz^[n] x + 1| ≤ 98305 * |collatz^[n] x| := by
          rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
          omega
        rw [iterate_succ_apply', collatz, if_neg hz, pow_succ, pow_succ, pow_succ]
        constructor
        · linear_combination 98303 * hlo + (32768^o * 2^e) * hh.1
        · linear_combination 98305 * hhi + (32768^o * 2^e) * hh.2

lemma farey (o e : ℕ) (hp : o ≠ 0)
    (hlo : (98303:ℤ)^o ≤ 32768^o * 2^e) (hhi : (32768:ℤ)^o * 2^e ≤ 98305^o) :
    84 * o < 53 * e ∧ 253 * e < 401 * o ∧ 306 ≤ o ∧ 485 ≤ e := by
  have h1 : 84 * o < 53 * e := by
    have hlow : ((32768:ℤ)^53 * 2^84)^o < (32768^o * 2^e)^53 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (b := (98303:ℤ)^53) (by decide) (by positivity) hp)
        (by rw [← pow_mul, mul_comm, pow_mul]; gcongr)
    simp only [mul_pow, ← pow_mul, mul_comm 53 o, mul_comm e 53] at hlow
    exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℤ))).mp
      (lt_of_mul_lt_mul_left hlow (by positivity))
  have h2 : 253 * e < 401 * o := by
    have hhigh : ((32768:ℤ)^o * 2^e)^253 < (32768^253 * 2^401)^o :=
      lt_of_le_of_lt (b := ((98305:ℤ)^253)^o) (by rw [← pow_mul, mul_comm 253 o, pow_mul]; gcongr)
        (pow_lt_pow_left₀ (by decide +kernel) (by positivity) hp)
    simp only [mul_pow, ← pow_mul, mul_comm o 253, mul_comm e 253] at hhigh
    exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℤ))).mp
      (lt_of_mul_lt_mul_left hhigh (by positivity))
  exact ⟨h1,h2,by omega,by omega⟩

lemma negative_count {o e : ℕ} (ho : o ≠ 0) (hc : 84 * o < 53 * e) (hs : (2:ℤ)^e < 3^o) :
    359 ≤ o ∧ 569 ≤ e := by
  have h : 306 * e < 485 * o := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℤ))).mp
    rw [mul_comm 306 e, pow_mul, pow_mul]
    calc
      _ < ((3:ℤ)^o)^306 := by gcongr
      _ < _ := by
        rw [← pow_mul, mul_comm o 306, pow_mul]
        exact pow_lt_pow_left₀ (by decide +kernel) (by positivity) ho
  constructor <;> omega

/- F compresses an odd step with the following halving. J counts odd
inputs among the first k compressed steps. Lifting by 2^k fixes those
parities and switches the next one. This gives an exact weighted count
of odd inputs in each consecutive block of length 2^k. -/

section Shortcut

variable (F : ℤ → ℤ) (J : ℕ → ℤ → ℕ)
  (hf : ∀ z, 2 * F z = if z % 2 = 0 then z else 3*z+1)
  (h0 : ∀ z, J 0 z = 0)
  (hj : ∀ k z, J (k+1) z = J k z + if F^[k] z % 2 = 0 then 0 else 1)

include hf h0 hj

lemma shift_code (k : ℕ) (x y : ℤ) (d : ℤ) (hd : d % 2 = 1)
    (he : y - x = d * 2^k) :
    J k y = J k x ∧ (F^[k] y - F^[k] x) % 2 = 1 := by
  suffices J k y = J k x ∧ F^[k] y - F^[k] x = 3^(J k x) * d by
    refine ⟨this.1, ?_⟩
    rw [this.2, ← Int.odd_iff]
    exact ((show Odd (3:ℤ) by norm_num [Int.odd_iff]).pow).mul (Int.odd_iff.mpr hd)
  have hh : ∀ n : ℕ, n ≤ k → J n y = J n x ∧
      F^[n] y - F^[n] x = 3^(J n x) * d * 2^(k-n) := by
    intro n
    induction n with
    | zero => intro _; simp [h0, he]
    | succ n ih =>
      intro hn
      obtain ⟨hj', hr⟩ := ih (by omega)
      rw [show k - n = k - (n+1) + 1 by omega, pow_succ, ← mul_assoc] at hr
      have heq : F^[n] y % 2 = F^[n] x % 2 := by omega
      rw [hj, hj n x, hj', heq, iterate_succ_apply', iterate_succ_apply']
      refine ⟨rfl, ?_⟩
      have hx := hf (F^[n] x)
      have hy := hf (F^[n] y)
      rw [heq] at hy
      split_ifs at hx hy ⊢ with hp
      · rw [add_zero]; omega
      · rw [pow_succ]
        linarith only [hx, hy, hr]
  simpa using hh k le_rfl

lemma code_error (k : ℕ) (x : ℤ) :
    4 * |2^k * F^[k] x - 3^(J k x) * x| ≤ (3^(J k x) - 1) * 2^k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hj, iterate_succ_apply', pow_succ (2:ℤ), mul_assoc, hf]
    split_ifs
    · rw [add_zero, ← mul_assoc (_ - 1)]
      have hz : 0 ≤ (3^(J k x) - 1 : ℤ) * 2^k := by
        have : (1:ℤ) ≤ 3^(J k x) := one_le_pow₀ (by decide)
        exact mul_nonneg (sub_nonneg.mpr this) (by positivity)
      linarith
    · rw [pow_succ (3:ℤ), show 2^k * (3 * F^[k] x + 1) - 3^J k x * 3 * x =
           3 * (2^k * F^[k] x - 3^J k x * x) + 2^k by ring]
      have h := abs_add_le (3 * (2^k * F^[k] x - 3^J k x * x)) (2^k)
      rw [abs_mul, abs_of_pos (by decide : (0:ℤ) < 3), abs_of_pos (by positivity : (0:ℤ)<2^k)] at h
      have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (by decide : (1:ℤ) ≤ 3) (n:=J k x))
        (by positivity : (0:ℤ) ≤ 2^k)
      linarith

lemma parity_moment (k : ℕ) (a : ℤ) :
    (∑ i ∈ range (2^(k+1)), if (a+i) % 2 ≠ 0 then (26/15 : ℝ)^J (k+1) (a+i) else 0) =
    26/15 * (41/15 : ℝ)^k := by
  induction k with
  | zero =>
    rw [show 2^(0+1) = (2:ℕ) by rfl, sum_range_succ, sum_range_succ]
    simp only [hj, h0, iterate_zero_apply, sum_range_zero, Nat.cast_zero, Nat.cast_one, add_zero]
    by_cases ha : a % 2 = 0
    · have hb : (a + 1) % 2 ≠ 0 := by omega
      simp [ha, hb]
    · have hb : (a + 1) % 2 = 0 := by omega
      simp [ha, hb]
  | succ k ih =>
    rw [pow_succ (2:ℕ) (k+1), mul_two, sum_range_add, ← sum_add_distrib,
      pow_succ (41/15 : ℝ), ← mul_assoc, ← ih, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    let x := a + (i:ℤ)
    let y := a + (2^(k+1) + (i:ℤ))
    have hd : y - x = 1 * (2:ℤ)^(k+1) := by unfold y x; ring
    have he : y % 2 = x % 2 := by rw [pow_succ] at hd; omega
    obtain ⟨hc,hp⟩ := shift_code F J hf h0 hj (k+1) x y 1 (by decide) hd
    change (if x % 2 ≠ 0 then (26/15 : ℝ)^J (k+1+1) x else 0) +
        (if y % 2 ≠ 0 then (26/15 : ℝ)^J (k+1+1) y else 0) =
        (if x % 2 ≠ 0 then (26/15 : ℝ)^J (k+1) x else 0) * (41/15)
    rw [he, hj, hj (k+1) y, hc]
    split_ifs <;> first | omega | (simp only [add_zero, pow_succ]; ring)

/- For 2^k ≤ |x| < 2^(k+1), the endpoint has magnitude strictly between
3/4 and 9/4 times 3^J. Different values of J give disjoint intervals. -/
lemma band_image (x : ℤ) (k : ℕ) (hl : (2:ℤ)^k ≤ |x|) (hu : |x| < 2^(k+1)) :
    3 * (3:ℤ)^(J k x) < 4 * |F^[k] x| ∧ 4 * |F^[k] x| < 9 * 3^(J k x) := by
  have h := code_error F J hf h0 hj k x
  have h1 := abs_sub_abs_le_abs_sub (2^k * F^[k] x) (3^(J k x) * x)
  have h2 := abs_sub_abs_le_abs_sub (3^(J k x) * x) (2^k * F^[k] x)
  rw [abs_sub_comm (3^J k x * x)] at h2
  have hp : (0:ℤ) < 2^k := by positivity
  have hq : (0:ℤ) < 3^(J k x) := by positivity
  rw [abs_mul (2^k : ℤ), abs_mul (3^(J k x)), abs_of_pos hp, abs_of_pos hq] at h1 h2
  rw [pow_succ] at hu
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h2, h, hp, mul_le_mul_of_nonneg_left hl hq.le]
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h1, h, hp, mul_lt_mul_of_pos_left hu hq]

lemma shortcut_count (x : ℤ) (k : ℕ) :
    collatz^[k + J k x] x = F^[k] x ∧
    (∑ i ∈ range (k + J k x), if collatz^[i] x % 2 = 0 then 0 else 1) = J k x := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    obtain ⟨hi,hs⟩ := ih
    rw [hj, iterate_succ_apply' F]
    have he := hf (F^[k] x)
    by_cases hz : F^[k] x % 2 = 0
    · rw [if_pos hz] at he ⊢
      rw [show k+1+(J k x+0) = k + J k x + 1 by omega, sum_range_succ, iterate_succ_apply',
        hs, hi, if_pos hz, collatz, if_pos hz]
      exact ⟨by omega, by omega⟩
    · rw [if_neg hz] at he ⊢
      rw [show k+1+(J k x+1) = k + J k x + 1 + 1 by omega,
          sum_range_succ, sum_range_succ, iterate_succ_apply',
          iterate_succ_apply' collatz (k + J k x), hs, hi, if_neg hz]
      simp only [collatz, if_neg hz, if_pos (show (3 * F^[k] x + 1) % 2 = 0 by omega)]
      exact ⟨by omega, trivial⟩

/- Equal endpoints force the same count. If one path were longer, its
extra prefix would contain its odd start, contradicting that count. -/
lemma same_image {x y : ℤ} {k l : ℕ}
    (hx : x ∈ periodicPts collatz) (hy : y ∈ periodicPts collatz)
    (ho : x % 2 ≠ 0)
    (hc : J k x = J l y) (h : F^[k] x = F^[l] y) (hle : l ≤ k) :
    x = y := by
  obtain ⟨hx1,hx2⟩ := shortcut_count F J hf h0 hj x k
  obtain ⟨hy1,hy2⟩ := shortcut_count F J hf h0 hj y l
  have hn : k + J k x = (k-l) + (l + J l y) := by omega
  have hp : collatz^[k-l] x = y := by
    apply ((bijOn_periodicPts collatz).iterate (l + J l y)).injOn
        (((bijOn_periodicPts collatz).iterate (k-l)).mapsTo hx) hy
    rw [← iterate_add_apply, add_comm, ← hn, hx1, hy1, h]
  rcases eq_or_lt_of_le hle with he | hl
  · rwa [he, Nat.sub_self, iterate_zero_apply] at hp
  rw [hn, sum_range_add] at hx2
  have hs : 0 < ∑ i ∈ range (k-l), if collatz^[i] x % 2 = 0 then (0:ℕ) else 1 := by
    apply sum_pos' (by intros; omega)
    exact ⟨0, mem_range.mpr (by omega), by simp [ho]⟩
  have ht : (∑ i ∈ range (l+J l y), if collatz^[k-l+i] x % 2 = 0 then (0:ℕ) else 1) = J l y := by
    simp only [add_comm (k-l), iterate_add_apply, hp, hy2]
  omega

lemma band_injective {x y : ℤ} (hx : x ∈ periodicPts collatz) (hy : y ∈ periodicPts collatz)
    (ho : x % 2 ≠ 0) (ho' : y % 2 ≠ 0)
    (h : F^[Nat.log 2 x.natAbs] x = F^[Nat.log 2 y.natAbs] y) :
    x = y := by
  have band : ∀ z : ℤ, z % 2 ≠ 0 →
      3 * (3:ℤ)^(J (Nat.log 2 z.natAbs) z) < 4 * |F^[Nat.log 2 z.natAbs] z| ∧
      4 * |F^[Nat.log 2 z.natAbs] z| < 9 * 3^(J (Nat.log 2 z.natAbs) z) := by
    intro z hz
    apply band_image F J hf h0 hj z <;> rw [← Int.natCast_natAbs]
    · exact_mod_cast Nat.pow_log_le_self 2 (show z.natAbs ≠ 0 by omega)
    · exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) z.natAbs
  obtain ⟨xl,xu⟩ := band x ho
  obtain ⟨yl,yu⟩ := band y ho'
  rw [h] at xl xu
  have hc : J (Nat.log 2 x.natAbs) x = J (Nat.log 2 y.natAbs) y := by
    rcases lt_trichotomy (J (Nat.log 2 x.natAbs) x) (J (Nat.log 2 y.natAbs) y) with hlt|he|hgt
    · have hp := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (Nat.succ_le_of_lt hlt)
      rw [pow_succ] at hp
      linarith
    · exact he
    · have hp := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (Nat.succ_le_of_lt hgt)
      rw [pow_succ] at hp
      linarith
  rcases le_total (Nat.log 2 y.natAbs) (Nat.log 2 x.natAbs) with hl | hl
  · exact same_image F J hf h0 hj hx hy ho hc h hl
  · exact (same_image F J hf h0 hj hy hx ho' hc.symm h.symm hl).symm

/- Charge part of 1/x to the endpoint and bound the remainder by a
weight whose sum over the dyadic bands decays geometrically. -/
omit hf h0 hj in
lemma majorize (x y : ℝ) (k j : ℕ) (hx : (2:ℝ)^k ≤ x)
    (hy : 0 < y) (hb : 4 * y < 9 * 3^j) :
    1 / x ≤ 1 / (6*y) + (3/2) * (26/15:ℝ)^j / (280/99)^k := by
  let u : ℝ := 3/2 * (26/15)^j / (140/99)^k
  have hu : 0 < u := by unfold u; positivity
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hh : y ≤ u^2 * x := by
    calc
      y ≤ (3/2)^2 * 3^j := by linarith
      _ ≤ (3/2)^2 * ((26/15)^2)^j := by gcongr; norm_num
      _ ≤ u^2 * x := by
        unfold u
        rw [div_pow _ ((140/99:ℝ)^k), mul_pow, ← pow_mul (26/15:ℝ) j 2, mul_comm j 2, pow_mul, ← pow_mul (140/99:ℝ),
          mul_comm k 2, pow_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr
        exact (pow_le_pow_left₀ (by positivity) (by norm_num : (140/99:ℝ)^2 ≤ 2) k).trans hx
  calc
    1 / x ≤ 1 / (6 * (u^2*x)) + u/x := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg (3*u - 2)) (show 0 ≤ 3*u + 1 by positivity)]
    _ ≤ _ := by
      apply add_le_add
      · gcongr
      · unfold u
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        rw [show (280/99 : ℝ) = (140/99) * 2 by norm_num, mul_pow]
        gcongr

lemma count_band (S : Finset ℤ) (k : ℕ) (a : ℤ)
    (hs : ∀ x ∈ S, x % 2 ≠ 0 ∧ a ≤ x ∧ x < a + 2^(k+1)) :
    (∑ x ∈ S, (26/15:ℝ)^J (k+1) x) ≤ 26/15 * (41/15:ℝ)^k := by
  rw [← parity_moment F J hf h0 hj k a]
  let g := fun x : ℤ => (x-a).toNat
  have he : ∀ x ∈ S, a + (g x : ℤ) = x := by
    intro x hx
    have := hs x hx
    unfold g
    omega
  have hin : Set.InjOn g S := by
    intro x hx y hy h
    exact (he x hx).symm.trans (by rw [h, he y hy])
  have hsub : S.image g ⊆ range (2^(k+1)) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have hlt := (hs x hx).2.2
    rw [mem_range]
    have hh : (g x:ℤ) < 2^(k+1) := by have := he x hx; omega
    exact_mod_cast hh
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_image hin]
    apply le_of_eq
    apply sum_congr rfl
    intro x hx
    rw [he x hx, if_pos (hs x hx).1]
  · intro i _ _
    split <;> positivity

lemma moment_sum (S : Finset ℤ) (hs : ∀ x ∈ S, x % 2 ≠ 0 ∧ 32768 < x.natAbs)
    (hsg : (∀ x ∈ S, 0 < x) ∨ (∀ x ∈ S, x < 0)) :
    (∑ x ∈ S, (3/2:ℝ) * (26/15)^J (Nat.log 2 x.natAbs) x /
      (280/99)^(Nat.log 2 x.natAbs)) ≤ 17 := by
  let g := fun x : ℤ => Nat.log 2 x.natAbs - 15
  let N := S.sup g + 1
  let c : ℝ := 3/2 * (26/15) * (41/15)^14 / (280/99)^15
  let r : ℝ := (41/15) / (280/99)
  have hmem : ∀ x ∈ S, g x ∈ range N := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (le_sup hx))
  have hlog : ∀ x ∈ S, Nat.log 2 x.natAbs = 14 + g x + 1 := by
    intro x hx
    have hz := (hs x hx).2
    have hl : 15 ≤ Nat.log 2 x.natAbs :=
      Nat.le_log_of_pow_le (by decide) (show 2^15 ≤ x.natAbs by omega)
    unfold g
    omega
  rw [← sum_fiberwise_of_maps_to hmem]
  refine le_trans (b := ∑ t ∈ range N, c * r^t) (sum_le_sum ?_) ?_
  · intro t _
    let k := 14 + t
    let A := S.filter fun x => g x = t
    have ha : ∀ x ∈ A, x ∈ S ∧ Nat.log 2 x.natAbs = k+1 := by
      intro x hx
      obtain ⟨hm,he⟩ := mem_filter.mp hx
      exact ⟨hm, by rw [hlog x hm, he]⟩
    have hb : ∀ x ∈ A, x % 2 ≠ 0 ∧ (2:ℤ)^(k+1) ≤ |x| ∧ |x| < 2^(k+1) * 2 := by
      intro x hx
      obtain ⟨hm,he⟩ := ha x hx
      obtain ⟨ho,hi⟩ := hs x hm
      refine ⟨ho, ?_⟩
      rw [← he, ← Int.natCast_natAbs, ← pow_succ]
      exact_mod_cast And.intro (Nat.pow_log_le_self 2 (show x.natAbs ≠ 0 by omega))
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.natAbs)
    have hh : ∃ a : ℤ, ∀ x ∈ A, x % 2 ≠ 0 ∧ a ≤ x ∧ x < a + 2^(k+1) := by
      rcases hsg with hp|hn
      · refine ⟨2^(k+1), fun x hx => ?_⟩
        have h := hb x hx
        rw [abs_of_pos (hp x (ha x hx).1)] at h
        omega
      · refine ⟨1 - 2^(k+1)*2, fun x hx => ?_⟩
        have h := hb x hx
        rw [abs_of_neg (hn x (ha x hx).1)] at h
        omega
    obtain ⟨a,hpa⟩ := hh
    calc
      _ = (3/2:ℝ) * (∑ x ∈ A, (26/15:ℝ)^J (k+1) x) / (280/99)^(k+1) := by
        rw [mul_sum, sum_div]
        exact sum_congr rfl (fun x hx => by rw [(ha x hx).2])
      _ ≤ 3/2 * (26/15 * (41/15:ℝ)^k) / (280/99)^(k+1) := by
        gcongr
        exact count_band F J hf h0 hj A k a hpa
      _ = c * r^t := by
        unfold c r k
        rw [show 14+t+1 = 15+t by omega, pow_add, pow_add, div_pow (41/15:ℝ) (280/99) t]
        ring
  · rw [← mul_sum, geom_sum_eq (by unfold r; norm_num : r ≠ 1)]
    unfold c r
    norm_num
    linarith only [show 0 ≤ (1353/1400:ℝ)^N by positivity]

/- The odd starts have distinct endpoints in the orbit. The even terms
contribute at most half the total reciprocal mass by the halving rule. -/
lemma reciprocal_mass (P : Finset ℤ)
    (hp : ∀ x ∈ P, x ∈ periodicPts collatz)
    (ht : ∀ x ∈ P, collatz x ∈ P)
    (hb : ∀ x ∈ P, 32768 < x.natAbs)
    (hsg : (∀ x ∈ P, 0 < x) ∨ (∀ x ∈ P, x < 0)) :
    (∑ x ∈ P with x % 2 ≠ 0, (1:ℝ) / x.natAbs) ≤ 26 := by
  let S := P.filter fun x => x % 2 ≠ 0
  let w := fun z : ℤ => (1:ℝ) / z.natAbs
  let g := fun z : ℤ => F^[Nat.log 2 z.natAbs] z
  have hw : ∀ z, 0 ≤ w z := by intro z; unfold w; positivity
  have hu : ∀ (A : Finset ℤ) (u : ℤ → ℤ), (∀ z ∈ A, u z ∈ P) → Set.InjOn u A →
      (∑ z ∈ A, w (u z)) ≤ ∑ z ∈ P, w z := by
    intro A u hm hi
    rw [← sum_image hi]
    apply sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm)
    exact fun z _ _ => hw z
  have ht' := hu P collatz ht (fun x hx y hy he =>
    (bijOn_periodicPts collatz).injOn (hp x hx) (hp y hy) he)
  have hhalf : (∑ z ∈ P, w z) ≤ 2 * ∑ z ∈ S, w z := by
    have hh : (∑ z ∈ P, 2 * w z) ≤
        ∑ z ∈ P, (w (collatz z) + 2 * (if z % 2 ≠ 0 then w z else 0)) := by
      refine sum_le_sum fun z hz => ?_
      by_cases h : z % 2 = 0
      · rw [if_neg (not_not.mpr h), mul_zero, add_zero]
        have he : z.natAbs = 2 * (collatz z).natAbs := by rw [collatz, if_pos h]; omega
        unfold w
        rw [he]
        push_cast
        exact le_of_eq (by ring)
      · rw [if_pos h]
        exact le_add_of_nonneg_left (hw _)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter] at hh
    unfold S
    linarith only [hh, ht']
  have hm : ∀ z ∈ S, g z ∈ P := by
    intro z hz
    unfold g
    rw [← (shortcut_count F J hf h0 hj z _).1]
    have hall : ∀ i : ℕ, collatz^[i] z ∈ P := by
      intro i
      induction i with
      | zero => exact (mem_filter.mp hz).1
      | succ i ih => rw [iterate_succ_apply']; exact ht _ ih
    exact hall _
  have hi : Set.InjOn g S := by
    intro x hx y hy he
    obtain ⟨hpx, hox⟩ := mem_filter.mp hx
    obtain ⟨hpy, hoy⟩ := mem_filter.mp hy
    exact band_injective F J hf h0 hj (hp x hpx) (hp y hpy) hox hoy he
  have hgi := (hu S g hm hi).trans hhalf
  have hms := moment_sum F J hf h0 hj S
    (fun x hx => ⟨(mem_filter.mp hx).2, hb x (mem_filter.mp hx).1⟩)
    (hsg.imp (fun h x hx => h x (mem_filter.mp hx).1) (fun h x hx => h x (mem_filter.mp hx).1))
  have hmaj : (∑ z ∈ S, w z) ≤ ∑ z ∈ S,
      (w (g z) / 6 + (3/2:ℝ) * (26/15)^J (Nat.log 2 z.natAbs) z / (280/99)^(Nat.log 2 z.natAbs)) := by
    refine sum_le_sum fun z hz => ?_
    have h1 := hb z (mem_filter.mp hz).1
    have h2 := hb (g z) (hm z hz)
    have hl := Nat.pow_log_le_self 2 (show z.natAbs ≠ 0 by omega)
    have hu' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z.natAbs
    have hu'' := (band_image F J hf h0 hj z (Nat.log 2 z.natAbs)
      (by rw [← Int.natCast_natAbs]; exact_mod_cast hl)
      (by rw [← Int.natCast_natAbs]; exact_mod_cast hu')).2
    rw [← Int.natCast_natAbs] at hu''
    unfold w
    rw [div_div, mul_comm _ (6:ℝ)]
    apply majorize
    · exact_mod_cast hl
    · exact_mod_cast (show 0 < (g z).natAbs by omega)
    · unfold g; exact_mod_cast hu''
  rw [sum_add_distrib, ← sum_div] at hmaj
  change (∑ z ∈ S, w z) ≤ 26
  linarith only [hgi, hmaj, hms]

end Shortcut

lemma orbit_mass (x : ℤ) (hx : x ∈ periodicPts collatz)
    (hb : ∀ n : ℕ, 32768 < (collatz^[n] x).natAbs) :
    (∑ i ∈ range (minimalPeriod collatz x) with collatz^[i] x % 2 ≠ 0,
      (1 : ℝ) / (collatz^[i] x).natAbs) ≤ 26 := by
  let F : ℤ → ℤ := fun z => if z % 2 = 0 then z/2 else (3*z+1)/2
  let J := fun k (z : ℤ) => ∑ i ∈ range k, if F^[i] z % 2 = 0 then (0:ℕ) else 1
  have hf : ∀ z, 2 * F z = if z % 2 = 0 then z else 3*z+1 := by
    intro z
    unfold F
    split <;> omega
  have h0 : ∀ z, J 0 z = 0 := by simp [J]
  have hj : ∀ k z, J (k+1) z = J k z + if F^[k] z % 2 = 0 then 0 else 1 := by
    intro k z; exact sum_range_succ _ _
  let p := minimalPeriod collatz x
  let f := fun i : ℕ => collatz^[i] x
  let P := (range p).image f
  have hi : Set.InjOn f (range p : Finset ℕ) := by
    intro i hi j hj he
    exact iterate_injOn_Iio_minimalPeriod (mem_range.mp hi) (mem_range.mp hj) he
  have hp : ∀ z ∈ P, z ∈ periodicPts collatz := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact ((bijOn_periodicPts collatz).iterate i).mapsTo hx
  have ht : ∀ z ∈ P, collatz z ∈ P := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(i+1)%p, mem_range.mpr (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hx)), ?_⟩
    unfold f p
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have hb' : ∀ z ∈ P, 32768 < z.natAbs := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hb i
  have hsign : (∀ z ∈ P, 0 < z) ∨ (∀ z ∈ P, z < 0) := by
    have hz : 32768 < x.natAbs := hb 0
    rcases lt_or_ge 0 x with h | h
    · left
      intro z hm
      obtain ⟨i,hi0,rfl⟩ := mem_image.mp hm
      clear hm hi0
      unfold f
      induction i with
      | zero => exact h
      | succ i ih => rw [iterate_succ_apply', collatz]; split <;> omega
    · right
      intro z hm
      obtain ⟨i,hi0,rfl⟩ := mem_image.mp hm
      clear hm hi0
      unfold f
      induction i with
      | zero => simp; omega
      | succ i ih => rw [iterate_succ_apply', collatz]; split <;> omega
  have hres := reciprocal_mass F J hf h0 hj P hp ht hb' hsign
  unfold P at hres
  rw [sum_filter, sum_image hi] at hres
  rw [sum_filter]
  exact hres

lemma log_step (x : ℤ) (hx : 32768 < x.natAbs) :
    |Real.log (collatz x).natAbs - Real.log x.natAbs + Real.log 2 -
      (if x % 2 ≠ 0 then Real.log 3 + Real.log 2 else 0)| ≤
      (17/50:ℝ) * (if x % 2 ≠ 0 then 1 / (x.natAbs:ℝ) else 0) := by
  by_cases he : x % 2 = 0
  · have ht : x.natAbs = 2 * (collatz x).natAbs := by rw [collatz, if_pos he]; omega
    have hp : 0 < ((collatz x).natAbs:ℝ) := by exact_mod_cast (show 0 < (collatz x).natAbs by omega)
    rw [if_neg (not_not.mpr he), if_neg (not_not.mpr he), ht, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by norm_num) hp.ne']
    ring_nf
    simp
  · rw [if_pos he, if_pos he]
    have hr : 3 * x.natAbs ≤ (collatz x).natAbs + 1 ∧ (collatz x).natAbs ≤ 3*x.natAbs + 1 := by
      rw [collatz, if_neg he]; omega
    let a : ℝ := x.natAbs
    let b : ℝ := (collatz x).natAbs
    have ha : 32768 < a := by unfold a; exact_mod_cast hx
    have hlo : 3*a ≤ b+1 := by unfold a b; exact_mod_cast hr.1
    have hhi : b ≤ 3*a+1 := by unfold a b; exact_mod_cast hr.2
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < b / (3*a) by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < (3*a) / b by positivity)
    rw [Real.log_div hb'.ne' (by positivity), Real.log_mul (by norm_num) ha'.ne'] at h₁
    rw [Real.log_div (by positivity) hb'.ne', Real.log_mul (by norm_num) ha'.ne'] at h₂
    have hu : b / (3*a) - 1 ≤ 17/50 * (1/a) := by field_simp; linarith
    have hd : 3*a / b - 1 ≤ 17/50 * (1/a) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hlo ha'.le]
    change |Real.log b - Real.log a + _ - _| ≤ 17/50 * (1/a)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/- The successive log differences telescope. Only odd steps incur error. -/
lemma log_window (x : ℤ) (hx : x ∈ periodicPts collatz)
    (hb : ∀ n : ℕ, 32768 < (collatz^[n] x).natAbs)
    (e o : ℕ) (hlen : e+o = minimalPeriod collatz x)
    (hc : o = ((range (minimalPeriod collatz x)).filter fun j => collatz^[j] x % 2 ≠ 0).card) :
    |(e:ℝ) * Real.log 2 - (o:ℝ) * Real.log 3| < 13 * Real.log 2 := by
  let p := minimalPeriod collatz x
  let f := fun n : ℕ => Real.log (collatz^[n] x).natAbs
  let u := fun i : ℕ => collatz^[i] x % 2 ≠ 0
  have hs : |∑ i ∈ range p, (f (i+1) - f i + Real.log 2 -
        (if u i then Real.log 3 + Real.log 2 else 0))| ≤ 17/50 * 26 := by
    have hm := orbit_mass x hx hb
    rw [sum_filter] at hm
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 17/50))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold f u
    rw [iterate_succ_apply']
    exact log_step _ (hb i)
  have he : f p = f 0 := by unfold f p; rw [iterate_minimalPeriod, iterate_zero_apply]
  have hsum : (∑ i ∈ range p, if u i then Real.log 3 + Real.log 2 else 0) =
      (o:ℝ) * (Real.log 3 + Real.log 2) := by
    rw [← sum_filter, sum_const, ← hc, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_add_distrib, sum_range_sub, he, sub_self, zero_add,
    sum_const, card_range, nsmul_eq_mul, hsum, ← (show e + o = p from hlen), Nat.cast_add] at hs
  rw [show ((e:ℝ) + o) * Real.log 2 - o * (Real.log 3 + Real.log 2) =
      e * Real.log 2 - o * Real.log 3 by ring] at hs
  exact lt_of_le_of_lt hs (by linarith [Real.log_two_gt_d9])

lemma power_window (e o : ℕ)
    (h : |(e:ℝ) * Real.log 2 - (o:ℝ) * Real.log 3| < 13 * Real.log 2) :
    (2:ℤ)^e < 2^13 * 3^o ∧ (3:ℤ)^o < 2^13 * 2^e := by
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  constructor
  · suffices (2:ℝ)^e < 2^13 * 3^o by exact_mod_cast this
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
    linarith
  · suffices (3:ℝ)^o < 2^13 * 2^e by exact_mod_cast this
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
    linarith

/- Convert the normalized orbit to its weighted exponent set. -/

lemma balanced_word (x : ℤ) (hx : x ∈ periodicPts collatz)
    (hb : ∀ n : ℕ, 32768 < (collatz^[n] x).natAbs)
    (e o : ℕ) (ho : 0 < o) (hlen : e + o = minimalPeriod collatz x)
    (hc : o = ((range (minimalPeriod collatz x)).filter fun j => collatz^[j] x % 2 ≠ 0).card) :
    ∃ (A : Finset ℕ) (y : ℤ), A ⊆ range e ∧ A.card = o ∧ 0 ∈ A ∧
      (∀ i ∈ A, i * o ≤ e * (A.filter (· < i)).card) ∧ 32768 < y.natAbs ∧
      ((2:ℤ)^e - 3^o) * y = ∑ i ∈ A, (3:ℤ) ^ (A.filter (i < ·)).card * 2^i := by
  obtain ⟨y,hy,hw,hcnt,i,rfl⟩ := least_rotation x hx e o hlen (by rw [hlen]; exact hc)
  have hodd : collatz^[i] x % 2 ≠ 0 := by
    intro he
    have h := hw 1 (by omega)
    rw [card_filter, sum_range_succ, sum_range_zero, iterate_zero_apply, if_neg (not_not.mpr he)] at h
    simp only [add_zero, mul_zero, mul_one] at h
    omega
  obtain ⟨b,A,ha,hc',_,hlt,hz,hpre,heq⟩ := trace_orbit (collatz^[i] x) e o (e+o) hw
  have hA := hc'.trans hcnt.symm
  have hbe : b = e := by omega
  subst b
  rw [hy] at heq hlt
  refine ⟨A, collatz^[i] x, fun j hj => mem_range.mpr (hlt hodd j hj), hA,
    hz hodd (by omega), hpre, hb i, ?_⟩
  rw [hA] at heq
  rw [sub_mul, heq]
  ring

lemma weight_cap {o e : ℕ} (ho : 0 < o) (A : Finset ℕ) (hs : A.card = o)
    (hp : ∀ i ∈ A, i * o ≤ e * (A.filter (· < i)).card) :
    (∑ i ∈ A, (3:ℤ) ^ (A.filter (i < ·)).card * 2^i) ≤
    ∑ j ∈ range o, (3:ℤ)^(o-1-j) * 2^(e*j/o) := by
  let rank := fun i => (A.filter (· < i)).card
  have hsplit : ∀ i ∈ A, rank i + ((A.filter (i < ·)).card + 1) = o := by
    intro i hi
    have he : A.filter (fun z => ¬z < i) = insert i (A.filter (i < ·)) := by
      ext j
      simp only [mem_filter, mem_insert]
      rcases eq_or_ne j i with rfl|h
      · simp [hi]
      · simp only [h, false_or, show (¬ j < i) ↔ i < j by omega]
    have h := card_filter_add_card_filter_not (s := A) (p := fun z => z < i)
    rw [he, card_insert_of_notMem (by simp), hs] at h
    exact h
  have hsub : A.image rank ⊆ range o := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (by have := hsplit i hi; omega)
  have hlt : ∀ i ∈ A, ∀ j : ℕ, i < j → rank i < rank j := by
    intro i hi j hij
    apply card_lt_card
    constructor
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h1, h2.trans hij⟩
    · intro h
      exact (lt_irrefl i) (mem_filter.mp (h (mem_filter.mpr ⟨hi, hij⟩))).2
  have hin : Set.InjOn rank A := by
    intro i hi j hj h
    exact le_antisymm (le_of_not_gt (fun h' => (hlt j hj i h').ne h.symm))
      (le_of_not_gt (fun h' => (hlt i hi j h').ne h))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
  rw [sum_image hin]
  refine sum_le_sum fun i hi => ?_
  have he : (A.filter (i < ·)).card = o-1-rank i := by have := hsplit i hi; omega
  have hle : i ≤ e * rank i / o := (Nat.le_div_iff_mul_le ho).mpr (hp i hi)
  rw [he]
  gcongr
  norm_num

lemma exclude_large (h₁ : H1) (h₂ : H2) (x : ℤ) (hx : x ∈ periodicPts collatz)
    (hodd : x % 2 ≠ 0) (hb : ∀ n : ℕ, 32768 < (collatz^[n] x).natAbs) :
    False := by
  let p := minimalPeriod collatz x
  let s := (range p).filter fun i => collatz^[i] x % 2 ≠ 0
  let o := s.card
  let e := p-o
  have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts hx
  have ho : 0 < o := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr hp, hodd⟩⟩
  have hc : o = ((range (minimalPeriod collatz x)).filter fun i => collatz^[i] x % 2 ≠ 0).card := rfl
  have hlen : e+o = minimalPeriod collatz x := by
    have hle : o ≤ p := (card_filter_le _ _).trans (le_of_eq (card_range p))
    exact Nat.sub_add_cancel hle
  obtain ⟨hl,hh⟩ := growth x hb _ e o hlen hc
  rw [iterate_minimalPeriod] at hl hh
  have hx0 : 0 < |x| := abs_pos.mpr (by omega)
  have hlow := le_of_mul_le_mul_right hl hx0
  have hhigh := le_of_mul_le_mul_right hh hx0
  obtain ⟨hr,ht,hoc,hec⟩ := farey o e ho.ne' hlow hhigh
  obtain ⟨hu,hv⟩ := power_window e o (log_window x hx hb e o hlen hc)
  obtain ⟨A,y,ha,hs,hz,hpre,hy,hw⟩ := balanced_word x hx hb e o ho hlen hc
  let W := ∑ i ∈ A, (3:ℤ) ^ (A.filter (i < ·)).card * 2^i
  have hcap := weight_cap ho A hs hpre
  have hW : 0 < W := sum_pos (by intros; positivity) ⟨0,hz⟩
  change ((2:ℤ)^e - 3^o) * y = W at hw
  rcases lt_or_ge 0 y with hpos|hneg
  · have hy' : 32768 < y := by omega
    have hdiff : (3:ℤ)^o < 2^e := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hpos.le
      rw [hw] at this
      exact this.not_gt hW
    have hcut : 32768 * ((2:ℤ)^e - 3^o) < W := by
      rw [← hw, mul_comm (32768:ℤ)]
      exact mul_lt_mul_of_pos_left hy' (sub_pos.mpr hdiff)
    exact h₁ o e hoc hec hr ht hlow hhigh hdiff hu (hcut.trans_le hcap)
      A ha hs hz hpre hcut ⟨y,hw.symm⟩
  · have hy' : 32768 < -y := by omega
    have hn : ((3:ℤ)^o - 2^e) * (-y) = W := by rw [← hw]; ring
    have hdiff : (2:ℤ)^e < 3^o := by
      by_contra! hh'
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh') (neg_nonneg.mpr hneg)
      rw [hn] at this
      exact this.not_gt hW
    obtain ⟨hoc',hec'⟩ := negative_count ho.ne' hr hdiff
    have hcut : 32768 * ((3:ℤ)^o - 2^e) < W := by
      rw [← hn, mul_comm (32768:ℤ)]
      exact mul_lt_mul_of_pos_left hy' (sub_pos.mpr hdiff)
    exact h₂ o e hoc' hec' hr ht hlow hhigh hdiff hv (hcut.trans_le hcap)
      A ha hs hz hpre hcut ⟨-y, hn.symm⟩

theorem main : H1 → H2 → OMA.R_oeis_a121510_R1.H1 := by
  intro h₁ h₂
  intro k hk
  obtain ⟨x, hx, rfl⟩ := hk
  obtain ⟨y,hy,hp,hm⟩ := rotate_min hx
  rw [← hp]
  by_cases hb : y.natAbs ≤ 32768
  · exact small_period hy hm hb
  have hodd : y % 2 ≠ 0 := by rw [min_odd (by omega) hm]; decide
  exact (exclude_large h₁ h₂ y hy hodd (fun n => lt_of_lt_of_le (by omega) (hm n))).elim

end OMA.R_oeis_a121510_R1_H1_R1
