import OMAStatements.S_mo_330240

/-!
Reduction mo-330240.R3. Replay 80 leading-polynomial certificates using the
original recurrence. Their low-bit conditions cover 1,840 classes modulo 2,048.
The remaining degrees are split by parity.

Credit: @sunidhiashtekar. The coefficient formula, use of leading pivots and
degree descent build on @rongou's PR #204506 and its cited team note #882601.
-/


/-! Coefficient formula from @rongou, Left to Solve PR #204506.
The reflected recurrence and the application of Lucas’ theorem are reused here. -/
namespace MonskyCoefficient

open Polynomial OMA.S_mo_330240

private lemma char_two : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2

private lemma row4 : A 4 = X := by simp [A]
private lemma row5 : A 5 = 0 := by
  simp [A]
  ring_nf
  simp [char_two]

private lemma row_degree (n : ℕ) : (A (n+2)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [A]
    | 1 => simp [A]
    | 2 => simp [row4]
    | 3 => simp [row5]
    | n+4 =>
      change (X^4 * A (n+2) + X^2 * A (n+3) + X * A (n+4)).natDegree ≤ n+4
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          have h := ih n (by omega)
          omega
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          have h : (A (n+3)).natDegree ≤ n+1 := ih (n+1) (by omega)
          omega
      · apply natDegree_mul_le.trans
        rw [natDegree_X]
        have h : (A (n+4)).natDegree ≤ n+2 := ih (n+2) (by omega)
        omega

private lemma reflected_rec (n : ℕ) :
    reflect (n+4) (A (n+6)) = reflect n (A (n+2)) +
      X * reflect (n+1) (A (n+3)) + X * reflect (n+2) (A (n+4)) := by
  change reflect (n+4) (X^4 * A (n+2) + X^2 * A (n+3) + X * A (n+4)) = _
  rw [reflect_add, reflect_add]
  have first := reflect_mul (X^4 : (ZMod 2)[X]) (A (n+2)) (F := 4) (by simp) (row_degree n)
  have mid := reflect_mul (X^2 : (ZMod 2)[X]) (A (n+3)) (F := 3) (by simp) (row_degree (n+1))
  have last := reflect_mul (X : (ZMod 2)[X]) (A (n+4)) (F := 2) (by simp) (row_degree (n+2))
  rw [show 4+n=n+4 by omega] at first
  rw [show 3+(n+1)=n+4 by omega] at mid
  rw [show 2+(n+2)=n+4 by omega] at last
  rw [first, mid, last, reflect_monomial, reflect_monomial]
  have x : reflect 2 (X : (ZMod 2)[X]) = X := by
    simpa using (reflect_monomial (R := ZMod 2) 2 1)
  simp [x, show revAt 4 4 = 0 by rfl, show revAt 3 2 = 1 by rfl]

private lemma choose_four_poly (m r : ℕ) :
    (((m+4).choose r : ℕ) : ZMod 2) = (m.choose r : ZMod 2) +
      if 4 ≤ r then (m.choose (r-4) : ZMod 2) else 0 := by
  have four : (1 + X : (ZMod 2)[X])^4 = 1 + X^4 := by
    rw [show 4 = 2*2 by decide, pow_mul, add_pow_char, add_pow_char, ← pow_mul]
    simp [← pow_mul]
  rw [← coeff_one_add_X_pow, pow_add, four, mul_add, mul_one, coeff_add,
    coeff_one_add_X_pow, coeff_mul_X_pow']
  simp [coeff_one_add_X_pow]

private lemma band_recurrence (n k : ℕ) :
    (((n+4+(k+1)+2).choose (3*(k+1)+2) : ℕ) : ZMod 2) =
      ((n+(k+1)+2).choose (3*(k+1)+2) : ZMod 2) +
      ((n+1+k+2).choose (3*k+2) : ZMod 2) +
      ((n+2+k+2).choose (3*k+2) : ZMod 2) := by
  have p := choose_four_poly (n+k+3) (3*k+5)
  rw [if_pos (by omega), show 3*k+5-4=3*k+1 by omega] at p
  have step := Nat.choose_succ_succ (n+k+3) (3*k+1)
  have h : ((n+k+4).choose (3*k+2) : ZMod 2) =
      ((n+k+3).choose (3*k+1) : ZMod 2) + ((n+k+3).choose (3*k+2) : ZMod 2) := by
    rw [← Nat.cast_add]
    exact congrArg (fun z : ℕ => (z : ZMod 2)) step
  rw [show n+4+(k+1)+2 = n+k+3+4 by omega, show 3*(k+1)+2=3*k+5 by omega, p,
    show n+(k+1)+2=n+k+3 by omega,
    show n+1+k+2=n+k+3 by omega, show n+2+k+2=n+k+4 by omega, h]
  have cancel (a b c : ZMod 2) : a+c = a+b+(c+b) := calc
    a+c = (a+c)+(b+b) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by abel
  exact cancel _ _ _

private lemma start0 : reflect 0 (A 2) = 1 := by change reflect 0 (1 : (ZMod 2)[X]) = 1; simp [reflect_one]
private lemma start1 : reflect 1 (A 3) = 1 := reflect_one_X
private lemma start2 : reflect 2 (A 4) = X := by rw [row4]; simpa using (reflect_monomial (R := ZMod 2) 2 1)
private lemma start3 : reflect 3 (A 5) = 0 := by rw [row5,reflect_zero]

private lemma reflected_coeff (n k : ℕ) :
    (reflect n (A (n+2))).coeff k = ((n+k+2).choose (3*k+2) : ZMod 2) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      all_goals first | rw [start0] | rw [start1] | rw [start2] | rw [start3]
      all_goals by_cases h : k ≤ 1
      all_goals first
        | interval_cases k <;> norm_num [coeff_X, Nat.choose, coeff_one] <;> decide
        | rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp [coeff_one, coeff_X, show k ≠ 0 by omega, show 1 ≠ k by omega]
    | n+4 =>
      rw [reflected_rec, coeff_add, coeff_add]
      cases k with
      | zero =>
        simp only [coeff_X_mul_zero, add_zero, ih n (by omega)]
        have h := choose_four_poly (n+2) 2
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.symm
      | succ k =>
        rw [coeff_X_mul, coeff_X_mul, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega)]
        exact (band_recurrence n k).symm

-- Lucas' theorem in characteristic two tests whether every bit of the lower index
-- is also a bit of the upper index.
private lemma choose_bits (n k : ℕ) :
    (n.choose k : ZMod 2) = if k &&& n = k then 1 else 0 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases kz : k = 0
    · simp [kz]
    have lucas : (n.choose k : ZMod 2) =
        ((n%2).choose (k%2) : ZMod 2) * ((n/2).choose (k/2) : ZMod 2) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have bit : k &&& n = k ↔ (k%2 = 0 ∨ n%2 = 1) ∧ k/2 &&& (n/2) = k/2 := by
      have half := Nat.and_div_two (a := k) (b := n)
      have unit := Nat.and_mod_two_eq_one (a := k) (b := n)
      omega
    rw [lucas, ih (k/2) (by omega)]
    simp only [bit]
    have nk : n%2=0 ∨ n%2=1 := by omega
    have kk : k%2=0 ∨ k%2=1 := by omega
    rcases nk with hn | hn <;> rcases kk with hk | hk <;> simp [hn,hk]

theorem row_coeff_bits (n d : ℕ) :
    (A (n+2)).coeff d = if d ≤ n ∧
      (3*(n-d)+2) &&& (n+(n-d)+2) = 3*(n-d)+2 then 1 else 0 := by
  by_cases hd : d ≤ n
  · have h := reflected_coeff n (n-d)
    rw [coeff_reflect, revAt_le (by omega), show n-(n-d)=d by omega, choose_bits] at h
    simpa [hd] using h
  · rw [coeff_eq_zero_of_natDegree_lt ((row_degree n).trans_lt (by omega))]
    simp [hd]

end MonskyCoefficient

namespace MonskyPacked

open Polynomial OMA.S_mo_330240

private abbrev R := (ZMod 2)[X]

private def nextRow (state : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a, b, c, d) := state
  (b, c, d, (a <<< 4) ^^^ (b <<< 2) ^^^ (c <<< 1))

private def rowState : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 1, 2)
  | n+1 => nextRow (rowState n)

private def packedRow (n : ℕ) : ℕ := (rowState n).1

private theorem packedRow_step (n : ℕ) :
    packedRow (n+4) = (packedRow n <<< 4) ^^^ (packedRow (n+1) <<< 2) ^^^
      (packedRow (n+2) <<< 1) := by
  simp only [packedRow, rowState, nextRow]

private def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitValue_xor (a b : Bool) : bitValue (a ^^ b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

private theorem shifted_coeff (packed : ℕ) (p : R)
    (h : ∀ d, bitValue (packed.testBit d) = p.coeff d) (k d : ℕ) :
    bitValue ((packed <<< k).testBit d) = (X^k * p).coeff d := by
  rw [Nat.testBit_shiftLeft, coeff_X_pow_mul']
  by_cases hkd : k ≤ d
  · simpa [hkd] using h (d-k)
  · simp [bitValue, hkd]

theorem packedRow_coeff (n d : ℕ) : bitValue ((packedRow n).testBit d) = (A n).coeff d := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    match n with
    | 0 | 1 => simp [packedRow, rowState, nextRow, bitValue, A]
    | 2 =>
      change bitValue ((2^0 : ℕ).testBit d) = (1 : R).coeff d
      rw [Nat.testBit_two_pow, coeff_one]
      by_cases hd : d = 0 <;> simp [bitValue, hd, eq_comm]
    | 3 =>
      change bitValue ((2^1 : ℕ).testBit d) = (X : R).coeff d
      rw [Nat.testBit_two_pow, ← pow_one (X : R), coeff_X_pow]
      by_cases hd : d = 1 <;> simp [bitValue, hd, eq_comm]
    | n+4 =>
      rw [packedRow_step, Nat.testBit_xor, Nat.testBit_xor, bitValue_xor, bitValue_xor,
        shifted_coeff _ _ (ih n (by omega)), shifted_coeff _ _ (ih (n+1) (by omega)),
        shifted_coeff _ _ (ih (n+2) (by omega)), pow_one]
      rw [show A (n+4) = X^4 * A n + X^2 * A (n+1) + X * A (n+2) by rfl]
      simp only [coeff_add]

private def advanceRow (state : ℕ × ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => state
  | n+1 => nextRow (advanceRow state n)

private theorem advanceRow_eq (base count : ℕ) :
    advanceRow (rowState base) count = rowState (base+count) := by
  induction count with
  | zero => rfl
  | succ count ih => rw [advanceRow, ih, Nat.add_succ, rowState]

private def collect : (ℕ × ℕ × ℕ × ℕ) → List ℕ → ℕ
  | _, [] => 0
  | state, jump :: jumps =>
    let reached := advanceRow state jump
    reached.1 ^^^ collect reached jumps

/-- Starting at the given index, recover the selected indices from their gaps. -/
private def selected : ℕ → List ℕ → List ℕ
  | _, [] => []
  | base, jump :: jumps => (base+jump) :: selected (base+jump) jumps

theorem selected_add (base extra : ℕ) (jumps : List ℕ) :
    selected (extra+base) jumps = (selected base jumps).map (extra+·) := by
  induction jumps generalizing base with
  | nil => rfl
  | cons jump jumps ih =>
    simp only [selected, List.map_cons, add_assoc, ih]

/-- Replay the recurrence once while XORing the selected rows. -/
private def combinedRow (base : ℕ) (jumps : List ℕ) : ℕ := collect (rowState base) jumps

theorem combinedRow_coeff (base d : ℕ) (jumps : List ℕ) :
    bitValue ((combinedRow base jumps).testBit d) =
      ((selected base jumps).map A).sum.coeff d := by
  induction jumps generalizing base with
  | nil => simp [combinedRow, collect, selected, bitValue]
  | cons jump jumps ih =>
    simp only [combinedRow, collect, advanceRow_eq, selected, List.map_cons, List.sum_cons,
      Nat.testBit_xor, bitValue_xor, coeff_add]
    rw [show (rowState (base+jump)).1 = packedRow (base+jump) by rfl, packedRow_coeff]
    exact congrArg ((A (base+jump)).coeff d + ·) (ih (base+jump))

end MonskyPacked

namespace MonskyLift

open Polynomial OMA.S_mo_330240 MonskyPacked MonskyCoefficient

private theorem and_mod_small (bits a n : ℕ) (ha : a < 2^bits) :
    a &&& n = a &&& (n % 2^bits) := by
  have eq := Nat.and_mod_two_pow (a := a) (b := n) (n := bits)
  have small : a &&& n < 2^bits := lt_of_le_of_lt Nat.and_le_left ha
  simpa only [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt ha] using eq

private theorem shifted_periodic (bits d r j i : ℕ)
    (same : d % 2^bits = r % 2^bits) (bound : 3*j+2 < 2^bits) :
    (A (d+j+2)).coeff (d+i) = (A (r+j+2)).coeff (r+i) := by
  rw [row_coeff_bits, row_coeff_bits]
  simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]
  have lower : 3*(j-i)+2 < 2^bits := by omega
  rw [and_mod_small bits (3*(j-i)+2) (d+j+(j-i)+2) lower,
    and_mod_small bits (3*(j-i)+2) (r+j+(j-i)+2) lower]
  have eq : (d+j+(j-i)+2) % 2^bits = (r+j+(j-i)+2) % 2^bits := by
    exact (((show d ≡ r [MOD 2^bits] from same).add_right j).add_right (j-i)).add_right 2
  rw [eq]

/-- Low bits indicating the degree class and gaps between selected recurrence rows. -/
private structure Certificate where
  bits : ℕ
  residue : ℕ
  jumps : List ℕ

private def valid (c : Certificate) : Bool :=
  decide (c.residue < 2^c.bits) &&
    ((selected 0 c.jumps).all (fun j => decide (3*j+2 < 2^c.bits)) &&
      ((combinedRow (c.residue+2) c.jumps >>> c.residue) == 1))

private def hasResidue (d : ℕ) (c : Certificate) : Bool := d % 2^c.bits == c.residue

private def IsPivot (d : ℕ) : Prop :=
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

theorem lift (c : Certificate) (verified : valid c = true) (d : ℕ)
    (matched : hasResidue d c = true) :
    IsPivot d := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at verified
  have same : d%2^c.bits = c.residue%2^c.bits := by
    rw [Nat.mod_eq_of_lt verified.1]
    simpa [hasResidue] using matched
  let offsets := selected 0 c.jumps
  let p := (offsets.map fun j => A (d+j+2)).sum
  have hp : p ∈ Submodule.span (ZMod 2) (Set.range A) := by
    apply list_sum_mem
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact Submodule.subset_span (Set.mem_range_self _)
  have band (i : ℕ) : p.coeff (d+i) = if i=0 then 1 else 0 := by
    have key := combinedRow_coeff (c.residue+2) (c.residue+i) c.jumps
    have indices := selected_add 0 (c.residue+2) c.jumps
    simp only [add_zero] at indices
    rw [indices, List.map_map] at key
    have check : bitValue ((combinedRow (c.residue+2) c.jumps).testBit (c.residue+i)) =
        if i=0 then 1 else 0 := by
      rw [← Nat.testBit_shiftRight, verified.2.2]
      change bitValue ((2^0 : ℕ).testBit i) = _
      rw [Nat.testBit_two_pow]
      simp [bitValue, eq_comm]
    have correspondence : p.coeff (d+i) =
        ((selected 0 c.jumps).map (A ∘ ((c.residue+2)+·))).sum.coeff (c.residue+i) := by
      simp only [p, offsets, coeff_list_sum_map, Function.comp_apply]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [show c.residue+2+j = c.residue+j+2 by omega]
      exact shifted_periodic c.bits d c.residue j i same (verified.2.1 j hj)
    rw [correspondence, ← key]
    exact check
  have hd0 : p.coeff d = 1 := by simpa using band 0
  have above (m : ℕ) (hm : d < m) : p.coeff m = 0 := by
    have h := band (m-d)
    simpa only [show d+(m-d)=m by omega, if_neg (by omega : ¬m-d=0)] using h
  have hdeg : p.natDegree = d :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr above)
      (le_natDegree_of_ne_zero (by rw [hd0]; decide))
  refine ⟨p, hp, ?_, hdeg⟩
  change p.coeff p.natDegree = 1
  rwa [hdeg]

theorem ofPivots (pivots : ∀ d, IsPivot d) : type_of% @OMA.S_mo_330240.main := by
  apply top_unique
  intro p hp
  clear hp
  induction p using degree_lt_wf.induction with
  | h p ih =>
    by_cases zero : p=0
    · rw [zero]
      exact Submodule.zero_mem _
    obtain ⟨q, hq, monic, hdeg⟩ := pivots p.natDegree
    have lead : p.leadingCoeff=1 := by
      have nonzero := leadingCoeff_ne_zero.mpr zero
      have binary (z : ZMod 2) : z=0 ∨ z=1 := by revert z; decide
      exact (binary _).resolve_left nonzero
    have smaller : (p-q).degree < p.degree := by
      apply degree_sub_lt_left _ zero (lead.trans monic.symm)
      rw [degree_eq_natDegree zero, degree_eq_natDegree monic.ne_zero, hdeg]
    simpa only [sub_add_cancel] using Submodule.add_mem _ (ih (p-q) smaller) hq

end MonskyLift

/-! Each certificate stores the low bits of the degree and the gaps between
selected row offsets. The checker replays the unmodified polynomial recurrence. -/
namespace MonskyCertificates

open MonskyLift


private def cases2_0 : List Certificate := [
  ⟨2, 0, [0]⟩,
  ⟨2, 1, [0]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases2_0_valid : cases2_0.all valid = true := by
  decide +kernel

private def cases4_0 : List Certificate := [
  ⟨4, 2, [2, 2]⟩,
  ⟨4, 3, [2, 2]⟩,
  ⟨4, 6, [2, 1, 1]⟩,
  ⟨4, 7, [2, 2]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases4_0_valid : cases4_0.all valid = true := by
  decide +kernel

private def cases7_0 : List Certificate := [
  ⟨7, 10, [2, 5, 3, 7, 1, 10, 1, 3, 1, 3, 5]⟩,
  ⟨7, 74, [2, 8, 3, 3, 1, 1, 10, 1, 3, 1, 3, 5]⟩,
  ⟨7, 11, [5, 9, 1, 7, 1]⟩,
  ⟨7, 75, [2, 3, 9, 1, 7, 1]⟩,
  ⟨7, 15, [5, 5, 2, 1, 5, 5, 1, 3, 4]⟩,
  ⟨7, 79, [2, 3, 3, 2, 1, 1, 1, 5, 5, 1, 3, 4]⟩,
  ⟨7, 27, [5, 1, 4, 2, 3, 1, 2, 4, 1]⟩,
  ⟨7, 91, [2, 3, 1, 4, 2, 3, 1, 2, 4, 1]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases7_0_valid : cases7_0.all valid = true := by
  decide +kernel

private def cases8_0 : List Certificate := [
  ⟨8, 14, [2, 1, 3, 1, 3, 3, 1, 1, 3, 6, 1, 4, 2, 1, 4, 5, 2, 2, 2, 12, 4, 10, 8]⟩,
  ⟨8, 142, [2, 1, 3, 3, 1, 1, 2, 1, 1, 3, 6, 3, 5, 4, 7, 2, 2, 12, 4, 10, 8]⟩,
  ⟨8, 30, [2, 1, 3, 2, 1, 1, 2, 1, 5, 5, 1, 2, 1, 3, 1, 3, 1, 7, 1, 3, 4, 5, 1, 3, 1, 1, 2, 1, 3,
      1, 5, 4, 4]⟩,
  ⟨8, 158, [2, 1, 3, 1, 2, 2, 1, 2, 1, 11, 2, 2, 4, 1, 6, 1, 1, 3, 4, 5, 1, 3, 1, 1, 2, 1, 3, 1,
      5, 4, 4]⟩,
  ⟨8, 31, [1, 1, 6, 16, 3, 13, 3, 4]⟩,
  ⟨8, 159, [1, 6, 1, 16, 3, 13, 3, 4]⟩,
  ⟨8, 47, [1, 1, 4, 1, 1, 1, 2, 1, 1, 9, 2, 1, 3, 1, 10, 8]⟩,
  ⟨8, 175, [1, 1, 4, 2, 1, 2, 1, 1, 9, 2, 1, 3, 1, 10, 8]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases8_0_valid : cases8_0.all valid = true := by
  decide +kernel

private def cases9_0 : List Certificate := [
  ⟨9, 43, [2, 3, 5, 1, 2, 2, 1, 1, 5, 6, 1, 1, 1, 1, 1, 10, 8, 9, 2, 2, 2, 4, 1, 21, 2, 2, 2, 4,
      1]⟩,
  ⟨9, 299, [2, 3, 5, 1, 1, 1, 1, 1, 2, 1, 4, 6, 1, 1, 1, 1, 1, 10, 8, 9, 2, 2, 2, 4, 1, 21, 2, 2,
      2, 4, 1]⟩,
  ⟨9, 46, [2, 1, 5, 3, 1, 2, 5, 3, 1, 2, 3, 1, 5, 1, 4, 8, 1, 4, 3, 1, 2, 3, 1, 5, 1, 1, 4, 2, 1,
      1, 6, 4, 1, 1, 1, 4, 5, 5, 1, 10, 6, 7, 3, 1, 9, 3, 3, 1, 9, 4]⟩,
  ⟨9, 302, [7, 1, 1, 1, 2, 1, 2, 3, 1, 3, 2, 1, 2, 1, 1, 12, 2, 1, 1, 3, 3, 1, 3, 1, 2, 3, 1, 2,
      5, 4, 2, 1, 7, 4, 1, 1, 1, 4, 5, 5, 1, 10, 6, 7, 3, 1, 9, 3, 3, 1, 9, 4]⟩,
  ⟨9, 59, [2, 7, 1, 2, 2, 1, 2, 1, 3, 7, 6, 8, 1, 1, 1, 4, 1, 3, 5, 1, 3, 1, 3, 8, 1, 2, 4, 1, 3,
      5, 1, 3, 1, 3, 1, 3, 1, 5, 4, 4]⟩,
  ⟨9, 315, [1, 1, 3, 1, 3, 2, 1, 3, 2, 4, 7, 4, 2, 8, 1, 1, 1, 4, 1, 3, 5, 1, 3, 1, 3, 8, 1, 2,
      4, 1, 3, 5, 1, 3, 1, 3, 1, 3, 1, 5, 4, 4]⟩,
  ⟨9, 63, [5, 1, 3, 2, 1, 1, 25, 1, 2, 2, 1, 1, 10, 15, 1, 2, 2, 1, 1, 10, 8]⟩,
  ⟨9, 319, [5, 1, 1, 1, 1, 3, 1, 25, 1, 2, 2, 1, 1, 10, 15, 1, 2, 2, 1, 1, 10, 8]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases9_0_valid : cases9_0.all valid = true := by
  decide +kernel

private def cases9_1 : List Certificate := [
  ⟨9, 78, [3, 7, 1, 1, 3, 3, 9, 4, 3, 2, 3, 2, 6, 10, 3, 3, 3, 1, 4, 2, 2, 1, 3, 20, 1, 15, 1]⟩,
  ⟨9, 334, [7, 2, 1, 1, 1, 6, 9, 4, 3, 1, 4, 2, 6, 10, 3, 3, 3, 1, 4, 2, 2, 1, 3, 20, 1, 15, 1]⟩,
  ⟨9, 95, [1, 1, 4, 1, 2, 2, 2, 5, 16, 4, 1, 1, 1, 3, 1, 5, 5, 12, 9, 3, 5, 11]⟩,
  ⟨9, 351, [1, 5, 2, 1, 4, 5, 16, 4, 1, 1, 1, 3, 1, 5, 5, 12, 9, 3, 5, 11]⟩,
  ⟨9, 107, [2, 3, 1, 4, 2, 10, 4, 1, 1, 2, 8, 8, 1, 1, 2, 5, 9, 3, 11, 1, 1, 2, 12, 1, 1, 2, 1,
      3, 1]⟩,
  ⟨9, 363, [2, 3, 1, 4, 2, 2, 1, 1, 2, 4, 4, 1, 1, 2, 8, 8, 1, 1, 2, 5, 9, 3, 11, 1, 1, 2, 12, 1,
      1, 2, 1, 3, 1]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases9_1_valid : cases9_1.all valid = true := by
  decide +kernel

private def cases10_0 : List Certificate := [
  ⟨10, 26, [2, 1, 4, 3, 1, 3, 2, 2, 4, 1, 1, 3, 1, 1, 3, 1, 2, 3, 5, 2, 2, 1, 4, 2, 5, 1, 1, 2,
      9, 9, 4, 7, 1, 3, 1, 2, 4, 6, 11, 5, 4, 3, 16, 5, 4, 4, 3, 4, 5, 8, 3, 5, 4, 4, 4]⟩,
  ⟨10, 538, [2, 1, 4, 3, 1, 2, 1, 2, 1, 1, 4, 1, 4, 1, 4, 3, 3, 5, 2, 2, 1, 4, 2, 5, 1, 1, 2, 9,
      9, 4, 7, 1, 3, 1, 2, 4, 6, 11, 5, 4, 3, 16, 5, 4, 4, 3, 4, 5, 8, 3, 5, 4, 4, 4]⟩,
  ⟨10, 62, [2, 1, 3, 4, 1, 3, 9, 1, 1, 1, 2, 2, 9, 6, 1, 1, 1, 2, 2, 6, 1, 2, 1, 1, 8, 5, 2, 4,
      6, 5, 2, 1, 2, 5, 1, 4, 4, 2, 3, 6, 1, 1, 2, 4, 1, 8, 1, 6, 1, 5, 2, 2, 2, 2, 2, 1, 3, 2,
      2, 5, 2, 1, 9, 6, 5, 1, 1, 2, 1, 3, 4, 6, 2, 4, 4, 4, 4, 1, 1, 5, 1, 2, 4, 9, 5, 1, 1, 4,
      2, 3, 5, 2, 2, 1, 1, 2, 2, 2, 1, 8, 1, 3, 1, 24, 3, 4]⟩,
  ⟨10, 574, [2, 4, 2, 1, 1, 1, 3, 5, 4, 1, 1, 1, 1, 2, 1, 1, 4, 6, 2, 3, 1, 4, 1, 1, 4, 1, 1, 2,
      1, 1, 3, 6, 1, 2, 3, 1, 3, 1, 5, 1, 2, 2, 3, 2, 1, 5, 3, 2, 3, 3, 6, 2, 1, 1, 2, 3, 1, 1,
      3, 1, 7, 1, 2, 1, 1, 3, 5, 11, 2, 2, 1, 1, 4, 1, 1, 9, 6, 5, 1, 1, 2, 1, 3, 4, 6, 2, 4, 4,
      4, 4, 1, 1, 5, 1, 2, 4, 9, 5, 1, 1, 4, 2, 3, 5, 2, 2, 1, 1, 2, 2, 2, 1, 8, 1, 3, 1, 24, 3,
      4]⟩,
  ⟨10, 111, [11, 7, 5, 1, 2, 2, 5, 1, 4, 2, 2, 17, 1, 2, 1, 3, 2, 4, 3, 1, 6, 6, 2, 5, 2, 5, 2,
      2, 1, 1, 2, 5, 5, 6, 5, 1, 8, 2, 10, 2, 7, 5, 2, 2, 1, 3, 5, 11, 10, 4, 2, 10, 3, 17, 4,
      16, 3, 1, 8, 23, 5, 4, 20, 16]⟩,
  ⟨10, 623, [1, 1, 4, 4, 1, 1, 10, 4, 8, 8, 17, 7, 2, 6, 2, 6, 6, 2, 2, 5, 1, 4, 2, 2, 1, 1, 2,
      2, 3, 5, 6, 16, 16, 3, 5, 4, 1, 3, 5, 11, 10, 4, 2, 10, 3, 17, 4, 16, 3, 1, 8, 23, 5, 4,
      20, 16]⟩,
  ⟨10, 127, [1, 1, 5, 3, 1, 3, 4, 17, 9, 8, 24, 6, 17, 9, 3, 5, 24, 6, 17, 9, 3, 5, 11]⟩,
  ⟨10, 639, [1, 5, 2, 1, 1, 1, 2, 1, 4, 5, 12, 9, 8, 24, 6, 17, 9, 3, 5, 24, 6, 17, 9, 3, 5,
      11]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases10_0_valid : cases10_0.all valid = true := by
  decide +kernel

private def cases10_1 : List Certificate := [
  ⟨10, 191, [1, 1, 4, 1, 2, 1, 2, 1, 4, 5, 1, 3, 2, 2, 4, 1, 4, 4, 1, 3, 5, 3, 1, 3, 15, 1, 6, 5,
      4, 2, 2, 4, 1, 4, 4, 1, 8, 3, 1, 3, 13, 3, 4, 16, 32]⟩,
  ⟨10, 703, [1, 1, 5, 1, 2, 7, 5, 4, 2, 2, 4, 1, 4, 4, 1, 3, 5, 3, 1, 3, 15, 1, 6, 5, 4, 2, 2, 4,
      1, 4, 4, 1, 8, 3, 1, 3, 13, 3, 4, 16, 32]⟩,
  ⟨10, 282, [3, 4, 3, 1, 3, 1, 2, 1, 1, 3, 2, 3, 1, 3, 2, 2, 3, 5, 2, 2, 1, 6, 5, 1, 3, 2, 6, 10,
      3, 4, 1, 3, 1, 3, 1, 2, 21, 5, 4, 3, 16, 5, 4, 4, 3, 4, 5, 8, 3, 5, 4, 4, 4]⟩,
  ⟨10, 794, [3, 4, 3, 1, 2, 1, 1, 3, 1, 3, 5, 1, 1, 2, 4, 3, 5, 2, 2, 1, 6, 5, 1, 3, 2, 6, 10, 3,
      4, 1, 3, 1, 3, 1, 2, 21, 5, 4, 3, 16, 5, 4, 4, 3, 4, 5, 8, 3, 5, 4, 4, 4]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases10_1_valid : cases10_1.all valid = true := by
  decide +kernel

private def cases11_0 : List Certificate := [
  ⟨11, 58, [3, 4, 3, 2, 1, 1, 2, 1, 1, 5, 4, 1, 1, 1, 3, 1, 1, 3, 1, 1, 2, 2, 3, 1, 6, 2, 1, 3,
      1, 1, 1, 1, 1, 1, 5, 3, 1, 1, 2, 1, 1, 2, 4, 1, 4, 2, 3, 1, 5, 1, 5, 3, 1, 1, 3, 3, 6, 10,
      1, 5, 4, 6, 1, 5, 8, 6, 1, 2, 2, 1, 1, 10, 143, 1, 2, 2, 1, 1, 10, 8, 103, 1, 2, 2, 1, 1,
      10, 8]⟩,
  ⟨11, 1082, [2, 5, 3, 1, 2, 1, 3, 1, 4, 1, 4, 1, 1, 3, 7, 1, 2, 2, 4, 3, 4, 5, 3, 4, 7, 2, 1, 2,
      1, 1, 2, 4, 5, 3, 2, 2, 3, 1, 1, 4, 3, 1, 8, 1, 4, 7, 7, 1, 1, 1, 2, 2, 5, 1, 4, 1, 7, 1,
      6, 1, 2, 2, 1, 1, 10, 143, 1, 2, 2, 1, 1, 10, 8, 103, 1, 2, 2, 1, 1, 10, 8]⟩,
  ⟨11, 90, [2, 1, 3, 4, 1, 6, 7, 3, 3, 5, 3, 1, 6, 1, 1, 1, 1, 1, 1, 10, 3, 1, 6, 5, 5, 3, 4, 1,
      11, 7, 1, 1, 1, 1, 3, 4, 1, 1, 3, 1, 1, 2, 2, 2, 2, 2, 1, 4, 4, 4, 3, 2, 3, 1, 3, 7, 4, 1,
      1, 1, 1, 1, 2, 4, 5, 1, 3, 2, 2, 4, 1, 4, 4, 1, 8, 3, 1, 3, 13, 3, 4, 16, 32, 13, 6, 17, 9,
      3, 5, 11, 77, 6, 17, 9, 3, 5, 11]⟩,
  ⟨11, 1114, [2, 1, 3, 4, 1, 6, 7, 3, 3, 5, 3, 1, 6, 1, 1, 1, 2, 1, 4, 6, 3, 1, 6, 1, 4, 12, 19,
      1, 1, 1, 1, 3, 4, 1, 1, 3, 1, 1, 2, 2, 2, 2, 2, 1, 4, 4, 4, 3, 2, 3, 1, 3, 7, 4, 1, 1, 1,
      1, 1, 1, 1, 4, 1, 4, 1, 3, 2, 2, 4, 5, 4, 4, 8, 1, 3, 4, 9, 3, 4, 16, 32, 13, 6, 17, 9, 3,
      5, 11, 77, 6, 17, 9, 3, 5, 11]⟩,
  ⟨11, 123, [2, 7, 2, 2, 1, 2, 2, 3, 1, 4, 2, 6, 3, 1, 1, 3, 2, 1, 1, 5, 2, 5, 1, 1, 2, 3, 9, 4,
      3, 4, 1, 5, 3, 1, 1, 3, 1, 1, 2, 4, 3, 2, 1, 5, 1, 1, 8, 1, 1, 3, 1, 4, 1, 2, 3, 1, 1, 4,
      4, 4, 1, 1, 2, 4, 1, 3, 1, 3, 1, 2, 5, 2, 4, 2, 3, 1, 3, 1, 4, 1, 3, 4, 1, 2, 5, 1, 1, 2,
      8, 5, 1, 3, 1, 6, 1, 4, 1, 4, 2, 9, 3, 1, 6, 1, 1, 3, 2, 3, 1, 3, 7, 2, 6, 3, 1, 2, 6, 2,
      2, 1, 2, 1, 1, 3, 4, 1, 4, 1, 1, 2, 3, 2, 2, 4, 4, 2, 7, 4, 1, 3, 5, 3, 1, 14, 1, 1, 5, 5,
      5, 8, 3, 5, 1, 2, 3, 1, 2, 4, 2, 4, 3, 1, 4, 4, 7, 5, 4, 2, 2, 2, 2, 6, 8, 3, 5, 3, 1, 12,
      3, 4, 4, 5, 4, 20, 16, 8, 3, 4, 57, 3, 4]⟩,
  ⟨11, 1147, [2, 7, 3, 1, 2, 1, 5, 5, 2, 2, 1, 3, 3, 1, 7, 1, 1, 4, 7, 1, 1, 3, 1, 1, 1, 3, 9, 1,
      2, 4, 1, 5, 1, 2, 2, 3, 2, 1, 5, 3, 2, 1, 1, 2, 2, 1, 5, 3, 1, 1, 4, 1, 4, 1, 1, 1, 2, 2,
      1, 4, 4, 2, 3, 1, 6, 1, 4, 3, 2, 1, 4, 7, 4, 1, 1, 9, 1, 3, 3, 1, 8, 1, 6, 9, 4, 1, 6, 1,
      1, 3, 4, 1, 2, 9, 3, 1, 6, 1, 1, 3, 2, 3, 1, 3, 7, 2, 6, 3, 1, 2, 6, 2, 2, 1, 2, 1, 1, 3,
      2, 2, 6, 1, 2, 3, 2, 2, 4, 4, 2, 7, 4, 1, 3, 5, 3, 1, 14, 1, 1, 5, 5, 5, 8, 3, 5, 1, 2, 3,
      1, 2, 4, 2, 4, 3, 1, 4, 4, 7, 5, 4, 2, 2, 2, 2, 6, 8, 3, 5, 3, 1, 12, 3, 4, 4, 5, 4, 20,
      16, 8, 3, 4, 57, 3, 4]⟩,
  ⟨11, 126, [3, 6, 2, 1, 2, 5, 6, 2, 2, 2, 3, 7, 1, 3, 2, 6, 2, 4, 1, 6, 5, 3, 1, 2, 3, 2, 9, 1,
      1, 2, 1, 1, 3, 3, 1, 3, 2, 2, 3, 1, 1, 1, 3, 1, 2, 1, 1, 2, 3, 1, 8, 4, 8, 4, 1, 3, 3, 7,
      4, 6, 4, 1, 1, 2, 4, 3, 5, 1, 5, 2, 3, 5, 2, 2, 1, 1, 2, 1, 1, 2, 1, 5, 4, 4, 15, 25, 2, 2,
      2, 4, 1, 3, 2, 3, 1, 2, 1, 2, 2, 1, 4, 2, 1, 1, 2, 3, 5, 1, 3, 7, 1, 1, 3, 2, 2, 1, 1, 2,
      2, 2, 1, 8, 1, 3, 1, 40, 2, 2, 2, 4, 1, 3, 2, 3, 1, 2, 1, 2, 2, 1, 4, 2, 1, 1, 2, 3, 5, 1,
      3, 7, 1, 1, 3, 2, 2, 1, 1, 2, 2, 2, 1, 8, 1, 3, 1, 24, 3, 4]⟩,
  ⟨11, 1150, [7, 2, 1, 4, 1, 4, 4, 2, 6, 4, 5, 2, 1, 1, 3, 5, 1, 2, 2, 2, 1, 12, 2, 2, 4, 7, 4,
      2, 2, 1, 1, 3, 4, 1, 2, 2, 3, 1, 2, 5, 1, 3, 7, 4, 1, 1, 3, 7, 4, 4, 1, 1, 2, 3, 2, 8, 7,
      2, 2, 1, 1, 2, 4, 1, 2, 5, 1, 1, 3, 1, 2, 1, 2, 5, 2, 2, 1, 1, 2, 1, 1, 2, 1, 5, 4, 4, 15,
      25, 2, 2, 2, 4, 1, 3, 2, 3, 1, 2, 1, 2, 2, 1, 4, 2, 1, 1, 2, 3, 5, 1, 3, 7, 1, 1, 3, 2, 2,
      1, 1, 2, 2, 2, 1, 8, 1, 3, 1, 40, 2, 2, 2, 4, 1, 3, 2, 3, 1, 2, 1, 2, 2, 1, 4, 2, 1, 1, 2,
      3, 5, 1, 3, 7, 1, 1, 3, 2, 2, 1, 1, 2, 2, 2, 1, 8, 1, 3, 1, 24, 3, 4]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases11_0_valid : cases11_0.all valid = true := by
  decide +kernel

private def cases11_1 : List Certificate := [
  ⟨11, 171, [1, 4, 8, 1, 2, 1, 4, 5, 1, 2, 2, 1, 1, 10, 1, 3, 7, 1, 4, 4, 4, 3, 2, 3, 1, 3, 7, 6,
      2, 2, 5, 5, 5, 7, 1, 4, 3, 4, 1, 3, 1, 1, 3, 1, 3, 13, 3, 4, 16, 32, 13, 6, 17, 7, 1, 3, 4,
      1, 7, 1, 1, 2, 12, 1, 1, 2, 1, 3, 1, 57, 6, 17, 7, 1, 3, 4, 1, 7, 1, 1, 2, 12, 1, 1, 2, 1,
      3, 1]⟩,
  ⟨11, 1195, [1, 4, 8, 1, 2, 1, 4, 5, 1, 2, 2, 2, 5, 5, 1, 3, 7, 5, 3, 4, 1, 4, 1, 3, 1, 2, 2, 2,
      4, 6, 2, 2, 5, 5, 5, 7, 1, 4, 3, 4, 1, 3, 1, 1, 3, 1, 3, 13, 3, 4, 16, 32, 13, 6, 17, 7, 1,
      3, 4, 1, 7, 1, 1, 2, 12, 1, 1, 2, 1, 3, 1, 57, 6, 17, 7, 1, 3, 4, 1, 7, 1, 1, 2, 12, 1, 1,
      2, 1, 3, 1]⟩,
  ⟨11, 206, [2, 4, 3, 1, 2, 2, 4, 1, 5, 1, 2, 1, 4, 3, 6, 3, 3, 12, 1, 1, 5, 1, 4, 2, 4, 2, 4, 8,
      1, 3, 1, 3, 1, 5, 3, 1, 14, 1, 4, 3, 14, 12, 6, 1, 1, 24, 7, 5, 10, 1, 7, 1, 1, 6, 8, 1, 1,
      12, 2, 2, 2, 1, 3, 6, 27, 1, 8, 22, 16, 1, 7, 1, 1, 6, 8, 1, 1, 12, 2, 2, 2, 1, 3, 6, 27,
      1, 8, 23, 5, 4, 20, 16]⟩,
  ⟨11, 1230, [2, 1, 3, 1, 2, 1, 2, 1, 1, 1, 3, 6, 3, 1, 3, 1, 3, 6, 3, 13, 3, 1, 14, 1, 1, 16, 3,
      4, 7, 2, 2, 14, 2, 10, 4, 16, 4, 2, 1, 1, 24, 7, 5, 10, 1, 7, 1, 1, 6, 8, 1, 1, 12, 2, 2,
      2, 1, 3, 6, 27, 1, 8, 22, 16, 1, 7, 1, 1, 6, 8, 1, 1, 12, 2, 2, 2, 1, 3, 6, 27, 1, 8, 23,
      5, 4, 20, 16]⟩,
  ⟨11, 223, [1, 5, 2, 3, 3, 3, 5, 12, 6, 2, 1, 1, 6, 8, 1, 3, 5, 5, 2, 5, 4, 5, 2, 1, 1, 2, 10,
      2, 1, 1, 2, 1, 3, 6, 4, 4, 12, 6, 22, 3, 1, 2, 3, 5, 4, 1, 1, 2, 4, 6, 2, 1, 3, 5, 7, 1, 1,
      2, 10, 3, 3, 1, 3, 6, 4, 4, 12, 6, 22, 3, 3, 3, 1, 4, 4, 1, 3, 4, 6, 2, 1, 3, 5, 7, 1, 1,
      2, 10, 3, 3, 1, 3, 6, 4, 4, 12, 6, 26, 6, 10, 24, 16]⟩,
  ⟨11, 1247, [1, 5, 2, 3, 3, 3, 1, 4, 12, 10, 2, 3, 5, 12, 1, 8, 3, 1, 3, 2, 4, 10, 16, 10, 16,
      6, 2, 20, 3, 1, 2, 3, 5, 4, 1, 1, 2, 4, 6, 2, 1, 3, 5, 7, 1, 1, 2, 10, 3, 3, 1, 3, 6, 4, 4,
      12, 6, 22, 3, 3, 3, 1, 4, 4, 1, 3, 4, 6, 2, 1, 3, 5, 7, 1, 1, 2, 10, 3, 3, 1, 3, 6, 4, 4,
      12, 6, 26, 6, 10, 24, 16]⟩,
  ⟨11, 239, [9, 1, 2, 1, 1, 8, 1, 1, 3, 3, 8, 1, 5, 5, 5, 1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 2, 2, 2,
      1, 1, 6, 5, 2, 2, 1, 3, 2, 7, 2, 2, 3, 1, 1, 5, 1, 5, 3, 1, 4, 4, 2, 2, 2, 4, 5, 2, 2, 1,
      1, 5, 1, 4, 3, 12, 1, 4, 1, 2, 2, 1, 6, 1, 4, 5, 1, 1, 6, 1, 3, 1, 1, 1, 7, 1, 2, 1, 1, 3,
      2, 1, 1, 1, 3, 3, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 7, 5, 2, 1, 1, 1, 2, 4, 5, 1, 1, 3, 1,
      2, 4, 1, 3, 1, 3, 1, 1, 5, 2, 1, 3, 1, 9, 1, 7, 1, 1, 2, 1, 1, 8, 1, 2, 2, 2, 3, 2, 4, 3,
      1, 3, 1, 3, 2, 6, 1, 1, 5, 1, 5, 1, 2, 2, 5, 5, 2, 2, 1, 1, 2, 4, 1, 5, 2, 1, 3, 1, 1, 4,
      8, 3, 3, 1, 8, 1, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 2, 1, 1, 7, 3, 2, 3, 8, 1, 2, 1, 12, 1,
      2, 3, 1, 4, 4, 1, 3, 4, 1, 8, 3, 4, 9, 1, 2, 12, 4, 10, 10, 1, 29, 2, 1]⟩,
  ⟨11, 1263, [2, 5, 1, 1, 3, 1, 1, 3, 1, 5, 1, 1, 2, 2, 1, 4, 4, 4, 4, 3, 6, 2, 1, 1, 1, 1, 2, 3,
      1, 1, 2, 4, 1, 3, 3, 6, 1, 3, 1, 1, 2, 2, 6, 1, 6, 5, 3, 4, 1, 1, 2, 2, 2, 6, 3, 3, 3, 8,
      1, 3, 1, 5, 4, 1, 2, 8, 1, 3, 1, 3, 1, 3, 1, 2, 2, 1, 3, 1, 3, 1, 2, 1, 2, 8, 2, 1, 1, 3,
      1, 1, 1, 3, 1, 1, 6, 1, 1, 1, 1, 1, 4, 3, 2, 3, 2, 1, 1, 1, 2, 2, 2, 1, 1, 2, 3, 5, 3, 1,
      1, 1, 1, 4, 5, 1, 1, 3, 3, 8, 1, 1, 2, 1, 6, 1, 2, 3, 1, 9, 1, 7, 1, 1, 2, 1, 1, 8, 1, 2,
      2, 2, 3, 2, 4, 3, 1, 3, 1, 3, 2, 6, 1, 1, 5, 1, 5, 1, 2, 2, 5, 5, 2, 2, 1, 1, 2, 4, 1, 5,
      2, 1, 3, 1, 1, 4, 8, 3, 3, 1, 8, 1, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 2, 1, 1, 7, 3, 2, 3,
      8, 1, 2, 1, 12, 1, 2, 3, 1, 4, 4, 1, 3, 4, 1, 8, 3, 4, 9, 1, 2, 12, 4, 10, 10, 1, 29, 2,
      1]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases11_1_valid : cases11_1.all valid = true := by
  decide +kernel

private def cases11_2 : List Certificate := [
  ⟨11, 255, [1, 9, 2, 5, 1, 4, 1, 1, 2, 1, 1, 2, 4, 5, 1, 15, 1, 3, 13, 3, 4, 55, 1, 2, 1, 3, 4,
      1, 4, 1, 3, 2, 2, 4, 5, 4, 4, 8, 1, 3, 13, 3, 4, 16, 39, 1, 2, 1, 3, 4, 1, 4, 1, 3, 2, 2,
      4, 5, 4, 4, 8, 1, 3, 13, 3, 4, 16, 32]⟩,
  ⟨11, 1279, [1, 5, 1, 2, 1, 1, 1, 1, 4, 5, 2, 2, 1, 1, 2, 4, 1, 4, 1, 4, 3, 5, 3, 1, 3, 13, 3,
      4, 55, 1, 2, 1, 3, 4, 1, 4, 1, 3, 2, 2, 4, 5, 4, 4, 8, 1, 3, 13, 3, 4, 16, 39, 1, 2, 1, 3,
      4, 1, 4, 1, 3, 2, 2, 4, 5, 4, 4, 8, 1, 3, 13, 3, 4, 16, 32]⟩,
  ⟨11, 314, [2, 4, 5, 4, 2, 6, 5, 1, 10, 3, 1, 3, 3, 1, 1, 1, 3, 2, 2, 1, 2, 1, 1, 1, 1, 1, 7, 3,
      2, 1, 1, 5, 1, 6, 1, 1, 3, 1, 3, 1, 3, 1, 1, 2, 3, 3, 1, 1, 1, 2, 1, 3, 1, 1, 1, 2, 2, 2,
      4, 2, 2, 1, 3, 4, 2, 4, 1, 1, 1, 3, 1, 2, 1, 1, 6, 2, 1, 1, 2, 2, 1, 6, 2, 1, 3, 1, 9, 7,
      3, 6, 1, 1, 4, 6, 2, 2, 3, 2, 1, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 4, 4, 1, 2, 2, 1, 6, 1, 7,
      1, 3, 1, 1, 2, 1, 4, 1, 1, 1, 1, 3, 1, 2, 1, 8, 1, 3, 1, 9, 5, 2, 3, 1, 4, 4, 1, 3, 4, 1,
      5, 4, 8, 8, 10, 1, 2, 2, 2, 3, 7, 8, 39, 1, 2, 2, 1, 1, 10, 8]⟩,
  ⟨11, 1338, [11, 1, 1, 4, 10, 1, 2, 1, 3, 4, 4, 1, 3, 1, 2, 1, 4, 1, 4, 1, 1, 2, 2, 6, 3, 2, 3,
      2, 2, 4, 4, 3, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 7, 1, 2, 2, 3, 1, 1, 1, 2, 4, 1, 1, 2, 1, 4,
      1, 1, 5, 2, 5, 1, 1, 3, 1, 1, 1, 1, 1, 6, 2, 1, 1, 2, 2, 1, 6, 2, 1, 3, 1, 9, 7, 3, 6, 1,
      1, 4, 6, 2, 2, 3, 2, 1, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 4, 4, 1, 2, 2, 1, 6, 1, 7, 1, 3, 1,
      1, 2, 1, 4, 1, 1, 1, 1, 3, 1, 2, 1, 8, 1, 3, 1, 9, 5, 2, 3, 1, 4, 4, 1, 3, 4, 1, 5, 4, 8,
      8, 10, 1, 2, 2, 2, 3, 7, 8, 39, 1, 2, 2, 1, 1, 10, 8]⟩,
  ⟨11, 318, [3, 7, 1, 1, 1, 1, 1, 3, 1, 6, 2, 1, 8, 3, 2, 1, 1, 5, 2, 1, 1, 1, 4, 2, 1, 1, 2, 3,
      1, 4, 1, 1, 2, 1, 2, 1, 8, 1, 3, 4, 3, 2, 3, 1, 4, 1, 1, 2, 3, 1, 3, 4, 1, 2, 2, 3, 6, 5,
      1, 4, 4, 4, 1, 1, 3, 1, 1, 2, 3, 8, 2, 3, 4, 10, 1, 5, 2, 4, 5, 5, 4, 1, 2, 3, 5, 1, 1, 3,
      2, 4, 1, 1, 1, 4, 4, 1, 1, 4, 6, 3, 1, 1, 4, 1, 10, 2, 1, 1, 1, 1, 4, 5, 6, 2, 3, 1, 3, 1,
      3, 3, 1, 4, 2, 3, 1, 6, 6, 7, 16, 5, 4, 4, 3, 4, 8, 1, 2, 2, 1, 2, 3, 2, 2, 1, 1, 2, 2, 2,
      1, 1, 4, 4, 4, 24, 3, 1, 2, 3, 5, 4, 1, 3, 4, 1, 5, 4, 4]⟩,
  ⟨11, 1342, [6, 1, 1, 4, 1, 10, 2, 3, 1, 5, 2, 3, 1, 1, 3, 2, 4, 6, 3, 12, 3, 2, 1, 10, 4, 2, 2,
      1, 2, 2, 3, 1, 4, 1, 1, 2, 3, 1, 3, 4, 1, 2, 2, 3, 9, 1, 1, 4, 1, 10, 2, 1, 1, 1, 1, 4, 2,
      4, 2, 5, 4, 10, 1, 5, 2, 4, 5, 5, 4, 1, 2, 3, 5, 1, 1, 3, 2, 4, 1, 1, 1, 4, 4, 1, 1, 4, 6,
      3, 1, 1, 4, 1, 10, 2, 1, 1, 1, 1, 4, 5, 6, 2, 3, 1, 3, 1, 3, 3, 1, 4, 2, 3, 1, 6, 6, 7, 16,
      5, 4, 4, 3, 4, 8, 1, 2, 2, 1, 2, 3, 2, 2, 1, 1, 2, 2, 2, 1, 1, 4, 4, 4, 24, 3, 1, 2, 3, 5,
      4, 1, 3, 4, 1, 5, 4, 4]⟩,
  ⟨11, 367, [2, 6, 2, 1, 7, 4, 4, 2, 2, 14, 2, 4, 4, 5, 1, 2, 3, 1, 2, 4, 9, 5, 4, 2, 2, 3, 5, 2,
      2, 2, 2, 4, 1, 9, 4, 4, 7, 7, 6, 18, 2, 2, 5, 3, 2, 3, 6, 1, 8, 7, 5, 11, 1, 4, 2, 2, 2, 2,
      2, 2, 1, 5, 8, 2, 9, 13, 4, 16, 7, 16, 5, 11, 5, 10, 22, 8, 4, 4, 20, 6, 22, 12, 4, 40,
      32]⟩,
  ⟨11, 1391, [1, 1, 4, 4, 4, 4, 4, 12, 10, 2, 8, 5, 3, 3, 7, 9, 1, 4, 2, 2, 2, 2, 3, 1, 4, 2, 2,
      2, 2, 2, 2, 1, 5, 4, 12, 3, 7, 6, 2, 1, 1, 5, 1, 4, 2, 3, 7, 4, 5, 1, 5, 1, 8, 7, 5, 11, 1,
      4, 2, 2, 2, 2, 2, 2, 1, 5, 8, 2, 9, 13, 4, 16, 7, 16, 5, 11, 5, 10, 22, 8, 4, 4, 20, 6, 22,
      12, 4, 40, 32]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases11_2_valid : cases11_2.all valid = true := by
  decide +kernel

private def cases11_3 : List Certificate := [
  ⟨11, 383, [1, 5, 3, 1, 3, 1, 4, 5, 1, 3, 12, 3, 2, 5, 1, 2, 2, 1, 1, 2, 2, 5, 6, 7, 1, 2, 1, 4,
      5, 1, 4, 2, 1, 7, 1, 1, 2, 1, 5, 6, 4, 8, 1, 2, 1, 1, 2, 4, 5, 1, 1, 2, 4, 9, 3, 5, 2, 1,
      1, 1, 2, 1, 3, 7, 6, 7, 1, 2, 1, 4, 5, 1, 3, 1, 2, 1, 7, 1, 1, 2, 1, 5, 6, 4, 10, 2, 1, 3,
      14, 6, 6, 10, 1, 1, 4, 7, 3, 6, 4, 7, 5, 4, 4, 4, 27]⟩,
  ⟨11, 1407, [1, 6, 3, 2, 2, 10, 3, 8, 4, 3, 5, 2, 1, 4, 1, 1, 2, 2, 5, 6, 7, 1, 2, 1, 4, 5, 1,
      4, 2, 1, 7, 1, 1, 2, 1, 5, 6, 4, 8, 1, 2, 1, 1, 2, 4, 5, 1, 1, 2, 4, 9, 3, 5, 2, 1, 1, 1,
      2, 1, 3, 7, 6, 7, 1, 2, 1, 4, 5, 1, 3, 1, 2, 1, 7, 1, 1, 2, 1, 5, 6, 4, 10, 2, 1, 3, 14, 6,
      6, 10, 1, 1, 4, 7, 3, 6, 4, 7, 5, 4, 4, 4, 27]⟩,
  ⟨11, 427, [1, 9, 3, 1, 1, 2, 1, 4, 4, 2, 1, 2, 2, 5, 5, 4, 1, 3, 3, 1, 7, 1, 3, 1, 5, 6, 4, 8,
      1, 1, 1, 2, 1, 1, 1, 3, 1, 4, 1, 1, 4, 12, 2, 1, 1, 3, 2, 2, 3, 2, 6, 3, 1, 5, 3, 2, 3, 2,
      1, 4, 2, 3, 1, 6, 1, 9, 6, 1, 8, 1, 12, 2, 1, 1, 2, 14, 6, 6, 10, 1, 5, 7, 3, 6, 4, 7, 5,
      4, 4, 4, 6, 1, 1, 2, 1, 3, 1, 1, 6, 1, 1, 2, 44, 1, 1, 2, 1, 3, 1, 1, 6, 1, 1, 2, 1, 11, 1,
      1, 2, 1, 3, 1]⟩,
  ⟨11, 1451, [1, 9, 3, 1, 1, 2, 1, 4, 4, 2, 1, 2, 2, 5, 5, 4, 1, 3, 3, 1, 9, 6, 1, 8, 1, 10, 1,
      1, 1, 2, 1, 1, 1, 3, 1, 4, 1, 1, 4, 12, 2, 1, 1, 3, 2, 2, 3, 2, 6, 3, 1, 5, 3, 2, 3, 2, 1,
      4, 2, 3, 1, 6, 1, 9, 6, 1, 8, 1, 12, 2, 1, 1, 2, 14, 6, 6, 10, 1, 5, 7, 3, 6, 4, 7, 5, 4,
      4, 4, 6, 1, 1, 2, 1, 3, 1, 1, 6, 1, 1, 2, 44, 1, 1, 2, 1, 3, 1, 1, 6, 1, 1, 2, 1, 11, 1, 1,
      2, 1, 3, 1]⟩,
  ⟨11, 447, [2, 4, 1, 2, 3, 2, 3, 6, 1, 3, 7, 1, 3, 1, 4, 1, 2, 6, 3, 3, 15, 4, 5, 5, 1, 4, 2, 3,
      1, 1, 4, 1, 4, 1, 1, 3, 1, 4, 2, 2, 2, 1, 9, 1, 2, 1, 4, 1, 2, 1, 5, 1, 2, 4, 2, 3, 3, 1,
      1, 3, 1, 2, 2, 1, 1, 1, 1, 2, 1, 3, 12, 1, 1, 4, 7, 9, 3, 4, 7, 6, 2, 1, 5, 7, 3, 6, 2, 1,
      3, 3, 1, 4, 4, 1, 1, 2, 4, 6, 2, 1, 1, 2, 5, 1, 6, 1, 1, 2, 12, 1, 3, 3, 1, 4, 4, 1, 1, 2,
      4, 6, 2, 1, 3, 5, 7, 1, 3, 4, 6, 3, 1, 2, 1, 3, 6, 8, 12, 6, 10, 16, 6, 10, 8]⟩,
  ⟨11, 1471, [6, 1, 1, 1, 2, 1, 10, 1, 1, 2, 2, 2, 5, 3, 1, 1, 2, 2, 6, 1, 4, 4, 3, 11, 1, 1, 2,
      1, 3, 5, 1, 1, 2, 1, 6, 2, 4, 3, 1, 2, 4, 2, 3, 2, 3, 2, 1, 4, 4, 1, 1, 1, 2, 1, 5, 1, 5,
      3, 4, 5, 3, 1, 1, 3, 1, 2, 2, 1, 1, 1, 1, 2, 1, 3, 12, 1, 1, 4, 7, 9, 3, 4, 7, 6, 2, 1, 5,
      7, 3, 6, 2, 1, 3, 3, 1, 4, 4, 1, 1, 2, 4, 6, 2, 1, 1, 2, 5, 1, 6, 1, 1, 2, 12, 1, 3, 3, 1,
      4, 4, 1, 1, 2, 4, 6, 2, 1, 3, 5, 7, 1, 3, 4, 6, 3, 1, 2, 1, 3, 6, 8, 12, 6, 10, 16, 6, 10,
      8]⟩,
  ⟨11, 479, [1, 7, 2, 1, 7, 6, 2, 2, 5, 1, 4, 2, 1, 1, 1, 1, 1, 4, 5, 1, 3, 1, 3, 5, 5, 2, 2, 3,
      2, 1, 2, 2, 2, 4, 2, 3, 1, 6, 1, 4, 4, 1, 4, 1, 4, 3, 1, 1, 1, 1, 5, 1, 2, 6, 2, 6, 2, 7,
      6, 11, 6, 4, 7, 7, 5, 1, 2, 6, 7, 3, 1, 5, 2, 2, 6, 1, 5, 4, 4, 3, 9, 3, 3, 2, 22, 18, 7,
      9, 3, 3, 13, 3, 8, 2, 6, 10, 16, 6, 2, 24, 6, 10, 24, 16]⟩,
  ⟨11, 1503, [1, 1, 5, 3, 2, 6, 6, 2, 2, 5, 1, 4, 3, 4, 1, 9, 5, 6, 1, 8, 1, 2, 1, 2, 2, 3, 2, 2,
      1, 6, 8, 1, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 3, 3, 1, 2, 1, 5, 1, 2, 6, 2, 2, 4, 2, 7, 6, 11,
      6, 4, 7, 7, 5, 1, 2, 6, 7, 3, 1, 5, 2, 2, 6, 1, 5, 4, 4, 3, 9, 3, 3, 2, 22, 18, 7, 9, 3, 3,
      13, 3, 8, 2, 6, 10, 16, 6, 2, 24, 6, 10, 24, 16]⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem cases11_3_valid : cases11_3.all valid = true := by
  decide +kernel

private def certificates : List Certificate :=
  cases2_0 ++
    cases4_0 ++
    cases7_0 ++
    cases8_0 ++
    cases9_0 ++
    cases9_1 ++
    cases10_0 ++
    cases10_1 ++
    cases11_0 ++
    cases11_1 ++
    cases11_2 ++
    cases11_3

private theorem certificates_valid : certificates.all valid = true := by
  simp only [certificates, List.all_append,
    cases2_0_valid, cases4_0_valid, cases7_0_valid, cases8_0_valid, cases9_0_valid,
    cases9_1_valid, cases10_0_valid, cases10_1_valid, cases11_0_valid, cases11_1_valid,
    cases11_2_valid, cases11_3_valid, Bool.and_true]

private def covered (d : ℕ) : Bool := certificates.any (hasResidue d)

theorem of_covered (d : ℕ) (h : covered d = true) : IsPivot d := by
  obtain ⟨c, hmem, hmatch⟩ := List.any_eq_true.mp h
  exact lift c (List.all_eq_true.mp certificates_valid c hmem) d hmatch

end MonskyCertificates

namespace OMA.R_mo_330240_R3

open MonskyLift MonskyCertificates

def H1 : Prop := ∀ d : ℕ, d % 2 = 0 → covered d = false → IsPivot d

def H2 : Prop := ∀ d : ℕ, d % 2 = 1 → covered d = false → IsPivot d

theorem main : H1 → H2 → type_of% @OMA.S_mo_330240.main := by
  intro even odd
  apply ofPivots
  intro d
  cases h : covered d with
  | true => exact of_covered d h
  | false =>
    by_cases he : d % 2 = 0
    · exact even d he h
    · exact odd d (by omega) h

end OMA.R_mo_330240_R3
