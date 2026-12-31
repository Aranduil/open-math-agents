import OMAReductions.R_oeis_a306227_R2

-- Reduction oeis-a306227.R2.H1.R1 of step oeis-a306227.R2.H1
-- Credit: @GTXFerrari

/-!
# Complete periods and short intervals in A306227

Source https://oeis.org/A306227. The assigned step concerns the
weaker sum with a fourth power and two triangular numbers, allowing
equal triangulars. It is implied by positivity in each adjacent pair.

The signed sum of divisors modulo four factors into nonnegative
local weights. Pairing d with N/d keeps only d at most sqrt N,
using both the strict and the weak cutoff to count the square
diagonal once. Reversing the order leaves a quartic root count
in a prefix interval for each modulus. The prefix splits into
complete periods and a single remaining interval shorter than d.

Neither of the two estimates is known here. They involve only
quartic congruences. Together they imply a quantitative bound on
the total divisor weight without any exceptional list.
-/

namespace OMA.R_oeis_a306227_R2_H1_R1
open Finset Nat ArithmeticFunction

/-- Complete periods only. This uses full residue counts, with
a zero coefficient as soon as d exceeds the available length. -/
def H1 : Prop :=
  let R := fun m d h : ℕ =>
    (((range h).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d])).card : ℤ)
  let L := fun m t d : ℕ => Nat.sqrt (Nat.sqrt ((4*m+t-d^2)/4)) + 1
  let C := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * ((L m t d / d : ℕ) : ℤ) * R m d d
  let M := fun m => C m 0 + C m 1
  ∀ n : ℕ, 0 < n → (Nat.sqrt n.sqrt.sqrt : ℤ) < M (n-1) + M n

/-- The combined terminal intervals may have negative weight.
Bound this loss by fifteen sixteenths of the complete-period sum.
The two neighbors and both hyperbola halves are combined before
taking this one-sided estimate. -/
def H2 : Prop :=
  let R := fun m d h : ℕ =>
    (((range h).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d])).card : ℤ)
  let L := fun m t d : ℕ => Nat.sqrt (Nat.sqrt ((4*m+t-d^2)/4)) + 1
  let C := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * ((L m t d / d : ℕ) : ℤ) * R m d d
  let M := fun m => C m 0 + C m 1
  let U := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * R m d (L m t d % d)
  let E := fun m => U m 0 + U m 1
  ∀ n : ℕ, 0 < n → 0 ≤ 15 * (M (n-1) + M n) + 16 * (E (n-1) + E n)

/-- Euler factors of the sum of the real character modulo four. -/
theorem local_factors (N : ℕ) (nz : N ≠ 0) :
    (∑ d ∈ N.divisors, ZMod.χ₄ d) =
      ∏ p ∈ N.primeFactors, ∑ i ∈ range (padicValNat p N + 1), (ZMod.χ₄ p)^i := by
  let f : ArithmeticFunction ℤ := ⟨fun d => ZMod.χ₄ d,by simp⟩
  have mult : f.IsMultiplicative := by
    constructor
    · change ZMod.χ₄ (1:ℕ) = 1
      simp
    intro a b _
    change ZMod.χ₄ (a*b:ℕ) = ZMod.χ₄ a * ZMod.χ₄ b
    rw [Nat.cast_mul,map_mul]
  let F := f * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have hm : F.IsMultiplicative := mult.mul isMultiplicative_zeta.natCast
  have e (n : ℕ) : F n = ∑ d ∈ n.divisors, ZMod.χ₄ d := coe_mul_zeta_apply
  rw [← e,hm.multiplicative_factorization _ nz,Finsupp.prod,Nat.support_factorization]
  refine prod_congr rfl (fun p hp => ?_)
  have prime := (Nat.mem_primeFactors.mp hp).1
  rw [e,Nat.sum_divisors_prime_pow prime,Nat.factorization_def _ prime]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_pow,map_pow]

lemma inert_sum (e : ℕ) :
    (∑ i ∈ range (e+1), (-1:ℤ)^i) = if Even e then 1 else 0 := by
  have h := geom_sum_mul (-1:ℤ) (e+1)
  rw [pow_succ] at h
  split
  · rename_i he
    rw [he.neg_one_pow] at h
    linarith
  · rename_i ho
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at h
    linarith

/-- For an odd argument, the character sum is positive exactly
when the inert-prime valuations are all even. -/
theorem signed_divisors {N : ℕ} (one : N%4 = 1) :
    (0 < ∑ d ∈ N.divisors, ZMod.χ₄ d) ↔
      ∀ p ∈ N.primeFactors, p%4=3 → Even (padicValNat p N) := by
  rw [local_factors _ (by omega : N ≠ 0)]
  constructor
  · intro pos p hp bad
    by_contra odd
    apply pos.ne'
    apply prod_eq_zero hp
    simp_rw [ZMod.χ₄_nat_three_mod_four bad]
    rw [inert_sum,if_neg odd]
  intro good
  apply prod_pos
  intro p hp
  have odd : p%2 ≠ 0 := by
    intro h
    have div := dvd_trans (dvd_of_mod_eq_zero h) (Nat.mem_primeFactors.mp hp).2.1
    omega
  rcases (show p%4=1 ∨ p%4=3 by omega) with h|h
  · simp [ZMod.χ₄_nat_one_mod_four h]
  · simp_rw [ZMod.χ₄_nat_three_mod_four h]
    rw [inert_sum,if_pos (good p hp h)]
    decide

lemma mirror_sign {N d : ℕ} (one : N%4 = 1) (hd : d ∈ N.divisors) :
    ZMod.χ₄ (N / d : ℕ) = ZMod.χ₄ d := by
  have h : ZMod.χ₄ d * ZMod.χ₄ (N/d:ℕ) = 1 := by
    rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    exact ZMod.χ₄_nat_one_mod_four one
  have sign : ZMod.χ₄ d = 0 ∨ ZMod.χ₄ d = 1 ∨ ZMod.χ₄ d = -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> simp
  rcases sign with e|e|e <;> rw [e] at h ⊢ <;> linarith

lemma mirror_cut {N d : ℕ} (hd : d ∈ N.divisors) :
    (N/d)^2 < N ↔ N < d^2 := by
  have pos := Nat.pos_of_mem_divisors hd
  have qp := Nat.div_pos (Nat.divisor_le hd) pos
  have eq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  calc
    _ ↔ (N/d)*(N/d) < d*(N/d) := by rw [pow_two,eq]
    _ ↔ N/d < d := Nat.mul_lt_mul_right qp
    _ ↔ d*(N/d) < d*d := (Nat.mul_lt_mul_left pos).symm
    _ ↔ _ := by rw [pow_two,eq]

/-- There are two lower halves, one strict and one weak. This
counts the diagonal exactly once, with its correct sign. -/
theorem pair_hyperbola {N : ℕ} (one : N%4=1) :
    (∑ d ∈ N.divisors, ZMod.χ₄ d) =
      (∑ d ∈ N.divisors with d^2 < N, ZMod.χ₄ d) +
      (∑ d ∈ N.divisors with d^2 ≤ N, ZMod.χ₄ d) := by
  have small :
      (∑ d ∈ N.divisors with d^2 < N, ZMod.χ₄ d) =
      (∑ d ∈ N.divisors with ¬d^2 ≤ N, ZMod.χ₄ d) := by
    rw [sum_filter,sum_filter,← Nat.sum_div_divisors N (fun d => if d^2 < N then ZMod.χ₄ d else 0)]
    refine sum_congr rfl fun d hd => ?_
    simp only [mirror_cut hd,mirror_sign one hd,not_le]
  rw [small,add_comm,sum_filter_add_sum_filter_not]

lemma fourth_cut (x m : ℕ) :
    x < m.sqrt.sqrt + 1 ↔ x^4 ≤ m := by
  rw [Nat.lt_succ_iff,Nat.le_sqrt',Nat.le_sqrt',← pow_mul]

lemma column_cut (x m t d : ℕ) (hd : d ≤ Nat.sqrt (4*m+t)) :
    x < Nat.sqrt (Nat.sqrt ((4*m+t-d^2)/4)) + 1 ↔ 4*x^4+d^2 ≤ 4*m+t := by
  have h := Nat.le_sqrt'.mp hd
  rw [fourth_cut,Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  omega

lemma residue_divides {m x : ℕ} (hx : x^4 ≤ m) (d : ℕ) :
    4*x^4 ≡ 4*m+1 [MOD d] ↔ d ∣ 4*(m-x^4)+1 := by
  rw [Nat.modEq_iff_dvd' (by omega : 4*x^4 ≤ 4*m+1)]
  rw [show 4*m+1-4*x^4 = 4*(m-x^4)+1 by omega]

/-- Change the order of summation. For t=0 count the strict
half and for t=1 count the weak half. The fourth-power range
depends on the modulus after this interchange. -/
theorem transpose (m t : ℕ) (ht : t ≤ 1) :
  let R := fun m d h : ℕ =>
    (((range h).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d])).card : ℤ)
  let L := fun m t d : ℕ => Nat.sqrt (Nat.sqrt ((4*m+t-d^2)/4)) + 1
  (∑ x ∈ range (m.sqrt.sqrt+1),
    ∑ d ∈ (4*(m-x^4)+1).divisors with d^2 ≤ 4*(m-x^4)+t, ZMod.χ₄ d) =
    ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)), ZMod.χ₄ d * R m d (L m t d) := by
  intro R L
  let X := range (m.sqrt.sqrt+1)
  let D := Icc 1 (Nat.sqrt (4*m+t))
  let P := fun x d : ℕ => 4*x^4+d^2 ≤ 4*m+t ∧ 4*x^4 ≡ 4*m+1 [MOD d]
  have e (x : ℕ) (hx : x ∈ X) :
      ((4*(m-x^4)+1).divisors.filter (fun d => d^2 ≤ 4*(m-x^4)+t)) =
        D.filter (P x) := by
    have h := (fourth_cut x m).mp (mem_range.mp hx)
    ext d
    simp only [D,P,mem_filter,mem_Icc,Nat.le_sqrt',residue_divides h]
    constructor
    · rintro ⟨hm,cut⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hm,by omega⟩,by omega,Nat.dvd_of_mem_divisors hm⟩
    · rintro ⟨_,cut,div⟩
      exact ⟨Nat.mem_divisors.mpr ⟨div,by omega⟩,by omega⟩
  calc
    _ = ∑ x ∈ X, ∑ d ∈ D, if P x d then ZMod.χ₄ d else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [e x hx,sum_filter]
    _ = ∑ d ∈ D, ∑ x ∈ X, if P x d then ZMod.χ₄ d else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      have cut (x) : x < L m t d ↔ 4*x^4+d^2 ≤ 4*m+t :=
        column_cut x m t d (mem_Icc.mp hd).2
      have eq : X.filter (fun x => P x d) =
          (range (L m t d)).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d]) := by
        ext x
        simp only [X,P,mem_filter,mem_range,fourth_cut,cut]
        exact ⟨fun h => h.2,fun h => ⟨by omega,h⟩⟩
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm]


lemma shift_root (m d a x : ℕ) :
    4*(d*a+x)^4 ≡ 4*m+1 [MOD d] ↔ 4*x^4 ≡ 4*m+1 [MOD d] := by
  have e : d*a+x ≡ x [MOD d] := by simp [Nat.ModEq,Nat.add_mod]
  have eq := (e.pow 4).mul_left 4
  exact ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩

/-- Count a prefix by stripping all complete periods at once. -/
theorem complete_period (m d h : ℕ) :
  let R := fun m d h : ℕ =>
    (((range h).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d])).card : ℤ)
  R m d h = ((h/d:ℕ):ℤ) * R m d d + R m d (h%d) := by
  intro R
  have add (a t : ℕ) : R m d (d*a+t) = R m d (d*a) + R m d t := by
    unfold R
    simp only [Finset.card_filter,Finset.sum_range_add,shift_root,Nat.cast_add]
  have blocks (a : ℕ) : R m d (d*a) = (a:ℤ)*R m d d := by
    induction a with
    | zero => simp [R]
    | succ a ih =>
      rw [Nat.mul_succ,add,ih,Nat.cast_succ]
      ring
  have split := add (h/d) (h%d)
  rw [Nat.div_add_mod,blocks] at split
  exact split

theorem split_slice (m t : ℕ) (ht : t ≤ 1) :
  let R := fun m d h : ℕ =>
    (((range h).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d])).card : ℤ)
  let L := fun m t d : ℕ => Nat.sqrt (Nat.sqrt ((4*m+t-d^2)/4)) + 1
  let C := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * ((L m t d / d : ℕ) : ℤ) * R m d d
  let U := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * R m d (L m t d % d)
  (∑ x ∈ range (m.sqrt.sqrt+1),
    ∑ d ∈ (4*(m-x^4)+1).divisors with d^2 ≤ 4*(m-x^4)+t, ZMod.χ₄ d) =
    C m t + U m t := by
  intro R L C U
  have h :
      (∑ x ∈ range (m.sqrt.sqrt+1),
        ∑ d ∈ (4*(m-x^4)+1).divisors with d^2 ≤ 4*(m-x^4)+t, ZMod.χ₄ d) =
      ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)), ZMod.χ₄ d * R m d (L m t d) :=
    transpose m t ht
  rw [h]
  unfold C U
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  have e : R m d (L m t d) =
      ((L m t d / d : ℕ) : ℤ)*R m d d + R m d (L m t d % d) :=
    complete_period m d (L m t d)
  rw [e,mul_add,mul_assoc]

/-- Unconditional identity for every nonnegative argument. -/
theorem divisor_identity (m : ℕ) :
  let R := fun m d h : ℕ =>
    (((range h).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d])).card : ℤ)
  let L := fun m t d : ℕ => Nat.sqrt (Nat.sqrt ((4*m+t-d^2)/4)) + 1
  let C := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * ((L m t d / d : ℕ) : ℤ) * R m d d
  let M := fun m => C m 0 + C m 1
  let U := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * R m d (L m t d % d)
  let E := fun m => U m 0 + U m 1
  let T := fun m : ℕ => ∑ x ∈ range (m.sqrt.sqrt+1),
    ∑ d ∈ (4*(m-x^4)+1).divisors, ZMod.χ₄ (d : ℕ)
  T m = M m + E m := by
  intro R L C M U E T
  let S := fun t : ℕ => ∑ x ∈ range (m.sqrt.sqrt+1),
    ∑ d ∈ (4*(m-x^4)+1).divisors with d^2 ≤ 4*(m-x^4)+t, ZMod.χ₄ d
  have hs (t : ℕ) (ht : t ≤ 1) : S t = C m t + U m t := split_slice m t ht
  unfold M E
  rw [add_add_add_comm,← hs 0 (by decide),← hs 1 (by decide)]
  unfold S T
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hp := pair_hyperbola (N := 4*(m-x^4)+1) (by omega)
  simpa only [Nat.lt_succ_iff,Nat.add_zero] using hp

lemma nonnegative_row (m x : ℕ) :
    0 ≤ ∑ d ∈ (4*(m-x^4)+1).divisors, ZMod.χ₄ (d : ℕ) := by
  have h := signed_divisors (N := 4*(m-x^4)+1) (by omega)
  by_cases good : ∀ p ∈ (4*(m-x^4)+1).primeFactors, p%4=3 →
      Even (padicValNat p (4*(m-x^4)+1))
  · exact (h.mpr good).le
  push Not at good
  obtain ⟨p,hp,bad,odd⟩ := good
  rw [local_factors _ (by omega)]
  apply le_of_eq
  symm
  apply prod_eq_zero hp
  simp_rw [ZMod.χ₄_nat_three_mod_four bad]
  rw [inert_sum,if_neg odd]

/-- Exact test, with no lower bound hypothesis. -/
theorem exact_gap_test (m : ℕ) :
  let R := fun m d h : ℕ =>
    (((range h).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d])).card : ℤ)
  let L := fun m t d : ℕ => Nat.sqrt (Nat.sqrt ((4*m+t-d^2)/4)) + 1
  let C := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * ((L m t d / d : ℕ) : ℤ) * R m d d
  let M := fun m => C m 0 + C m 1
  let U := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * R m d (L m t d % d)
  let E := fun m => U m 0 + U m 1
  let weak := fun m : ℕ => ∃ x : ℕ, x^4 ≤ m ∧
    ∀ p ∈ (4*(m-x^4)+1).primeFactors, p%4 = 3 → Even (padicValNat p (4*(m-x^4)+1))
  0 < M m + E m ↔ weak m := by
  intro R L C M U E weak
  let T := fun m : ℕ => ∑ x ∈ range (m.sqrt.sqrt+1),
    ∑ d ∈ (4*(m-x^4)+1).divisors, ZMod.χ₄ (d : ℕ)
  have e : T m = M m + E m := divisor_identity m
  rw [← e]
  unfold T weak
  constructor
  · intro h
    by_contra none
    refine h.not_ge (sum_nonpos fun x hx => le_of_not_gt fun hpos => ?_)
    exact none ⟨x,(fourth_cut x m).mp (mem_range.mp hx),
      (signed_divisors (N := 4*(m-x^4)+1) (by omega)).mp hpos⟩
  rintro ⟨x,hx,hp⟩
  exact sum_pos' (fun i _ => nonnegative_row m i)
    ⟨x,mem_range.mpr ((fourth_cut x m).mpr hx),
      (signed_divisors (N := 4*(m-x^4)+1) (by omega)).mpr hp⟩

/-- Conditional lower bound for every adjacent pair, including
those crossing one of the listed gaps. -/
theorem quantitative (mass : H1) (loss : H2) (n : ℕ) (hn : 0 < n) :
  let R := fun m d h : ℕ =>
    (((range h).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d])).card : ℤ)
  let L := fun m t d : ℕ => Nat.sqrt (Nat.sqrt ((4*m+t-d^2)/4)) + 1
  let C := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * ((L m t d / d : ℕ) : ℤ) * R m d d
  let M := fun m => C m 0 + C m 1
  let U := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * R m d (L m t d % d)
  let E := fun m => U m 0 + U m 1
  (Nat.sqrt n.sqrt.sqrt : ℤ) < 16 * ((M (n-1) + E (n-1)) + (M n + E n)) := by
  intro R L C M U E
  have lo : (Nat.sqrt n.sqrt.sqrt : ℤ) < M (n-1) + M n := mass n hn
  have err : 0 ≤ 15 * (M (n-1) + M n) + 16 * (E (n-1) + E n) := loss n hn
  omega

theorem consecutive (mass : H1) (loss : H2) (n : ℕ) (hn : 0 < n) :
  let weak := fun m : ℕ => ∃ x : ℕ, x^4 ≤ m ∧
    ∀ p ∈ (4*(m-x^4)+1).primeFactors, p%4 = 3 → Even (padicValNat p (4*(m-x^4)+1))
  weak (n-1) ∨ weak n := by
  intro weak
  let R := fun m d h : ℕ =>
    (((range h).filter (fun x => 4*x^4 ≡ 4*m+1 [MOD d])).card : ℤ)
  let L := fun m t d : ℕ => Nat.sqrt (Nat.sqrt ((4*m+t-d^2)/4)) + 1
  let C := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * ((L m t d / d : ℕ) : ℤ) * R m d d
  let M := fun m => C m 0 + C m 1
  let U := fun m t : ℕ => ∑ d ∈ Icc 1 (Nat.sqrt (4*m+t)),
    ZMod.χ₄ d * R m d (L m t d % d)
  let E := fun m => U m 0 + U m 1
  have ht (m : ℕ) : 0 < M m + E m ↔ weak m := exact_gap_test m
  have bound : (Nat.sqrt n.sqrt.sqrt : ℤ) <
      16 * ((M (n-1) + E (n-1)) + (M n + E n)) := quantitative mass loss n hn
  rw [← ht (n-1),← ht n]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a306227_R2.H1 := by
  intro mass loss
  exact fun n hn _ => consecutive mass loss n hn
end OMA.R_oeis_a306227_R2_H1_R1
