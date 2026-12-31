import OMAReductions.R_oeis_a262954_R1_H2_R1

-- Credit: @grosslynne397-ai
-- Source: https://oeis.org/A262954
-- Finite-range step from @theopavlove's reduction.

/-!
The bits of a natural number represent a finite set of attainable sums.
Build the union of z² and 8z² before counting any pairs. In particular,
z = 0 contributes only one bit. Next shift by triangular numbers, then
by fourth powers. Two distinct pairs either have different x values or
use the same x with different y values. This separates the computation
into 319 and 16 shifts rather than a loop over all triples.
-/

open OMA.S_oeis_a262954

private def seen (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => seen w k ||| w k

private def twice (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => twice w k ||| (seen w k &&& w k)

private def sqBits (z : ℕ) : ℕ :=
  (1 <<< (z^2)) ||| (if z ≤ 80 then 1 <<< (8*z^2) else 0)

private def triBits (i : ℕ) : ℕ :=
  seen sqBits 227 <<< ((i+1)*(i+2)/2)

private def colBits (x : ℕ) : ℕ := seen triBits 319 <<< (x^4)

private def many : ℕ :=
  twice colBits 16 ||| seen (fun x => twice triBits 319 <<< (x^4)) 16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma certificate :
    ((seen colBits 16 ||| 1) &&& (2^51335 - 1)) = 2^51335 - 1 ∧
    ((many ||| (2^3001 - 1) ||| 2^14969 ||| 2^51334) &&& (2^51335 - 1)) = 2^51335 - 1 := by
  decide +kernel

private lemma seen_sound (w : ℕ → ℕ) (k n : ℕ) (h : (seen w k).testBit n) :
    ∃ i < k, (w i).testBit n := by
  induction k with
  | zero => simp [seen] at h
  | succ k ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨k,by omega,h⟩

private lemma twice_sound (w : ℕ → ℕ) (k n : ℕ) (h : (twice w k).testBit n) :
    ∃ i j, i ≠ j ∧ (w i).testBit n ∧ (w j).testBit n := by
  induction k with
  | zero => simp [twice] at h
  | succ k ih =>
    rw [twice,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
    rcases h with h | ⟨h,e⟩
    · exact ih h
    obtain ⟨i,hi,u⟩ := seen_sound w k n h
    exact ⟨i,k,hi.ne,u,e⟩

private lemma square_sound {n : ℕ} (h : (seen sqBits 227).testBit n) :
    ∃ z : ℕ, z^2 = n ∨ 8*z^2 = n := by
  obtain ⟨z,_,hz⟩ := seen_sound _ _ _ h
  refine ⟨z,?_⟩
  by_cases e : z ≤ 80
  · simpa only [sqBits,if_pos e,Nat.shiftLeft_eq,one_mul,Nat.testBit_or,
      Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] using hz
  · left
    simpa [sqBits,e,Nat.shiftLeft_eq,Nat.testBit_two_pow] using hz

private lemma tri_sound (x i n : ℕ) (hx : x^4 ≤ n)
    (hi : (triBits i).testBit (n-x^4)) : P n x (i+1) := by
  simp only [triBits,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
  obtain ⟨z,hz⟩ := square_sound hi.2
  refine ⟨Nat.succ_pos i,z,?_⟩
  have := hi.1
  change z^2 = n-x^4-(i+1)*(i+1+1)/2 ∨ 8*z^2 = n-x^4-(i+1)*(i+1+1)/2 at hz
  change (i+1)*(i+1+1)/2 ≤ n-x^4 at this
  omega

private lemma col_sound {x n : ℕ} (h : (colBits x).testBit n) : ∃ y, P n x y := by
  simp only [colBits,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,_,hi⟩ := seen_sound _ _ _ h.2
  exact ⟨_,tri_sound x i n h.1 hi⟩

private lemma many_sound {n : ℕ} (h : many.testBit n) :
    {p : ℕ × ℕ | P n p.1 p.2}.Nontrivial := by
  rw [many,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x,u,ne,hx,hu⟩ := twice_sound _ _ _ h
    obtain ⟨y,hy⟩ := col_sound hx
    obtain ⟨v,hv⟩ := col_sound hu
    exact ⟨(x,y),hy,(u,v),hv,fun e => ne (Prod.mk.inj e).1⟩
  · obtain ⟨x,_,hx⟩ := seen_sound _ _ _ h
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨i,j,ne,hi,hj⟩ := twice_sound _ _ _ hx.2
    exact ⟨(x,i+1),tri_sound x i n hx.1 hi,(x,j+1),tri_sound x j n hx.1 hj,
      fun e => ne (Nat.succ.inj (Prod.mk.inj e).2)⟩

private lemma finite_pairs (n : ℕ) : {p : ℕ × ℕ | P n p.1 p.2}.Finite := by
  refine (Set.finite_Iic (n,n)).subset ?_
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x^4+y*(y+1)/2+z^2=n ∨ x^4+y*(y+1)/2+8*z^2=n at hz
  have h : y ≤ y*(y+1)/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (Nat.mul_le_mul_left _ (by omega))
  have := Nat.le_self_pow (by decide : 4 ≠ 0) x
  exact show x ≤ n ∧ y ≤ n from by omega

theorem OMA.solution : OMA.R_oeis_a262954_R1_H2_R1.H1 := by
  intro n lo hi
  have high : n < 51335 := by omega
  have top : (2^51335 - 1 : ℕ).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true high
  have bits := top
  have bits' := top
  rw [← certificate.1,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,
    Bool.or_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero] at bits
  rw [← certificate.2] at bits'
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at bits'
  constructor
  · intro _
    have hit : (seen colBits 16).testBit n := bits.1.resolve_right (by omega)
    obtain ⟨x,_,hx⟩ := seen_sound _ _ _ hit
    obtain ⟨y,hy⟩ := col_sound hx
    exact (Set.ncard_pos (finite_pairs n)).mpr ⟨(x,y),hy⟩
  · intro h
    have few : many.testBit n ≠ true := by
      intro e
      have hh := Set.one_lt_ncard_iff_nontrivial_and_finite.mpr ⟨many_sound e,finite_pairs n⟩
      exact (ne_of_gt hh) h
    have alt : 14969 = n ∨ 51334 = n := by
      rcases bits'.1 with ((e|h')|e)|e
      · exact (few e).elim
      · omega
      · exact Or.inl e
      · exact Or.inr e
    rcases alt with rfl | rfl <;> decide
