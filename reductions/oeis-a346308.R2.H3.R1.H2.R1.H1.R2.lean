import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R2 of step oeis-a346308.R2.H3.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R2

open Real Finset OMA.R_oeis_a346308_R2_H3_R1_H2_R1
open scoped Classical

/-!
In each block (4^k,4^(k+1)] put t = (5/2) 2^k and h(q) = max(0,1-t D(q)).
Write m for the running maximum of h over positive indices, starting at 1.
Both endpoint maxima use the same t. By gain_le, each increase δ at q
is at most w(q). Also δ ≤ h(q), and the increases sum to at most one.

Let Z(q) be the absolute value of the doubled sum of the centered common
jump counts up to q, divided by q-1. On the support of h at large scales,
count_bound gives Z(q) ≤ |W(q)| + 1/10. Two polynomial expansions give
1 ≤ 2 V(q)^6 + max(0,9-Z(q))/8. For any v between zero and eight we get

  (1-v/8) δ ≤ 2 w(q) V(q)^6 + h(q) max(0,9-Z(q)-v)/8.

Thus a single v/8 per block pays for the part dropped on the left.
The remaining error sums over an ordinary interval, without selecting
records. The cost in each block is piecewise linear and convex in v.
It suffices to test the endpoints and the interior values 9-Z(q).

The first open estimate concerns only the change of m between fixed
endpoints. The second concerns a sum of positive parts at all denominators
in each block. The two estimates yield twice the desired moment bound
from 7n/48 - n/16 = n/12.

Uses weights, centered_count and frac_control from the parent reduction
by @MonMothma1ABY. The comparison with common jump counts also draws on
the first reduction of this step by @MonMothma1ABY.
-/

private lemma gain_le {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    max 0 (1-t*x) - max 0 (1-t*y) ≤ max 0 (y-x) / y := by
  rcases hy.eq_or_lt with he|hp
  · rw [← he]
    have hh : max 0 (1-t*x) ≤ (1:ℝ) :=
      max_le (by norm_num) (sub_le_self _ (mul_nonneg ht hx))
    rw [mul_zero, sub_zero, max_eq_right (show (0:ℝ) ≤ 1 by norm_num), div_zero]
    exact sub_nonpos.mpr hh
  rw [le_div_iff₀ hp]
  rcases le_total y x with h|h
  · have h' := max_le_max (le_refl (0:ℝ)) (sub_le_sub_left (mul_le_mul_of_nonneg_left h ht) 1)
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hy).trans (le_max_left _ _)
  rcases le_total 0 (1-t*x) with hx'|hx'
  · rw [max_eq_right hx']
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total 0 (1-t*y) with h'|h'
    · rw [max_eq_right h']
      nlinarith [mul_nonneg (sub_nonneg.mpr h) h']
    rw [max_eq_left h']
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx h']
  rw [max_eq_left hx']
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left _ _)) hy).trans
    (le_max_left _ _)

-- Bound each increment by the relative drop for G and by the tent height for L.
private lemma cap_block (D w G L : ℕ → ℝ) (hd : ∀ i, 0 ≤ D i) (hw : ∀ q, 0 ≤ w q)
    (hw' : ∀ q, 1 < q → ∀ x : ℝ, (∀ j, 0 < j → j < q →
      x ≤ max 0 (D j - D q) / D j) → x ≤ w q)
    (hg : ∀ q, 0 ≤ G q) (hl : ∀ q, 0 ≤ L q)
    (A B : ℕ) (ha : 0 < A) (hab : A ≤ B) (t : ℝ) (ht : 0 ≤ t) (r : ℝ) (hr : 0 ≤ r)
    (htest : ∀ q ∈ Ioc A B, 0 < 1-t*D q → r ≤ G q + L q) :
    let h := fun q => max 0 (1-t*D q)
    let m := fun i => if e : (Ioc 0 i).Nonempty then (Ioc 0 i).sup' e h else 0
    r * (m B - m A) ≤ ∑ q ∈ Ioc A B, (w q * G q + h q * L q) := by
  intro h m
  have hm (i j : ℕ) (hj : 0 < j) (hj' : j ≤ i) : h j ≤ m i := by
    have e : j ∈ Ioc 0 i := mem_Ioc.mpr ⟨hj,hj'⟩
    dsimp only [m]
    rw [dif_pos (show (Ioc 0 i).Nonempty from ⟨j,e⟩)]
    exact le_sup' h e
  induction B, hab using Nat.le_induction with
  | base => simp
  | succ B hab ih =>
    have hi := ih fun q hq => htest q (mem_Ioc.mpr ⟨(mem_Ioc.mp hq).1,
      (mem_Ioc.mp hq).2.trans (Nat.le_succ B)⟩)
    have hb := ha.trans_le hab
    have hz : 0 ≤ m B := (le_max_left _ _).trans (hm B B hb le_rfl)
    have hwq := mul_nonneg (hw (B+1)) (hg (B+1))
    have hlq := mul_nonneg (show 0 ≤ h (B+1) from le_max_left _ _) (hl (B+1))
    have hstep : r * (h (B+1) - m B) ≤ w (B+1) * G (B+1) + h (B+1) * L (B+1) := by
      rcases le_total (h (B+1)) (m B) with he|he
      · exact (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr he)).trans (add_nonneg hwq hlq)
      rcases le_or_gt (1-t*D (B+1)) 0 with ht'|ht'
      · have he' : h (B+1) = 0 := max_eq_left ht'
        rw [he'] at hlq ⊢
        exact (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hz)).trans (add_nonneg hwq hlq)
      have hgain : h (B+1) - m B ≤ w (B+1) := by
        refine hw' _ (by omega) _ fun j hj hj' => ?_
        exact (sub_le_sub_left (hm B j hj (by omega)) _).trans
          (gain_le (hd _) (hd _) ht)
      have he' := htest (B+1) (mem_Ioc.mpr ⟨by omega,le_rfl⟩) ht'
      have h1 := mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr he)
      have h2 := mul_le_mul_of_nonneg_right hgain (hg (B+1))
      nlinarith [mul_nonneg hz (hl (B+1))]
    have low : m (B+1) ≤ max (m B) (h (B+1)) := by
      dsimp only [m]
      rw [dif_pos (show (Ioc 0 (B+1)).Nonempty from ⟨B+1,mem_Ioc.mpr ⟨by omega,le_rfl⟩⟩)]
      refine sup'_le _ _ fun i hi => ?_
      obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
      rcases hi'.eq_or_lt with rfl|hlt
      · exact le_max_right _ _
      exact (hm B i hi (by omega)).trans (le_max_left _ _)
    rw [sum_Ioc_succ_top hab]
    rcases le_max_iff.mp low with h1|h1
    · linarith [mul_le_mul_of_nonneg_left h1 hr]
    · linarith [mul_le_mul_of_nonneg_left h1 hr]

private lemma adjusted_block (D w G Z : ℕ → ℝ) (hd : ∀ i, 0 ≤ D i)
    (hw : ∀ q, 0 ≤ w q)
    (hw' : ∀ q, 1 < q → ∀ x : ℝ, (∀ j, 0 < j → j < q →
      x ≤ max 0 (D j - D q) / D j) → x ≤ w q)
    (hg : ∀ q, 0 ≤ G q) (A B : ℕ) (ha : 0 < A) (hab : A ≤ B)
    (t b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) (hb' : b ≤ 8)
    (he : ∀ q ∈ Ioc A B, 0 < 1-t*D q → 1 ≤ G q + max 0 (9-Z q)/8) :
    let h := fun q => max 0 (1-t*D q)
    let m := fun i => if e : (Ioc 0 i).Nonempty then (Ioc 0 i).sup' e h else 0
    m B - m A ≤ (∑ q ∈ Ioc A B, w q * G q) +
      (b + ∑ q ∈ Ioc A B, h q * max 0 (9-Z q-b))/8 := by
  intro h m
  let L := fun q => max 0 (9-Z q-b)/8
  have hL (q) : 0 ≤ L q := div_nonneg (le_max_left _ _) (by norm_num)
  have htest (q) (hq : q ∈ Ioc A B) (hh : 0 < 1-t*D q) : 1-b/8 ≤ G q + L q := by
    dsimp only [L]
    have hm : max 0 (9-Z q) ≤ b + max 0 (9-Z q-b) := by
      apply max_le <;> linarith [le_max_left (0:ℝ) (9-Z q-b), le_max_right (0:ℝ) (9-Z q-b)]
    linarith [he q hq hh]
  have hh : (1-b/8) * (m B-m A) ≤ ∑ q ∈ Ioc A B, (w q * G q + h q * L q) :=
    cap_block D w G L hd hw hw' hg hL A B ha hab t ht _ (by linarith) htest
  have hma : 0 ≤ m A := by
    dsimp only [m]
    have hi : A ∈ Ioc 0 A := mem_Ioc.mpr ⟨ha,le_rfl⟩
    rw [dif_pos (show (Ioc 0 A).Nonempty from ⟨A,hi⟩)]
    exact (le_max_left _ _).trans (le_sup' h hi)
  have hmb : m B ≤ 1 := by
    dsimp only [m]
    rw [dif_pos (show (Ioc 0 B).Nonempty from ⟨A,mem_Ioc.mpr ⟨ha,hab⟩⟩)]
    exact sup'_le _ _ fun i _ => max_le zero_le_one (sub_le_self _ (mul_nonneg ht (hd i)))
  rw [sum_add_distrib] at hh
  dsimp only [L] at hh
  simp_rw [← mul_div_assoc, ← sum_div] at hh
  linarith [mul_le_mul_of_nonneg_left (show m B - m A ≤ 1 by linarith) hb]

private lemma blocks {A B : ℕ} (hab : A ≤ B) (f : ℕ → ℝ) :
    ∑ k ∈ Ico A B, (∑ q ∈ Ioc (4^k) (4^(k+1)), f q) =
      ∑ q ∈ Ioc (4^A) (4^B), f q := by
  induction B, hab using Nat.le_induction with
  | base => simp
  | succ B h ih =>
    have h1 : (4:ℕ)^A ≤ 4^B := by gcongr; omega
    have h2 : (4:ℕ)^B ≤ 4^(B+1) := by gcongr <;> omega
    rw [sum_Ico_succ_top h, ih, ← Ioc_union_Ioc_eq_Ioc h1 h2, sum_union]
    exact disjoint_left.mpr fun i hi hj => (mem_Ioc.mp hj).1.not_ge (mem_Ioc.mp hi).2

-- Expand in nonnegative factors on [0,1] and [1,9].
private lemma sixth_poly {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 9) :
    10*x ≤ 9 + 160 * (x/(1+x))^6 := by
  rw [div_pow, ← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  have hb : 0 ≤ (9-10*x)*(1+x)^6 + 160*x^6 := by
    rcases le_total x 1 with he|he
    · have he' := sub_nonneg.mpr he
      rw [show (9-10*x)*(1+x)^6 + 160*x^6 =
        9*(1-x)^7 + 107*x*(1-x)^6 + 528*x^2*(1-x)^5 + 1380*x^3*(1-x)^4 +
        2000*x^4*(1-x)^3 + 1488*x^5*(1-x)^2 + 544*x^6*(1-x) + 96*x^7 by ring]
      positivity
    have he' := sub_nonneg.mpr he
    have hu := sub_nonneg.mpr h'
    rw [show (9-10*x)*(1+x)^6 + 160*x^6 =
      (96*(9-x)^7 + 1696*(x-1)*(9-x)^6 + 23520*(x-1)^2*(9-x)^5 + 423200*(x-1)^3*(9-x)^4 +
       4519200*(x-1)^4*(9-x)^3 + 22633440*(x-1)^5*(9-x)^2 + 43517600*(x-1)^6*(9-x) +
       4030560*(x-1)^7) / 8^7 by ring]
    positivity
  linarith

private lemma scalar_test {x z : ℝ} (hz : z ≤ |x| + 1/10) :
    1 ≤ 2 * (x/(1+|x|))^6 + max 0 (9-z)/8 := by
  rw [← Even.pow_abs (show Even 6 by decide),abs_div,
    abs_of_pos (show 0 < 1 + |x| by positivity)]
  rcases le_total |x| 9 with he|he
  · linarith [sixth_poly (abs_nonneg x) he,le_max_right (0:ℝ) (9-z)]
  have ht : (9:ℝ)/10 ≤ |x|/(1+|x|) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [pow_le_pow_left₀ (by norm_num) ht 6,le_max_left (0:ℝ) (9-z)]

private lemma near_fractions {d q : ℕ} (hir : Irrational (√(d:ℝ)))
    (hd : 0 < √(d:ℝ)) (hd' : √(d:ℝ) ≤ 2) (hq : 1024 < q)
    {z : ℤ} (h : |q*(1/√(d:ℝ)) - z| < 1/16384) :
    |2 * (∑ i ∈ range q, Int.fract (i*(1/√(d:ℝ)))) - ((q:ℝ)-1)| ≤
      9*(((q:ℝ)-1)/32^2) := by
  have hf := frac_control (q:=q) (r:=32) hir hd hd' (by decide)
    (by norm_num; exact hq) ⟨z,by simpa only [Nat.cast_ofNat, show 16*(32:ℝ)^2 = 16384 by norm_num] using h⟩
  push_cast at hf
  exact hf

private lemma count_bound {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
    let hit := fun i : ℕ =>
      ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
    let Z := fun q : ℕ =>
      |2 * (∑ i ∈ range q, ((Nat.count hit i:ℝ) - i*a*b)) / ((q:ℝ)-1)|
    let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
    let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
    let T := fun n => ∑ i ∈ range n, d a i * d b i
    let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
    ∀ q : ℕ, 1024 < q →
      |2 * (∑ i ∈ range q, X a i) - ((q:ℝ)-1)| ≤ 9*(((q:ℝ)-1)/32^2) →
      |2 * (∑ i ∈ range q, X b i) - ((q:ℝ)-1)| ≤ 9*(((q:ℝ)-1)/32^2) →
      Z q ≤ |W q| + 1/10 := by
  intro hit Z X d T W q hq hsa hsb
  have hc (i : ℕ) : (Nat.count hit i:ℝ) - i*a*b =
      T i - a * X b i - b * X a i := by
    have he : (Nat.count hit i:ℝ) = T i + i*a*b - a * X b i - b * X a i :=
      centered_count ha ha' hb hb' i
    linarith
  let A := ∑ i ∈ range q, X a i
  let B := ∑ i ∈ range q, X b i
  have hsa' : |b * (2*A - (q-1))| ≤ 9*(((q:ℝ)-1)/32^2) := by
    rw [abs_mul, abs_of_pos hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb'.le).trans hsa
  have hsb' : |a * (2*B - (q-1))| ≤ 9*(((q:ℝ)-1)/32^2) := by
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha'.le).trans hsb
  have hq' : 1024 < (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < (q:ℝ)-1 := by linarith
  have he : W q * (q-1) = 2 * (∑ i ∈ range q, T i) - (a+b) * (q-1) := by
    dsimp only [W]
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
  have hw := mul_le_mul_of_nonneg_right (le_abs_self (W q)) hp.le
  have hw' := mul_le_mul_of_nonneg_right (neg_le_abs (W q)) hp.le
  dsimp only [Z]
  simp_rw [hc,sum_sub_distrib,← Finset.mul_sum]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  rw [abs_le] at hsa' hsb'
  dsimp only [A,B] at hsa' hsb'
  constructor <;> linarith

private lemma return_test :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let Z := fun q : ℕ =>
    |2 * (∑ i ∈ range q, ((Nat.count hit i:ℝ) - i*a*b)) / ((q:ℝ)-1)|
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  ∀ k : ℕ, 14 ≤ k → ∀ q ∈ Ioc (4^k) (4^(k+1)), 0 < 1-(5/2)*2^k*D q →
    1 ≤ 2 * (W q/(1+|W q|))^6 + max 0 (9-Z q)/8 := by
  intro a b u D hit Z X d T W k hk q hq hpos
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have ha' : a < 1 := (div_lt_one (by positivity : 0 < √2)).mpr
    (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)])
  have hb' : b < 1 := (div_lt_one (by positivity : 0 < √3)).mpr
    (by nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)])
  have hqn : 1024 < q := by
    refine lt_of_le_of_lt ?_ (mem_Ioc.mp hq).1
    calc
      1024 = (4:ℕ)^5 := by norm_num
      _ ≤ 4^k := by gcongr <;> omega
  have ht : (16384:ℝ) ≤ (5/2)*2^k := by
    calc
      (16384:ℝ) ≤ 5/2*2^14 := by norm_num
      _ ≤ (5/2)*2^k := by gcongr; norm_num
  have hd : 0 ≤ D q := (abs_nonneg _).trans (le_max_left _ _)
  have small : D q < 1/16384 := by linarith [mul_le_mul_of_nonneg_right ht hd]
  have hira := irrational_sqrt_natCast_iff.mpr (show ¬ IsSquare (2:ℕ) by decide +kernel)
  have hirb := irrational_sqrt_natCast_iff.mpr (show ¬ IsSquare (3:ℕ) by decide +kernel)
  have sa := near_fractions hira (by positivity) (by norm_num) hqn
    (z:=⌊(q:ℝ)*a + 1/2⌋) (by push_cast; exact (le_max_left _ _).trans_lt small)
  have sb := near_fractions hirb (by positivity)
    (by push_cast; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]) hqn
    (z:=⌊(q:ℝ)*b + 1/2⌋) (by push_cast; exact (le_max_right _ _).trans_lt small)
  push_cast at sa sb
  have bound : Z q ≤ |W q| + 1/10 := count_bound ha ha' hb hb' q hqn sa sb
  exact scalar_test bound

/-- Mean growth of the maximum of a tent function on the simultaneous orbit. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let h := fun (k q : ℕ) => max 0 (1-(5/2)*2^k*D q)
  let m := fun (k i : ℕ) => if e : (Ioc 0 i).Nonempty then
    (Ioc 0 i).sup' e (h k) else 0
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    7*(n:ℝ)/48 ≤ ∑ k ∈ Ico ((n+1)/2) n, (m k (4^(k+1)) - m k (4^k))

/-- An upper estimate for a sum of positive parts on fixed denominator blocks. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let h := fun (k q : ℕ) => max 0 (1-(5/2)*2^k*D q)
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let Z := fun q : ℕ =>
    |2 * (∑ i ∈ range q, ((Nat.count hit i:ℝ) - i*a*b)) / ((q:ℝ)-1)|
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∃ v : ℕ → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 8) ∧
    (∑ k ∈ Ico ((n+1)/2) n, (v k +
      ∑ q ∈ Ioc (4^k) (4^(k+1)), h k q * max 0 (9-Z q-v k))) ≤ (n:ℝ)/2

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1.H1 := by
  intro geo cnt
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let h := fun (k q : ℕ) => max 0 (1-(5/2)*2^k*D q)
  let m := fun (k i : ℕ) => if e : (Ioc 0 i).Nonempty then
    (Ioc 0 i).sup' e (h k) else 0
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let Z := fun q : ℕ =>
    |2 * (∑ i ∈ range q, ((Nat.count hit i:ℝ) - i*a*b)) / ((q:ℝ)-1)|
  let X := fun (t : ℝ) (i : ℕ) => Int.fract (i*t)
  let d := fun (t : ℝ) (i : ℕ) => X t (i+1) - X t i
  let T := fun n => ∑ i ∈ range n, d a i * d b i
  let W := fun q : ℕ => 2*(∑ i ∈ range q, T i) / ((q:ℝ)-1) - (a+b)
  let V := fun q => W q / (1+|W q|)
  let w := fun q : ℕ => if e : (Ico 1 q).Nonempty then
    (Ico 1 q).inf' e (fun j => max 0 (D j - D q) / D j) else (0:ℝ)
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    7*(n:ℝ)/48 ≤ ∑ k ∈ Ico ((n+1)/2) n, (m k (4^(k+1)) - m k (4^k)) at geo
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∃ v : ℕ → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 8) ∧
    (∑ k ∈ Ico ((n+1)/2) n, (v k +
      ∑ q ∈ Ioc (4^k) (4^(k+1)), h k q * max 0 (9-Z q-v k))) ≤ (n:ℝ)/2 at cnt
  change ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    (n:ℝ)/24 ≤ ∑ q ∈ Ioc (2^n) (2^(n+n)), w q * V q ^ 6
  obtain ⟨R,hR⟩ := geo
  obtain ⟨S,hS⟩ := cnt
  refine ⟨R+S+28,fun n hn => ?_⟩
  have hv := hR n (by omega)
  obtain ⟨v,hr,hv'⟩ := hS n (by omega)
  have hd (i : ℕ) : 0 ≤ D i := (abs_nonneg _).trans (le_max_left _ _)
  have hw (q : ℕ) : 0 ≤ w q := (weights D hd q).1
  have hw' (q : ℕ) (hq : 1 < q) (x : ℝ) (hx : ∀ j, 0 < j → j < q →
      x ≤ max 0 (D j - D q) / D j) : x ≤ w q := by
    dsimp only [w]
    rw [dif_pos (show (Ico 1 q).Nonempty from ⟨1,mem_Ico.mpr ⟨le_rfl,hq⟩⟩)]
    exact le_inf' _ _ fun j hj => hx j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  let G := fun q => 2 * V q ^ 6
  have hg (q) : 0 ≤ G q := by dsimp only [G]; positivity
  have step (k : ℕ) (hk : k ∈ Ico ((n+1)/2) n) :
      m k (4^(k+1)) - m k (4^k) ≤ (∑ q ∈ Ioc (4^k) (4^(k+1)), w q * G q) +
        (v k + ∑ q ∈ Ioc (4^k) (4^(k+1)), h k q * max 0 (9-Z q-v k))/8 := by
    have hk' : 14 ≤ k := by have := (mem_Ico.mp hk).1; omega
    exact adjusted_block D w G Z hd hw hw' hg _ _ (by positivity) (by gcongr <;> omega)
      ((5/2)*2^k) (v k) (by positivity) (hr k).1 (hr k).2 (return_test k hk')
  have hs := sum_le_sum step
  have hab : (n+1)/2 ≤ n := by omega
  rw [sum_add_distrib, blocks hab, ← sum_div] at hs
  have hend : (4:ℕ)^n = 2^(n+n) := by rw [pow_add, ← mul_pow]; norm_num
  have hstart : (2:ℕ)^n ≤ 4^((n+1)/2) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
    gcongr <;> omega
  have final : (∑ q ∈ Ioc (4^((n+1)/2)) (4^n), w q * G q) ≤
      2 * (∑ q ∈ Ioc (2^n) (2^(n+n)), w q * V q ^ 6) := by
    rw [hend, mul_sum]
    simp_rw [show ∀ q, w q * G q = 2 * (w q * V q ^ 6) by intro q; dsimp [G]; ring]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ =>
      mul_nonneg (by norm_num) (mul_nonneg (hw q) (by positivity)))
    exact fun q hq => mem_Ioc.mpr ⟨hstart.trans_lt (mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2⟩
  linarith

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R2
