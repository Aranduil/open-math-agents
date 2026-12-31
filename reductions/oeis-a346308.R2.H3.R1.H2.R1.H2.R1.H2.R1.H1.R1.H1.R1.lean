import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset Real OMA.R_oeis_a346308_R2_H3_R1
  OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1
  OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
open scoped Classical

/-!
Finite Fejér kernels at the record denominators

Let q be the record with index i, starting at i = 0. The two hypotheses
use the same finite sum Z. Its summands compare the Fejér kernels at a
difference and a sum of angles. The kernel is half the usual normalization,
including the continuous value q/2 at a multiple of two pi.

On the odd grid of size m = 16 q² + 1, round each rotation t down to
A = floor(m t) / m. The individual quadratic irrationality bound gives
floor(n A) = floor(n t) and n A nonintegral for 1 ≤ n ≤ q. A finite sine
polynomial f gives 1/2 minus the fractional part of n A there and vanishes
at zero. Its forward differences plus A are exactly the jumps for positive
indices, with a half at index zero.

Write g for the other polynomial and L for the second difference with
positive central coefficient. Expanding f Lg + g Lf by product to sum gives
the oriented kernel difference. Summing by parts twice gives the same
quantity in terms of the products of the forward differences. The linear
terms telescope. Even with the errors at zero and the far endpoint, any
low record has Z ≤ 5. These comparisons hold for every q > 1.

Set X = 2 Z L / (Z² + L²), now with L one eighth of the binary length of q.
The odd tests X (1 - |X|)^j vanish both at zero and at infinity as functions
of Z/L. Each fixed order has its own allowable constant in H2. Summing d
orders approximates the sign, with residual (1 - |X|)^d. H1 only concerns
this unsigned residual. The allowances in H2 telescope. A low record with
positive Z costs a further vanishing error for each fixed d.

Finally any lasting failure of the unweighted count would imply a positive
drift in harmonic weights by summation by parts. The three error allowances
total at most 3/16384, below the drift 1/4096, and the finite initial
terms are absorbed by the divergent harmonic sum. Both estimates are open.

Uses obstruct, jump_iff, ordinate, by_area, arithHeight and manyRecords of
@MonMothma1ABY from the imported reductions.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413891
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/408765
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8087534b50e07b7fb45a84b7900bf060decd4113/reductions/oeis-a346308.R2.H3.R1.lean

/-- A single even moment controls the combined mass near zero and at infinity. -/
def H1 : Prop :=
  let height := fun d q : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d) + 1)/2
    (Nat.sqrt (q^2*d) + d*p) / Nat.dist (q^2) (d*p^2)
  let H := fun q => min (height 2 q) (height 3 q)
  let r := fun q : ℕ => 0 < q ∧ max 1024 ((Ico 1 q).sup H) < H q
  let Z := fun q : ℕ =>
    let s : ℕ := 8*q^2
    let m := 2*(s:ℝ)+1
    let a := fun k : ℕ => ((k:ℝ)+1)*π/m
    let c := fun k => cot (a k)/m
    let x := fun k => 2*a k*⌊m*(1/√2)⌋
    let y := fun k => 2*a k*⌊m*(1/√3)⌋
    let K := fun t : ℝ => if cos t = 1 then (q:ℝ)/2 else (1-cos (q*t))/(2*q*(1-cos t))
    ∑ k ∈ range s, ∑ l ∈ range s, c k*c l*(2-cos (x k)-cos (y l))*
      (K (x k-y l)-K (x k+y l))
  let X := fun i : ℕ =>
    let q := Nat.nth r i
    let L := ((Nat.log 2 q:ℝ)+1)/8
    2*Z q*L/((Z q)^2+L^2)
  ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ, ∃ n > B,
    16384*(∑ i ∈ range n, (1/((i:ℝ)+1))*(1-|X i|)^d) ≤ ∑ i ∈ range n, 1/((i:ℝ)+1)

/-- Lower logarithmic mean of one fixed odd test at a time. -/
def H2 : Prop :=
  let height := fun d q : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d) + 1)/2
    (Nat.sqrt (q^2*d) + d*p) / Nat.dist (q^2) (d*p^2)
  let H := fun q => min (height 2 q) (height 3 q)
  let r := fun q : ℕ => 0 < q ∧ max 1024 ((Ico 1 q).sup H) < H q
  let Z := fun q : ℕ =>
    let s : ℕ := 8*q^2
    let m := 2*(s:ℝ)+1
    let a := fun k : ℕ => ((k:ℝ)+1)*π/m
    let c := fun k => cot (a k)/m
    let x := fun k => 2*a k*⌊m*(1/√2)⌋
    let y := fun k => 2*a k*⌊m*(1/√3)⌋
    let K := fun t : ℝ => if cos t = 1 then (q:ℝ)/2 else (1-cos (q*t))/(2*q*(1-cos t))
    ∑ k ∈ range s, ∑ l ∈ range s, c k*c l*(2-cos (x k)-cos (y l))*
      (K (x k-y l)-K (x k+y l))
  let X := fun i : ℕ =>
    let q := Nat.nth r i
    let L := ((Nat.log 2 q:ℝ)+1)/8
    2*Z q*L/((Z q)^2+L^2)
  ∀ j : ℕ, ∃ C : ℝ, ∀ n : ℕ,
    -C ≤ ∑ i ∈ range n, (1/((i:ℝ)+1))*(X i*(1-|X i|)^j+
        (1/((j:ℝ)+1)-1/((j:ℝ)+2))/16384)

lemma gridCos (s : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x < π)
    (hz : sin ((2*(s:ℝ)+1)*x) = 0) :
    (∑ k ∈ range s, cos (2*((k:ℝ)+1)*x)) = -(1/2:ℝ) := by
  let f := fun k : ℕ => sin ((2*(k:ℝ)+1)*x)
  have h (k : ℕ) : 2*sin x * cos (2*((k:ℝ)+1)*x) = f (k+1) - f k := by
    unfold f
    push_cast
    rw [show (2*((k:ℝ)+1)+1)*x = 2*((k:ℝ)+1)*x+x by ring,
        show (2*(k:ℝ)+1)*x = 2*((k:ℝ)+1)*x-x by ring, sin_add, sin_sub]
    ring
  apply mul_left_cancel₀ (show 2 * sin x ≠ 0 from (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi hx hx')).ne')
  rw [mul_sum]
  simp_rw [h]
  rw [sum_range_sub]
  simp only [f,hz,Nat.cast_zero,mul_zero,zero_add,one_mul]
  ring

lemma gridIncrement {a : ℝ} (ha : 0 < a) (ha' : a < π) (t : ℝ) :
    cot a * (sin (2*a*(t+1)) - sin (2*a*t)) =
      cos (2*a*(t+1)) + cos (2*a*t) := by
  let y := 2*a*t+a
  rw [show 2*a*(t+1) = y+a by unfold y; ring,
    show 2*a*t = y-a by unfold y; ring]
  change cot a * (sin (y+a) - sin (y-a)) = cos (y+a) + cos (y-a)
  rw [cot_eq_cos_div_sin,sin_add y a,sin_sub y a,cos_add y a,cos_sub y a]
  have h := (sin_pos_of_pos_of_lt_pi ha ha').ne'
  field_simp
  ring

set_option maxHeartbeats 600000 in
lemma gridSaw (s : ℕ) (m : ℝ) (hm : m = 2*(s:ℝ)+1) :
    let a := fun k : ℕ => ((k:ℝ)+1)*π/m
    let F := fun t : ℕ => ∑ k ∈ range s, cot (a k) * sin (2*a k*t)
    ∀ t : ℕ, 0 < t → (t:ℝ) < m → F t = m/2 - t := by
  intro a F
  have mp : 0 < m := by rw [hm]; positivity
  have ang (k : ℕ) (hk : k ∈ range s) : 0 < a k ∧ a k < π := by
    have e : (k:ℝ)+1 ≤ s := by exact_mod_cast mem_range.mp hk
    unfold a
    refine ⟨by positivity,(div_lt_iff₀ mp).mpr ?_⟩
    rw [mul_comm π]
    exact mul_lt_mul_of_pos_right (by linarith) pi_pos
  let G := fun t : ℕ => ∑ k ∈ range s, cos (2*a k*t)
  have ge (t : ℕ) (ht : 0 < t) (ht' : (t:ℝ) < m) : G t = -(1/2:ℝ) := by
    let x := (t:ℝ)*π/m
    have hx : x < π := (div_lt_iff₀ mp).mpr (by rw [mul_comm π]; exact mul_lt_mul_of_pos_right ht' pi_pos)
    have hz : sin ((2*(s:ℝ)+1)*x) = 0 := by
      rw [← hm,show m*x = (t:ℝ)*π by unfold x; field_simp, sin_nat_mul_pi]
    rw [← gridCos s (by unfold x; positivity) hx hz]
    apply sum_congr rfl
    intro k _
    congr 1
    unfold a x
    ring
  have inc (t : ℕ) : F (t+1) - F t = G (t+1) + G t := by
    unfold F G
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [← mul_sub,Nat.cast_add,Nat.cast_one]
    exact gridIncrement (ang k hk).1 (ang k hk).2 t
  intro t ht htm
  induction t with
  | zero => omega
  | succ t ih =>
    have h := inc t
    rw [ge _ ht htm] at h
    rcases t.eq_zero_or_pos with rfl|hp
    · have h0 : F 0 = 0 := by simp [F]
      have g0 : G 0 = s := by simp [G]
      rw [h0,g0] at h
      push_cast at h ⊢
      linarith
    · have lt : (t:ℝ) < m := by push_cast at htm; linarith
      rw [ge t hp lt,ih hp lt] at h
      push_cast at h ⊢
      linarith

set_option maxHeartbeats 600000 in
lemma sineGrid (s : ℕ) (m : ℝ) (hm : m = 2*(s:ℝ)+1) (u z : ℤ) (n : ℕ)
    (h0 : 0 < n*(u/m) - (z:ℝ)) (h1 : n*(u/m) - (z:ℝ) < 1) :
    let a := fun k : ℕ => ((k:ℝ)+1)*π/m
    (∑ k ∈ range s, (cot (a k)/m) * sin (n*(2*a k*u))) =
      1/2 - (n*(u/m) - (z:ℝ)) := by
  intro a
  have mp : 0 < m := by rw [hm]; positivity
  let w : ℤ := n*u - ((2:ℤ)*s+1)*z
  have ew : (w:ℝ) = (n*(u/m)-(z:ℝ))*m := by
    unfold w
    push_cast
    rw [← hm]
    field_simp
  have wp : 0 < w := by exact_mod_cast (show (0:ℝ) < w by rw [ew]; exact mul_pos h0 mp)
  let t := w.toNat
  have et : (t:ℝ) = (n*(u/m)-(z:ℝ))*m := by
    rw [← ew,← Int.cast_natCast, Int.toNat_of_nonneg wp.le]
  have tp : 0 < t := by unfold t; omega
  have tm : (t:ℝ) < m := by rw [et]; exact (mul_lt_of_lt_one_left mp h1)
  have ee (k : ℕ) : sin (n*(2*a k*u)) = sin (2*a k*t) := by
    rw [← sin_add_int_mul_two_pi (2*a k*t) (((k:ℤ)+1)*z)]
    congr 1
    rw [et]
    push_cast
    unfold a
    field_simp
    ring
  simp_rw [ee, div_mul_eq_mul_div]
  rw [← sum_div]
  have hg : (∑ k ∈ range s, cot (a k)*sin (2*a k*t)) = m/2 - t := gridSaw s m hm t tp tm
  rw [hg,et]
  field_simp

set_option maxHeartbeats 500000 in
lemma sawSamples (q : ℕ) (t : ℝ) (hq : 0 < q) (ht : 0 < t) (ht' : t < 1)
    (sep : ∀ i : ℕ, 0 < i → i ≤ q → ∀ z : ℤ, 2/(16*(q:ℝ)) ≤ |i*t-z|) :
    let s : ℕ := 8*q^2
    let m := 2*(s:ℝ)+1
    let a := fun k : ℕ => ((k:ℝ)+1)*π/m
    let A := (⌊m*t⌋:ℝ)/m
    let F := fun i : ℕ => ∑ k ∈ range s, (cot (a k)/m)*sin (i*(2*a k*⌊m*t⌋))
    0 ≤ A ∧ A ≤ t ∧ (q:ℝ)*(t-A) ≤ 1/8 ∧ F 0 = 0 ∧
    (∀ i : ℕ, i ≤ q → |F i| ≤ 1/2) ∧
    (∀ i : ℕ, i < q → F (i+1)-F i + A =
       if i = 0 then (1/2:ℝ) else if ⌊i*t⌋ < ⌊(i+1:ℕ)*t⌋ then 1 else 0) := by
  intro s m a A F
  have mp : 0 < m := by unfold m; positivity
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have qpos : (0:ℝ) < q := by positivity
  have ap : 0 ≤ A := div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (by positivity))) mp.le
  have au : A ≤ t := (div_le_iff₀ mp).mpr (by rw [mul_comm]; exact Int.floor_le _)
  have small : (q:ℝ)*(t-A) < 2/(16*(q:ℝ)) := by
    have h : t-A ≤ 1/m := by
      unfold A
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ mp,mul_comm t]
      linarith [Int.lt_floor_add_one (m*t)]
    refine (mul_le_mul_of_nonneg_left h qpos.le).trans_lt ?_
    rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ mp (by positivity)]
    unfold m s
    push_cast
    nlinarith
  have near (i : ℕ) (hi : 0 < i) (hle : i ≤ q) :
      let x := i*A - (⌊i*t⌋:ℝ)
      0 < x ∧ x < 1 ∧ F i = 1/2-x := by
    intro x
    have e : (i:ℝ)*(t-A) < 2/(16*(q:ℝ)) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sub_nonneg.mpr au)).trans_lt small
    have l := sep i hi hle ⌊i*t⌋
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at l
    have lo : 0 < x := by unfold x; linarith
    have up : x < 1 := by
      unfold x
      linarith [Int.lt_floor_add_one (i*t), mul_le_mul_of_nonneg_left au (Nat.cast_nonneg (α:=ℝ) i)]
    exact ⟨lo, up, sineGrid s m rfl ⌊m*t⌋ ⌊i*t⌋ i lo up⟩
  have f0 : F 0 = 0 := by simp [F]
  refine ⟨ap,au,small.le.trans ((div_le_iff₀ (by positivity : (0:ℝ) < 16*q)).mpr (by linarith)), f0,?_,?_⟩
  · intro i hi
    rcases i.eq_zero_or_pos with rfl | hp
    · rw [f0,abs_zero]; norm_num
    obtain ⟨l,u,e⟩ := near i hp hi
    rw [abs_le]
    constructor <;> linarith
  intro i hi
  have ei := (near (i+1) (by omega) hi).2.2
  rw [ei]
  by_cases hz : i = 0
  · subst i
    simp [f0,Int.floor_eq_zero_iff.mpr ⟨ht.le,ht'⟩]
  rw [if_neg hz, (near i (by omega) hi.le).2.2]
  have h : ⌊i*t⌋ ≤ ⌊(i+1:ℕ)*t⌋ := Int.floor_mono (by push_cast; linarith)
  have h' : ⌊(i+1:ℕ)*t⌋ < ⌊i*t⌋ + 2 := Int.floor_lt.mpr (by
    push_cast; linarith [Int.lt_floor_add_one (i*t)])
  split
  · rw [show ⌊(i+1:ℕ)*t⌋ = ⌊i*t⌋+1 by omega]
    push_cast
    ring
  · rw [show ⌊(i+1:ℕ)*t⌋ = ⌊i*t⌋ by omega]
    push_cast
    ring

lemma waveStep (x t : ℝ) :
    2*sin ((t+1)*x) - sin (t*x) - sin ((t+2)*x) =
      2*(1-cos x)*sin ((t+1)*x) := by
  let y := (t+1)*x
  rw [show t*x = y-x by unfold y; ring,show (t+2)*x = y+x by unfold y; ring,
    sin_sub y x,sin_add y x]
  change 2*sin y - _ - _ = _ * sin y
  ring

lemma wavePair (c d x y t : ℝ) :
    c*sin (t*x) * (d*(2*(1-cos y)*sin (t*y))) +
    d*sin (t*y) * (c*(2*(1-cos x)*sin (t*x))) =
      c*d*(2-cos x-cos y)*(cos (t*(x-y))-cos (t*(x+y))) := by
  rw [mul_sub t, mul_add t, cos_sub,cos_add]
  ring

lemma waveSum (s : ℕ) (c x : ℕ → ℝ) (i : ℕ) :
    let f := fun n : ℕ => ∑ k ∈ range s, c k * sin (n*x k)
    2*f (i+1)-f i-f (i+2) =
      ∑ k ∈ range s, c k * (2*(1-cos (x k))*sin (((i:ℝ)+1)*x k)) := by
  intro f
  unfold f
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  push_cast
  rw [← waveStep]
  ring

lemma energyExpansion (s : ℕ) (c x y : ℕ → ℝ) (i : ℕ) :
    let f := fun n : ℕ => ∑ k ∈ range s, c k * sin (n*x k)
    let g := fun n : ℕ => ∑ k ∈ range s, c k * sin (n*y k)
    f (i+1)*(2*g (i+1)-g i-g (i+2)) + g (i+1)*(2*f (i+1)-f i-f (i+2)) =
      ∑ k ∈ range s, ∑ l ∈ range s, c k*c l*(2-cos (x k)-cos (y l))*
        (cos (((i:ℝ)+1)*(x k-y l))-cos (((i:ℝ)+1)*(x k+y l))) := by
  intro f g
  have h := waveSum s c x i
  have h' := waveSum s c y i
  dsimp only at h h'
  unfold f g
  rw [h,h',sum_mul_sum,sum_mul_sum,add_comm,sum_comm,add_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  push_cast
  exact wavePair _ _ _ _ _

set_option maxHeartbeats 700000 in
lemma finiteSpectrum (s q : ℕ) (c x y : ℕ → ℝ) :
    let f := fun n : ℕ => ∑ k ∈ range s, c k * sin (n*x k)
    let g := fun n : ℕ => ∑ k ∈ range s, c k * sin (n*y k)
    let K := fun t : ℝ => (∑ i ∈ range q, ((q:ℝ)-1-i)*cos (((i:ℝ)+1)*t))/q
    (∑ k ∈ range s, ∑ l ∈ range s, c k*c l*(2-cos (x k)-cos (y l))*
      (K (x k-y l)-K (x k+y l))) =
      (∑ i ∈ range q, ((q:ℝ)-1-i)*(f (i+1)*(2*g (i+1)-g i-g (i+2)) +
        g (i+1)*(2*f (i+1)-f i-f (i+2)))) / q := by
  intro f g K
  have h (i : ℕ) : f (i+1)*(2*g (i+1)-g i-g (i+2)) + g (i+1)*(2*f (i+1)-f i-f (i+2)) =
      ∑ k ∈ range s, ∑ l ∈ range s, c k*c l*(2-cos (x k)-cos (y l))*
        (cos (((i:ℝ)+1)*(x k-y l))-cos (((i:ℝ)+1)*(x k+y l))) :=
    energyExpansion s c x y i
  simp_rw [h,mul_sum]
  conv_rhs => rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro k _
  rw [sum_comm (s:=range q),sum_div]
  apply sum_congr rfl
  intro l _
  unfold K
  rw [← sub_div,← sum_sub_distrib,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma oneCos (t : ℝ) (i : ℕ) :
    2*(1-cos t)*cos (((i:ℝ)+1)*t) =
      (cos (((i:ℝ)+1)*t)-cos (i*t)) -
      (cos (((i:ℝ)+2)*t)-cos (((i:ℝ)+1)*t)) := by
  let y := ((i:ℝ)+1)*t
  rw [show (i:ℝ)*t = y-t by unfold y; ring,
    show ((i:ℝ)+2)*t = y+t by unfold y; ring,cos_sub y t,cos_add y t]
  change 2*(1-cos t)*cos y = (cos y - _) - (_ - cos y)
  ring

lemma cosSeries (t : ℝ) (q : ℕ) :
    2*(1-cos t)*(∑ i ∈ range q, ((q:ℝ)-1-i)*cos (((i:ℝ)+1)*t)) =
      1-cos (q*t) - q*(1-cos t) := by
  let f := fun i : ℕ => cos (((i:ℝ)+1)*t)-cos (i*t)
  have hs (n : ℕ) : 2*(1-cos t)*(∑ i ∈ range n, cos (((i:ℝ)+1)*t)) = f 0 - f n := by
    rw [mul_sum,← sum_range_sub' f]
    apply sum_congr rfl
    intro i _
    unfold f
    push_cast
    rw [show (i:ℝ)+1+1 = (i:ℝ)+2 by ring]
    exact oneCos t i
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    push_cast
    have er (i : ℕ) : ((q:ℝ)+1-1-i)*cos (((i:ℝ)+1)*t) =
        ((q:ℝ)-1-i)*cos (((i:ℝ)+1)*t) + cos (((i:ℝ)+1)*t) := by ring
    simp_rw [er]
    rw [sum_add_distrib,mul_add,mul_add,ih,hs]
    simp only [f,Nat.cast_zero,zero_add,one_mul,zero_mul,cos_zero]
    ring

lemma fejerValue (q : ℕ) (hq : 0 < q) (t : ℝ) :
    (if cos t = 1 then (q:ℝ)/2 else (1-cos (q*t))/(2*q*(1-cos t))) =
      (∑ i ∈ range q, ((q:ℝ)-1-i)*cos (((i:ℝ)+1)*t))/q + 1/2 := by
  have qp : (0:ℝ) < q := by positivity
  split
  · rename_i h
    have hc (i : ℕ) : cos ((i:ℝ)*t) = 1 := by
      have st : sin t = 0 := by nlinarith [sin_sq_add_cos_sq t]
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,cos_add,ih,h,st]; ring
    have hx (i : ℕ) : cos (((i:ℝ)+1)*t) = 1 := by rw [← Nat.cast_succ,hc]
    simp_rw [hx,mul_one]
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have ids : (∑ i ∈ range q, (i:ℝ))*2 = q*((q:ℝ)-1) := by
      have he := congrArg (fun x : ℕ => (x:ℝ)) (sum_range_id_mul_two q)
      simpa [Nat.cast_sub hq] using he
    field_simp
    linarith
  · rename_i h
    have nz : 1-cos t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have he := cosSeries t q
    generalize (∑ i ∈ range q, ((q:ℝ)-1-i)*cos (((i:ℝ)+1)*t)) = u at he ⊢
    field_simp
    linarith

set_option maxHeartbeats 600000 in
lemma fejerEnergy (s q : ℕ) (hq : 0 < q) (c x y : ℕ → ℝ) :
    let f := fun n : ℕ => ∑ k ∈ range s, c k * sin (n*x k)
    let g := fun n : ℕ => ∑ k ∈ range s, c k * sin (n*y k)
    let K := fun t : ℝ => if cos t = 1 then (q:ℝ)/2 else (1-cos (q*t))/(2*q*(1-cos t))
    (∑ k ∈ range s, ∑ l ∈ range s, c k*c l*(2-cos (x k)-cos (y l))*
      (K (x k-y l)-K (x k+y l))) =
      (∑ i ∈ range q, ((q:ℝ)-1-i)*(f (i+1)*(2*g (i+1)-g i-g (i+2)) +
        g (i+1)*(2*f (i+1)-f i-f (i+2)))) / q := by
  intro f g K
  unfold K
  simp_rw [fejerValue q hq, add_sub_add_right_eq_sub]
  exact finiteSpectrum s q c x y

lemma energyPoint (f g : ℕ → ℝ) (i : ℕ) :
    let p := fun j => (f (j+1) - f j)*(g (j+1) - g j)
    let u := fun j => f j*g j
    f (i+1)*(2*g (i+1) - g i - g (i+2)) +
    g (i+1)*(2*f (i+1) - f i - f (i+2)) =
      p i + p (i+1) - ((u (i+2) - u (i+1)) - (u (i+1) - u i)) := by
  dsimp only
  ring

lemma energySum (f g : ℕ → ℝ) (hf : f 0 = 0) (hg : g 0 = 0) (q : ℕ) :
    let p := fun i => (f (i+1)-f i)*(g (i+1)-g i)
    let B := fun i => f (i+1)*(2*g (i+1)-g i-g (i+2)) +
                      g (i+1)*(2*f (i+1)-f i-f (i+2))
    (∑ i ∈ range q, ((q:ℝ)-1-i)*B i) =
      2*(∑ i ∈ range q, ∑ j ∈ range i, p j) + (∑ i ∈ range q, p i) - f q*g q := by
  intro p B
  let u := fun i => f i*g i
  have point (i : ℕ) : B i = p i + p (i+1) - ((u (i+2)-u (i+1))-(u (i+1)-u i)) :=
    energyPoint f g i
  have aux (n : ℕ) :
      (∑ i ∈ range n, B i) = 2 * (∑ i ∈ range n, p i) + p n - (u (n+1)-u n) := by
    induction n with
    | zero => simp [p,u,hf,hg]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, ih, point]
      ring
  have e (n : ℕ) : (∑ i ∈ range n, ((n:ℝ)-1-i)*B i) =
      2*(∑ i ∈ range n, ∑ j ∈ range i, p j) + (∑ i ∈ range n, p i) - u n := by
    induction n with
    | zero => simp [u,hf]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ (fun i => ∑ j ∈ range i, p j), sum_range_succ p]
      push_cast
      have er : ∀ i : ℕ, ((n:ℝ)+1-1-i)*B i = ((n:ℝ)-1-i)*B i + B i := by intro i; ring
      simp_rw [er]
      rw [sum_add_distrib,ih,aux]
      ring
  exact e q

lemma prefixProduct (h : ℕ → Prop) [DecidablePred h] (f g : ℕ → ℝ)
    (A B a b : ℝ) (q : ℕ)
    (hf : f 0 = 0) (hg : g 0 = 0) (ha : 0 ≤ A) (ha' : A ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ B) (hb' : B ≤ b) (hb1 : b ≤ 1)
    (ae : q*(a-A) ≤ 1/8) (be : q*(b-B) ≤ 1/8)
    (fu : ∀ n, n ≤ q → |f n| ≤ 1/2) (gu : ∀ n, n ≤ q → |g n| ≤ 1/2)
    (cross : ∀ i, i < q →
     (f (i+1)-f i + A)*(g (i+1)-g i+B) ≤
       (if h i then (1:ℝ) else 0) + (if i=0 then 1/4 else 0)) :
    ∀ n : ℕ, n ≤ q →
    (∑ i ∈ range n, (f (i+1)-f i)*(g (i+1)-g i)) ≤
      (Nat.count h n:ℝ) - n*(a*b) + 3/2 := by
  intro n hn
  have hsum := sum_le_sum (s:=range n) (fun i hi => cross i ((mem_range.mp hi).trans_le hn))
  have eq (i : ℕ) : (f (i+1)-f i+A)*(g (i+1)-g i+B) =
      (f (i+1)-f i)*(g (i+1)-g i) + B*(f (i+1)-f i) + A*(g (i+1)-g i) + A*B := by ring
  have count : (∑ i ∈ range n, if h i then (1:ℝ) else 0) = Nat.count h n := by
    simp only [sum_boole,Nat.count_eq_card_filter_range]
  have inj : (∑ i ∈ range n, if i=0 then (1/4:ℝ) else 0) ≤ 1/4 := by
    rw [sum_ite_eq']
    split <;> norm_num
  simp_rw [eq, sum_add_distrib, ← mul_sum, sum_range_sub, hf, hg, sub_zero,
    sum_const, card_range,nsmul_eq_mul, count] at hsum
  have err : (n:ℝ)*(a*b-A*B) ≤ 1/4 := by
    have step : a*b-A*B ≤ (a-A)+(b-B) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb1),
        mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr (ha'.trans ha1))]
    have nn : (n:ℝ) ≤ q := by exact_mod_cast hn
    calc
      _ ≤ (n:ℝ)*((a-A)+(b-B)) := mul_le_mul_of_nonneg_left step (by positivity)
      _ ≤ (q:ℝ)*((a-A)+(b-B)) := mul_le_mul_of_nonneg_right nn
        (add_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'))
      _ ≤ _ := by linarith
  have fl : -(1/2:ℝ) ≤ B*f n := by nlinarith [(abs_le.mp (fu n hn)).1]
  have gl : -(1/2:ℝ) ≤ A*g n := by nlinarith [(abs_le.mp (gu n hn)).1]
  linarith only [inj,hsum,fl,gl,err]

lemma productEnergyBound (f g : ℕ → ℝ) (h : ℕ → Prop) [DecidablePred h] (q : ℕ) (d : ℝ)
    (hq : 1 < q) (hf : f 0 = 0) (hg : g 0 = 0) (fu : |f q| ≤ 1/2) (gu : |g q| ≤ 1/2)
    (dp : 0 ≤ d)
    (pref : ∀ n : ℕ, n ≤ q →
      (∑ i ∈ range n, (f (i+1)-f i)*(g (i+1)-g i)) ≤ (Nat.count h n:ℝ) - n*d + 3/2)
    (low : 2*(∑ i ∈ range q, (Nat.count h i : ℝ)) ≤ (q:ℝ)*((q:ℝ)-1)*d) :
    (∑ i ∈ range q, ((q:ℝ)-1-i)*(f (i+1)*(2*g (i+1)-g i-g (i+2)) +
      g (i+1)*(2*f (i+1)-f i-f (i+2)))) / q ≤ 5 := by
  have hh := energySum f g hf hg q
  dsimp only at hh
  rw [hh]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr
  have hsum := sum_le_sum (s:=range q) (fun i hi => pref i (mem_range.mp hi).le)
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul] at hsum
  have ids : (∑ i ∈ range q, (i:ℝ))*2 = q*((q:ℝ)-1) := by
    have he := congrArg (fun x : ℕ => (x:ℝ)) (sum_range_id_mul_two q)
    simpa [Nat.cast_sub hq.le] using he
  have pq : (2:ℝ) ≤ q := by exact_mod_cast hq
  have nc : (Nat.count h q:ℝ) ≤ q := by exact_mod_cast Nat.count_le h
  have bound : -(1/4:ℝ) ≤ f q*g q := by
    have hab : |f q*g q| ≤ 1/4 := by
      rw [abs_mul]
      exact (mul_le_mul fu gu (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact (abs_le.mp hab).1
  linarith only [pq,nc,bound,pref q le_rfl,hsum,low,congrArg (· * d) ids,
    mul_nonneg (Nat.cast_nonneg q) dp]

lemma commonMarks (p u v : Prop) [Decidable p] [Decidable u] [Decidable v] :
    (if p then (1/2:ℝ) else if u then 1 else 0) *
    (if p then (1/2:ℝ) else if v then 1 else 0) ≤
    (if u ∧ v then (1:ℝ) else 0) + (if p then 1/4 else 0) := by
  by_cases hp : p <;> by_cases hu : u <;> by_cases hv : v <;> norm_num [hp,hu,hv]

set_option maxHeartbeats 1200000 in
lemma lowSpectrum (q : ℕ) (hq : 1 < q) :
  let hit := fun i : ℕ => Nat.sqrt (i^2/2) < Nat.sqrt ((i+1)^2/2) ∧
    Nat.sqrt (i^2/3) < Nat.sqrt ((i+1)^2/3)
  let low := fun q : ℕ =>
    6 * (2 * (∑ i ∈ range q, if hit i then q-1-i else 0))^2 ≤ (q*(q-1))^2
  let Z := fun q : ℕ =>
    let s : ℕ := 8*q^2
    let m := 2*(s:ℝ)+1
    let a := fun k : ℕ => ((k:ℝ)+1)*π/m
    let c := fun k => cot (a k)/m
    let x := fun k => 2*a k*⌊m*(1/√2)⌋
    let y := fun k => 2*a k*⌊m*(1/√3)⌋
    let K := fun t : ℝ => if cos t = 1 then (q:ℝ)/2 else (1-cos (q*t))/(2*q*(1-cos t))
    ∑ k ∈ range s, ∑ l ∈ range s, c k*c l*(2-cos (x k)-cos (y l))*
      (K (x k-y l)-K (x k+y l))
  low q → Z q ≤ 5 := by
  intro hit low Z h
  let t : ℝ := 1/√2
  let u : ℝ := 1/√3
  have tp : 0 < t := by unfold t; positivity
  have up : 0 < u := by unfold u; positivity
  have tl : t < 1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity),one_mul]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have ul : u < 1 := by
    unfold u
    rw [div_lt_iff₀ (by positivity),one_mul]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have sep (d : ℕ) (irr : Irrational (√(d:ℝ))) (hd : 0 < d) (hu : d ≤ 4)
      (i : ℕ) (hi : 0 < i) (hle : i ≤ q) (z : ℤ) :
      2/(16*(q:ℝ)) ≤ |i*(1/√(d:ℝ)) - z| := by
    by_contra! he
    exact hle.not_gt (obstruct irr (by positivity)
      (sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact_mod_cast hu⟩) hi (by omega) he)
  have st : ∀ i : ℕ, 0 < i → i ≤ q → ∀ z : ℤ, 2/(16*(q:ℝ)) ≤ |i*t-z| := by
    simpa only [Nat.cast_ofNat,t] using sep 2
      (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) (by decide) (by decide)
  have su : ∀ i : ℕ, 0 < i → i ≤ q → ∀ z : ℤ, 2/(16*(q:ℝ)) ≤ |i*u-z| := by
    simpa only [Nat.cast_ofNat,u] using sep 3
      (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) (by decide) (by decide)
  let s : ℕ := 8*q^2
  let m := 2*(s:ℝ)+1
  let a := fun k : ℕ => ((k:ℝ)+1)*π/m
  let c := fun k => cot (a k)/m
  let x := fun k => 2*a k*⌊m*t⌋
  let y := fun k => 2*a k*⌊m*u⌋
  let A := (⌊m*t⌋:ℝ)/m
  let B := (⌊m*u⌋:ℝ)/m
  let f := fun n : ℕ => ∑ k ∈ range s, c k * sin (n*x k)
  let g := fun n : ℕ => ∑ k ∈ range s, c k * sin (n*y k)
  obtain ⟨ha,ha',ae,hf,fu,df⟩ := sawSamples q t (by omega) tp tl st
  obtain ⟨hb,hb',be,hg,gu,dg⟩ := sawSamples q u (by omega) up ul su
  have cross (i : ℕ) (hi : i < q) :
      (f (i+1)-f i + A)*(g (i+1)-g i+B) ≤
        (if hit i then (1:ℝ) else 0) + (if i=0 then 1/4 else 0) := by
    have b2 : ⌊i*t⌋ < ⌊(i+1:ℕ)*t⌋ ↔ Nat.sqrt (i^2/2) < Nat.sqrt ((i+1)^2/2) := by
      simpa only [t,Nat.cast_ofNat] using jump_iff i 2 (by decide)
    have b3 : ⌊i*u⌋ < ⌊(i+1:ℕ)*u⌋ ↔ Nat.sqrt (i^2/3) < Nat.sqrt ((i+1)^2/3) := by
      simpa only [u,Nat.cast_ofNat] using jump_iff i 3 (by decide)
    have e1 : f (i+1)-f i+A =
       if i = 0 then (1/2:ℝ) else if ⌊i*t⌋ < ⌊(i+1:ℕ)*t⌋ then 1 else 0 := df i hi
    have e2 : g (i+1)-g i+B =
       if i = 0 then (1/2:ℝ) else if ⌊i*u⌋ < ⌊(i+1:ℕ)*u⌋ then 1 else 0 := dg i hi
    rw [e1,e2]
    simp only [hit, ← b2, ← b3]
    exact commonMarks _ _ _
  have pref := prefixProduct hit f g A B t u q hf hg ha ha' tl.le hb hb' ul.le ae be fu gu cross
  have lo : 2*(∑ i ∈ range q, (Nat.count hit i : ℝ)) ≤ (q:ℝ)*((q:ℝ)-1)*(t*u) := by
    have e := (by_area hit q).mpr h
    have hy := (ordinate q (∑ i ∈ range q, Nat.count hit i) hq).1.mp e
    have hz : 2*(∑ i ∈ range q, (Nat.count hit i : ℝ)) / ((q:ℝ)-1) ≤ q*t*u := by
      rw [Nat.cast_sum] at hy
      exact sub_nonpos.mp hy
    have hp : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hq)
    rw [div_le_iff₀ hp] at hz
    linarith only [hz]
  have he : Z q = (∑ i ∈ range q, ((q:ℝ)-1-i)*(f (i+1)*(2*g (i+1)-g i-g (i+2)) +
      g (i+1)*(2*f (i+1)-f i-f (i+2)))) / q := fejerEnergy s q (by omega) c x y
  rw [he]
  exact productEnergyBound f g hit q (t*u) hq hf hg (fu _ le_rfl) (gu _ le_rfl) (mul_pos tp up).le pref lo

lemma scaleKernel (z L : ℝ) (hL : 0 < L) :
    let x := 2*z*L/(z^2+L^2)
    |x| ≤ 1 ∧ (z ≤ 5 → x ≤ 10/L) := by
  intro x
  have den : 0 < z^2+L^2 := by positivity
  unfold x
  rw [abs_le, le_div_iff₀ den,div_le_iff₀ den]
  refine ⟨⟨by nlinarith [sq_nonneg (z+L)],by nlinarith [sq_nonneg (z-L)]⟩,?_⟩
  intro h
  rw [div_le_div_iff₀ den hL]
  nlinarith only [sq_nonneg z, mul_le_mul_of_nonneg_right h (sq_nonneg L)]

lemma bandBound (x : ℝ) (hx : |x| ≤ 1) (d : ℕ) :
    let v := 1-|x|
    let T := ∑ j ∈ range d, x*v^j
    T ≤ 1 ∧ (x ≤ 0 → 1+T = v^d) ∧ (0 ≤ x → T ≤ d*x ∧ 1+T = v^d + 2*T) := by
  intro v T
  have vp : 0 ≤ v := sub_nonneg.mpr hx
  have vl : v ≤ 1 := sub_le_self _ (abs_nonneg _)
  have he : T = (∑ j ∈ range d, v^j)*x := by unfold T; rw [← mul_sum,mul_comm]
  have hn (h : x ≤ 0) : 1+T=v^d := by
    have e : x = v-1 := by unfold v; rw [abs_of_nonpos h]; ring
    rw [he,e,geom_sum_mul]
    ring
  have hp (h : 0 ≤ x) : T = 1-v^d := by
    have e : x = -(v-1) := by unfold v; rw [abs_of_nonneg h]; ring
    rw [he,e,mul_neg,geom_sum_mul]
    ring
  refine ⟨?_,hn,?_⟩
  · rcases le_total x 0 with h|h
    · linarith [hn h,pow_le_one₀ vp vl (n:=d)]
    · linarith [hp h,pow_nonneg vp d]
  intro h
  constructor
  · calc
      _ ≤ ∑ _j ∈ range d, x := sum_le_sum fun j _ => mul_le_of_le_one_right h (pow_le_one₀ vp vl)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  · linarith [hp h]

lemma singleMark (x : ℝ) (hx : |x| ≤ 1) (d q : ℕ) (bad : Prop) [Decidable bad]
    (hb : bad → 2^((3000000:ℕ)*d) ≤ q → 2*d*x ≤ 1/16384) :
    2*(if bad then (1:ℝ) else 0) + (∑ j ∈ range d, x*(1-|x|)^j) ≤
      1 + (1-|x|)^d + 1/16384 + (if q < 2^((3000000:ℕ)*d) then 2 else 0) := by
  obtain ⟨hu,hn,hp⟩ := bandBound x hx d
  have hv := pow_nonneg (sub_nonneg.mpr hx) d
  split_ifs with h e e
  · linarith
  · rcases le_total x 0 with a|a
    · linarith [hn a]
    · linarith [(hp a).1,(hp a).2,hb h (le_of_not_gt e)]
  · linarith
  · linarith
lemma logBound (z : ℝ) (d q : ℕ) (h : z ≤ 5) (hq : 2^((3000000:ℕ)*d) ≤ q) :
    let L := ((Nat.log 2 q:ℝ)+1)/8
    2*d*(2*z*L/(z^2+L^2)) ≤ 1/16384 := by
  intro L
  have hL : 0 < L := by unfold L; positivity
  have he : 3000000*(d:ℝ) ≤ Nat.log 2 q := by exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) hq
  have lb : 3000000*(d:ℝ) ≤ 8*L := by unfold L; linarith
  apply (mul_le_mul_of_nonneg_left ((scaleKernel z L hL).2 h)
    (by positivity : (0:ℝ) ≤ 2*d)).trans
  rw [← mul_div_assoc, div_le_iff₀ hL]
  linarith [Nat.cast_nonneg (α:=ℝ) d]

lemma earlyCost (R : Finset ℕ) (M : ℕ) :
    (∑ q ∈ R, if q < M then (2:ℝ) else 0) ≤ 2*(M:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have sub : R.filter (fun q => q < M) ⊆ range M := fun _ h => mem_range.mpr (mem_filter.mp h).2
  exact_mod_cast (card_le_card sub).trans_eq (card_range M)

lemma harmonicLower (f : ℕ → ℝ) (C : ℝ)
    (h : ∀ n, -C ≤ ∑ i ∈ range n, f i) (n : ℕ) :
    -C ≤ ∑ i ∈ range n, (1/((i:ℝ)+1))*f i := by
  let w := fun i : ℕ => 1/((i:ℝ)+1)
  have he := sum_range_by_parts w f n
  simp only [smul_eq_mul] at he
  change -C ≤ ∑ i ∈ range n, w i*f i
  rw [he]
  have m (i : ℕ) : w (i+1)-w i ≤ 0 := by
    apply sub_nonpos.mpr
    unfold w
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have e := sum_le_sum (s:=range (n-1)) (fun i _ =>
    mul_le_mul_of_nonpos_left (h (i+1)) (m i))
  rw [← sum_mul,sum_range_sub,show w 0 = 1 by simp [w]] at e
  have p : 0 ≤ w (n-1) := by unfold w; positivity
  linarith only [e,mul_le_mul_of_nonneg_left (h n) p]

lemma weightedObstruction (b : ℕ → Prop) [DecidablePred b]
    (B : ℕ) (bad : ∀ n, B < n → 4097*n < 8192*((range n).filter b).card) (n : ℕ) :
    let w := fun i : ℕ => 1/((i:ℝ)+1)
    let W := ∑ i ∈ range n, w i
    W / 4096 - 2*(B:ℝ) ≤ (∑ i ∈ range n, w i*(2*(if b i then 1 else 0) - 1)) := by
  intro w W
  let f := fun i => 2*(if b i then (1:ℝ) else 0) - 1 - 1/4096
  have h (k : ℕ) : -(2*(B:ℝ)) ≤ ∑ i ∈ range k, f i := by
    unfold f
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_boole,sum_const,sum_const,card_range,
      nsmul_eq_mul,nsmul_eq_mul]
    rcases le_or_gt k B with he|he
    · have hl : (k:ℝ) ≤ B := by exact_mod_cast he
      linarith [Nat.cast_nonneg (α:=ℝ) ((range k).filter b).card]
    · have ht : 4097*(k:ℝ) < 8192*(((range k).filter b).card:ℝ) := by exact_mod_cast bad k he
      linarith
  have hs := harmonicLower f _ h n
  have aux (i : ℕ) : 1/((i:ℝ)+1)*f i =
      w i*(2*(if b i then 1 else 0) - 1) - w i * (1/4096) := mul_sub _ _ _
  simp_rw [aux] at hs
  rw [sum_sub_distrib,← sum_mul] at hs
  unfold W
  linarith only [hs]

lemma weightedBands (x : ℕ → ℝ) (d : ℕ)
    (h : ∀ j : ℕ, ∃ C : ℝ, ∀ n : ℕ,
      -C ≤ ∑ i ∈ range n, (1/((i:ℝ)+1))*(x i*(1-|x i|)^j+
        (1/((j:ℝ)+1)-1/((j:ℝ)+2))/16384)) :
    ∃ C : ℝ, ∀ n : ℕ,
      let w := fun i : ℕ => 1/((i:ℝ)+1)
      (-C) - (∑ i ∈ range n, w i)/16384 ≤
        ∑ i ∈ range n, w i * (∑ j ∈ range d, x i*(1-|x i|)^j) := by
  choose C hC using h
  refine ⟨∑ j ∈ range d, C j,?_⟩
  intro n w
  have hs := sum_le_sum (s:=range d) fun j _ => hC j n
  rw [sum_neg_distrib,sum_comm] at hs
  have ee : (∑ j ∈ range d, (1/((j:ℝ)+1)-1/((j:ℝ)+2))/16384) ≤ 1/16384 := by
    have ew (j : ℕ) : 1/((j:ℝ)+1) - 1/((j:ℝ)+2) = w j - w (j+1) := by
      unfold w
      rw [Nat.cast_succ]
      ring
    simp_rw [ew]
    rw [← sum_div,sum_range_sub',show w 0 = 1 by simp [w]]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by unfold w; positivity)) (by norm_num)
  have iden (i : ℕ) :
      (∑ j ∈ range d, 1/((i:ℝ)+1)*(x i*(1-|x i|)^j+
        (1/((j:ℝ)+1)-1/((j:ℝ)+2))/16384)) ≤
        w i * (∑ j ∈ range d, x i*(1-|x i|)^j) + w i/16384 := by
    rw [← mul_sum,sum_add_distrib,mul_add]
    apply add_le_add le_rfl
    simpa only [w, ← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left ee (show 0 ≤ w i by unfold w; positivity)
  have hl := hs.trans (sum_le_sum (s:=range n) fun i _ => iden i)
  rw [sum_add_distrib,← sum_div] at hl
  linarith only [hl]

set_option maxHeartbeats 600000 in
lemma weightedUpper (b : ℕ → Prop) [DecidablePred b] (x : ℕ → ℝ)
    (d n : ℕ) (C : ℝ)
    (mark : ∀ i, |x i| ≤ 1 ∧ (b i → 2^((3000000:ℕ)*d) ≤ i → 2*d*x i ≤ 1/16384))
    (residual : 16384*(∑ i ∈ range n, (1/((i:ℝ)+1))*(1-|x i|)^d) ≤
        ∑ i ∈ range n, 1/((i:ℝ)+1))
    (odd : (-C) - (∑ i ∈ range n, 1/((i:ℝ)+1))/16384 ≤
      ∑ i ∈ range n, (1/((i:ℝ)+1))*(∑ j ∈ range d, x i*(1-|x i|)^j)) :
    let w := fun i : ℕ => 1/((i:ℝ)+1)
    (∑ i ∈ range n, w i*(2*(if b i then 1 else 0) - 1)) ≤
      C + 2*((2^((3000000:ℕ)*d):ℕ):ℝ) + 3*(∑ i ∈ range n, w i)/16384 := by
  intro w
  let M := 2^((3000000:ℕ)*d)
  have point (i : ℕ) :
      w i*(2*(if b i then 1 else 0) - 1) + w i*(∑ j ∈ range d, x i*(1-|x i|)^j) ≤
        w i*(1-|x i|)^d + w i/16384 + (if i < M then 2 else 0) := by
    have p : 0 ≤ w i := by unfold w; positivity
    have u : w i ≤ 1 := by unfold w; rw [div_le_iff₀ (by positivity)]; linarith
    have hb : w i*(if i < M then 2 else 0) ≤ (if i < M then 2 else 0) :=
      mul_le_of_le_one_left (by split <;> norm_num) u
    have e := mul_le_mul_of_nonneg_left (singleMark (x i) (mark i).1 d i (b i) (mark i).2) p
    linarith only [hb,e]
  have hs := sum_le_sum (s:=range n) fun i _ => point i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_div] at hs
  have ht := earlyCost (range n) M
  unfold w at hs ⊢
  linarith only [hs,ht,residual,odd]

set_option maxHeartbeats 600000 in
lemma harmonicCensus (b : ℕ → Prop) [DecidablePred b] (x : ℕ → ℝ)
    (even : ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ, ∃ n > B,
      16384*(∑ i ∈ range n, (1/((i:ℝ)+1))*(1-|x i|)^d) ≤ ∑ i ∈ range n, 1/((i:ℝ)+1))
    (odd : ∀ j : ℕ, ∃ C : ℝ, ∀ n : ℕ,
      -C ≤ ∑ i ∈ range n, (1/((i:ℝ)+1))*(x i*(1-|x i|)^j+
        (1/((j:ℝ)+1)-1/((j:ℝ)+2))/16384))
    (mark : ∀ i, |x i| ≤ 1 ∧ (b i → ∀ d : ℕ, 2^((3000000:ℕ)*d) ≤ i → 2*d*x i ≤ 1/16384)) :
    ∀ B : ℕ, ∃ n > B, 8192*((range n).filter b).card ≤ 4097*n := by
  intro B
  by_contra! h
  obtain ⟨d,_,he⟩ := even
  obtain ⟨C,hC⟩ := weightedBands x d odd
  let M := 2^((3000000:ℕ)*d)
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
      (16384*(C + 2*(M:ℝ) + 2*B)+1))
  obtain ⟨n,hn,hr⟩ := he k
  have lo := weightedObstruction b B h n
  have up := weightedUpper b x d n C (fun i => ⟨(mark i).1,fun hb => (mark i).2 hb d⟩) hr (hC n)
  have large := hk n hn.le
  dsimp only at lo up large
  linarith only [large,lo,up]

lemma prefixAt (r b : ℕ → Prop) [DecidablePred r] [DecidablePred b]
    (hi : (Set.ofPred r).Infinite) (n : ℕ) :
    let T := (range (Nat.nth r n)).filter r
    T.card = n ∧ (T.filter b).card = ((range n).filter fun i => b (Nat.nth r i)).card := by
  intro T
  have h := Nat.count_nth_of_infinite hi n
  constructor
  · exact (Nat.count_eq_card_filter_range _ _).symm.trans h
  symm
  apply card_bij (fun i _ => Nat.nth r i)
  · intro i hi'
    obtain ⟨he,hb⟩ := mem_filter.mp hi'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.nth_strictMono hi)
      (mem_range.mp he)), Nat.nth_mem_of_infinite hi i⟩,hb⟩
  · intro i _ j _ hij
    exact (Nat.nth_strictMono hi).injective hij
  · intro q hq
    obtain ⟨hm,hb⟩ := mem_filter.mp hq
    obtain ⟨he,hr⟩ := mem_filter.mp hm
    have eq := Nat.nth_count hr
    have hl : Nat.count r q < n := (Nat.nth_strictMono hi).lt_iff_lt.mp (by rw [eq]; exact mem_range.mp he)
    exact ⟨Nat.count r q,mem_filter.mpr ⟨mem_range.mpr hl,by simpa only [eq] using hb⟩,eq⟩

lemma recordsInfinite (H : ℕ → ℕ) (hn : ∀ k, 1024 < k → ∃ j, 0 < j ∧ k ≤ H j) :
    let r := fun q : ℕ => 0 < q ∧ max 1024 ((Ico 1 q).sup H) < H q
    (Set.ofPred r).Infinite := by
  intro r
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨M,hM⟩ := manyRecords H hn (a+2)
  by_contra! h
  have sub : ((Ioc 0 M).filter fun q => max 1024 ((Ico 1 q).sup H) < H q) ⊆
      range (a+1) := by
    intro q hq
    obtain ⟨hm,he⟩ := mem_filter.mp hq
    exact mem_range.mpr (Nat.lt_succ_of_le (h q ⟨(mem_Ioc.mp hm).1,he⟩))
  have hbad : a+2 ≤ a+1 := (hM M le_rfl).trans ((card_le_card sub).trans_eq (card_range _))
  omega

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂
  let height := fun d q : ℕ =>
    let p := (Nat.sqrt ((2*q)^2/d) + 1)/2
    (Nat.sqrt (q^2*d) + d*p) / Nat.dist (q^2) (d*p^2)
  let H := fun q => min (height 2 q) (height 3 q)
  let r := fun q : ℕ => 0 < q ∧ max 1024 ((Ico 1 q).sup H) < H q
  let hit := fun i : ℕ => Nat.sqrt (i^2/2) < Nat.sqrt ((i+1)^2/2) ∧
    Nat.sqrt (i^2/3) < Nat.sqrt ((i+1)^2/3)
  let low := fun q : ℕ =>
    6 * (2 * (∑ i ∈ range q, if hit i then q-1-i else 0))^2 ≤ (q*(q-1))^2
  let Z := fun q : ℕ =>
    let s : ℕ := 8*q^2
    let m := 2*(s:ℝ)+1
    let a := fun k : ℕ => ((k:ℝ)+1)*π/m
    let c := fun k => cot (a k)/m
    let x := fun k => 2*a k*⌊m*(1/√2)⌋
    let y := fun k => 2*a k*⌊m*(1/√3)⌋
    let K := fun t : ℝ => if cos t = 1 then (q:ℝ)/2 else (1-cos (q*t))/(2*q*(1-cos t))
    ∑ k ∈ range s, ∑ l ∈ range s, c k*c l*(2-cos (x k)-cos (y l))*
      (K (x k-y l)-K (x k+y l))
  let X := fun i : ℕ =>
    let q := Nat.nth r i
    let L := ((Nat.log 2 q:ℝ)+1)/8
    2*Z q*L/((Z q)^2+L^2)
  have hi : (Set.ofPred r).Infinite := recordsInfinite H arithHeight.2
  have bound (i : ℕ) : i ≤ Nat.nth r i := by
    simpa only [Nat.count_nth_of_infinite hi] using (Nat.count_le r (n:=Nat.nth r i))
  let b := fun i => low (Nat.nth r i)
  have hm (i : ℕ) : |X i| ≤ 1 ∧ (b i → ∀ d : ℕ, 2^((3000000:ℕ)*d) ≤ i → 2*d*X i ≤ 1/16384) := by
    let q := Nat.nth r i
    have hr : r q := Nat.nth_mem_of_infinite hi i
    have hq : 1 < q := by
      have hp := hr.1
      by_contra! h
      have h1 : q = 1 := by omega
      have hh : 1024 < H q := lt_of_le_of_lt (le_max_left _ _) hr.2
      rw [h1] at hh
      exact (show ¬1024 < H 1 by unfold H height; decide +kernel) hh
    refine ⟨(scaleKernel (Z q) (((Nat.log 2 q:ℝ)+1)/8) (by positivity)).1,?_⟩
    intro hb d hd
    have hz : Z q ≤ 5 := lowSpectrum q hq hb
    exact logBound (Z q) d q hz (hd.trans (bound i))
  unfold OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1
  intro height' H' P R hit' low' B
  obtain ⟨n,hn,he⟩ := harmonicCensus b X h₁ h₂ hm (B+1)
  let N := Nat.nth r n - 1
  have hl := bound n
  have eq : R N = (range (Nat.nth r n)).filter r := by
    ext q
    change q ∈ ((Ioc 0 N).filter fun i => max 1024 ((Ico 1 i).sup H) < H i) ↔ _
    have heq : q ≤ N ↔ q < Nat.nth r n := by unfold N; omega
    rw [mem_filter,mem_Ioc,mem_filter,mem_range,heq]
    exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩
  have hc : ((range (Nat.nth r n)).filter r).card = n := (prefixAt r low hi n).1
  have hb : (((range (Nat.nth r n)).filter r).filter low).card =
      ((range n).filter b).card := (prefixAt r low hi n).2
  refine ⟨N,by unfold N; omega,?_⟩
  change 8192 * ((R N).filter low).card ≤ 4097 * (R N).card
  rw [eq,hc,hb]
  exact he

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
