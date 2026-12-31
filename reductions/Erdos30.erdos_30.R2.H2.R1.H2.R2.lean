import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1

-- Reduction Erdos30.erdos_30.R2.H2.R1.H2.R2 of step Erdos30.erdos_30.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R2

open Finset
open scoped BigOperators

/-
Sidon diameter via ordinary rank crossings and complementary short differences. This builds on
the translate-counting idea in the public notes by @Zephirx and the complementary-difference
observation by @para1lel. The argument below combines an ordered rank sum with a dyadic window
identity. The lemma local_obstruction gives r(r+1)(k²-M) ≤ 2rU - 2X + kr∑Y, where M is the
diameter plus k. The open estimates concern different data. One compares ordered gaps at two
scales. The other uses just the support of differences near the two ends.
-/

/-
Write the ruler in increasing order. U is the mass of its realized short differences with
weights k-d. At one dyadic rank r between the cube root and the square root of k, compare rU
to the cost of chords crossing the distance threshold kr in the wrong direction for their
rank. Only rank separations between r/2 and 2r are counted. For fixed i the inner sum is also
a sum of areas, obtained by counting how many such chords cross each integer level on the way
to kr.
-/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ A : Finset ℕ, A.card = k → IsSidon (A : Set ℕ) →
    (∀ x ∈ A, ∀ y ∈ A, y-x+k ≤ k^2) →
    ∀ a : Fin k → ℕ, (∀ i, a i ∈ A) → StrictMono a →
    ∃ n : ℕ, let r := 2^n
    let t := k*r
    let U := ∑ d ∈ range k, if ∃ x ∈ A, x+(d+1) ∈ A then ((k-(d+1):ℕ):ℝ) else 0
    let X := fun i j : Fin k =>
      let s := j.val-i.val
      let d := (a j:ℝ) - a i
      if i < j ∧ r ≤ 2*s ∧ s ≤ 2*r then
        if s ≤ r then max (d-t) 0 else max (t-d) 0
      else 0
    k ≤ r^3 ∧ r^2 ≤ k ∧
      2*r*U - 2*(∑ i, ∑ j, X i j) ≤ (k:ℝ)^δ*k*(r:ℝ)^2

/-
D records ordinary positive differences. A lag d scores one for two hits at d and M-d, minus
one for two misses and zero otherwise. At width t the weight is min(d,2t-d) on 1..2t. It also
counts the nested intervals [j+1,2t-1-j] containing d for 0 ≤ j < t. Only the positive part of
each weighted total is charged. All lags used here have d ≤ kr ≤ k√k.
-/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k M : ℕ, K ≤ k → M ≤ k^2 →
    ∀ A : Finset ℕ, A.card = k → IsSidon (A : Set ℕ) →
    ∀ u ∈ A, ∀ v ∈ A, (∀ x ∈ A, u ≤ x ∧ x ≤ v) → M = v-u+k →
    ∀ n : ℕ, let r := 2^n
    let D := fun d : ℕ => if ∃ x ∈ A, x+d ∈ A then (1:ℝ) else 0
    let Y := fun i : ℕ =>
      let t := k*2^i
      let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
      max (∑ j ∈ range (2*t), T (j+1)*(D (j+1)+D (M-(j+1))-1)) 0 / t
    k ≤ r^3 → r^2 ≤ k → (∑ i ∈ range n, Y i) ≤ (k:ℝ)^δ*r

/-
Use a circle of circumference M = diameter + k. For f the indicator of the marks, E(t) is the
sum of squares of the counts in circular windows of width t. The initial width k does not wrap
any positive integer difference into the interior of its triangle.
-/
lemma window_cauchy {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (t : ℕ) :
    ((∑ x, f x) * t)^2 ≤ (M:ℝ)*∑ x : ZMod M, (∑ i ∈ range t, f (x-i))^2 := by
  let r (x : ZMod M) := ∑ i ∈ range t, f (x-i)
  have total : ∑ x, r x = (∑ x, f x) * t := by
    unfold r
    rw [sum_comm]
    have h (i : ℕ) : (∑ x, f (x-i)) = ∑ x, f x := by
      simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-(i:ZMod M))) f
    simp_rw [h]
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod M => (1:ℝ)) r
  simpa only [one_mul,total,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card] using hh

lemma padded_length {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (k : ℕ) (kp : 0 < k)
    (tot : ∑ x, f x = k)
    (init : ∑ x : ZMod M, (∑ i ∈ range k, f (x-i))^2 ≤ 2*(k:ℝ)^2-k) :
    k^2 ≤ 2*M := by
  have cc := window_cauchy f k
  rw [tot] at cc
  have h : (k:ℝ)^2 ≤ 2*M := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ)^2)
    linarith only [cc,mul_le_mul_of_nonneg_left init (Nat.cast_nonneg M),
      show 0 ≤ (M:ℝ)*k by positivity]
  exact_mod_cast h

/-
Adding one position to a window counts each new correlation twice, apart from its diagonal.
-/
lemma correlation_slide {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (i j : ℕ) :
    (∑ x, f (x-i)*f (x-↑(i+j:ℕ))) = ∑ x, f x*f (x-j) := by
  simpa [Nat.cast_add,sub_add_eq_sub_sub] using
    Equiv.sum_comp (Equiv.subRight (i:ZMod M)) (fun x => f x*f (x-j))

lemma energy_step {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (t : ℕ) :
    let E := fun n : ℕ => ∑ x, (∑ i ∈ range n, f (x-i))^2
    let c := fun d : ℕ => ∑ x, f x*f (x-d)
    E (t+1) = E t + 2*(∑ i ∈ range t, c (i+1)) + c 0 := by
  intro E c
  have rev : (∑ i ∈ range t, ∑ x, f (x-i)*f (x-t)) = ∑ i ∈ range t, c (i+1) := by
    rw [← sum_range_reflect (fun i => c (i+1))]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : i + (t-1-i+1) = t := by omega
    have h := correlation_slide f i (t-1-i+1)
    rw [he] at h
    exact h
  have diag : (∑ x, f (x-t)^2) = c 0 := by
    simpa [c,pow_two] using correlation_slide f t 0
  unfold E
  simp_rw [sum_range_succ,add_sq]
  simp only [sum_add_distrib]
  rw [diag]
  simp_rw [mul_assoc,← mul_sum]
  congr 2
  simp_rw [sum_mul]
  rw [sum_comm]
  rw [rev]

lemma energy_triangle {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (t : ℕ) :
    let c := fun d : ℕ => ∑ x, f x*f (x-d)
    (∑ x, (∑ i ∈ range t, f (x-i))^2) =
      (t:ℝ)^2+(c 0-1)*t + 2*∑ i ∈ range t, ((t-(i+1):ℕ):ℝ)*(c (i+1)-1) := by
  intro c
  induction t with
  | zero => simp
  | succ t ih =>
    have h : (∑ i ∈ range (t+1), (((t+1)-(i+1):ℕ):ℝ)*(c (i+1)-1)) =
        (∑ i ∈ range t, ((t-(i+1):ℕ):ℝ)*(c (i+1)-1)) +
          (∑ i ∈ range t, c (i+1)) - t := by
      rw [sum_range_succ,tsub_self,Nat.cast_zero,zero_mul,add_zero]
      have ee (i : ℕ) (hi : i ∈ range t) :
          (((t+1)-(i+1):ℕ):ℝ)*(c (i+1)-1) =
            ((t-(i+1):ℕ):ℝ)*(c (i+1)-1) + c (i+1) - 1 := by
        rw [show t+1-(i+1)=t-(i+1)+1 by have := mem_range.mp hi; omega]
        push_cast
        ring
      rw [sum_congr rfl ee,sum_sub_distrib,sum_add_distrib,sum_const,card_range,
        nsmul_eq_mul,mul_one]
    have hs := energy_step f t
    rw [h,Nat.cast_succ]
    unfold c at *
    dsimp only at hs
    linarith only [hs,ih]

/-
The difference between the triangle at 2t and two triangles at t is a nonnegative tent. In the
doubling formula the diagonal cancels, and only excess over multiplicity one has to be
budgeted.
-/
lemma tent_identity {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (t : ℕ) :
    let E := fun w : ℕ => ∑ x, (∑ i ∈ range w, f (x-i))^2
    let c := fun d : ℕ => ∑ x, f x*f (x-d)
    let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
    E (2*t) = 2*E t + 2*(t:ℝ)^2 + 2*∑ i ∈ range (2*t), T (i+1)*(c (i+1)-1) := by
  intro E c T
  have pad :
      (∑ i ∈ range t, ((t-(i+1):ℕ):ℝ)*(c (i+1)-1)) =
      ∑ i ∈ range (2*t), ((t-(i+1):ℕ):ℝ)*(c (i+1)-1) := by
    refine sum_subset (range_mono (by omega)) ?_
    intro i _ hn
    rw [mem_range] at hn
    rw [show t-(i+1)=0 by omega,Nat.cast_zero,zero_mul]
  have h := energy_triangle f t
  have g := energy_triangle f (2*t)
  dsimp only at h g
  unfold c at pad
  rw [pad] at h
  rw [Nat.cast_mul,Nat.cast_ofNat] at g
  unfold T E c
  simp_rw [sub_mul (((2*t - (_ + 1):ℕ):ℝ)),mul_assoc (2:ℝ)]
  rw [sum_sub_distrib,← mul_sum]
  linarith only [h,g]

/-
Dividing the error by the current width lets all positive tent errors share one budget.
-/
lemma normal_transfer (E : ℕ → ℝ) (P : ℕ → ℝ) (k n : ℕ)
    (U : ℝ) (init : E k ≤ (k:ℝ)^2+2*U)
    (step : ∀ i < n, let t := k*2^i
      E (2*t) ≤ 2*E t + 2*(t:ℝ)^2 + 2*t*P i) :
    let t := k*2^n
    E t ≤ 2*↑(2^n:ℕ)*U + (t:ℝ)^2 + t*∑ i ∈ range n, P i := by
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,range_zero,sum_empty,mul_zero,add_zero]
    push_cast
    linarith only [init]
  | succ n ih =>
    have h := ih (fun i hi => step i (by omega))
    have hh := step n (Nat.lt_succ_self n)
    dsimp only at h hh ⊢
    rw [show k*2^(n+1) = 2*(k*2^n) by ring,Nat.cast_mul (m:=2),Nat.cast_ofNat,
      sum_range_succ]
    rw [show 2^(n+1) = 2*2^n by ring,Nat.cast_mul (m:=2),Nat.cast_ofNat]
    linarith only [h,hh]

lemma tent_upper {M k : ℕ} [NeZero M] (f : ZMod M → ℝ) (n : ℕ) (kp : 0 < k)
    (U : ℝ) (init : ∑ x, (∑ d ∈ range k, f (x-d))^2 ≤ (k:ℝ)^2+2*U) :
    let c := fun d : ℕ => ∑ x, f x*f (x-d)
    let Y := fun i : ℕ =>
      let t := k*2^i
      let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
      max (∑ j ∈ range (2*t), T (j+1)*(c (j+1)-1)) 0 / t
    let t := k*2^n
    ∑ x, (∑ d ∈ range t, f (x-d))^2 ≤ 2*↑(2^n:ℕ)*U+(t:ℝ)^2+t*∑ i ∈ range n, Y i := by
  intro c Y
  let E (w : ℕ) := ∑ x, (∑ d ∈ range w, f (x-d))^2
  apply normal_transfer E Y k n U init
  intro i _ t
  let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
  let y := ∑ j ∈ range (2*t), T (j+1)*(c (j+1)-1)
  have eq : E (2*t) = 2*E t + 2*(t:ℝ)^2 + 2*y := tent_identity f t
  have tp : (t:ℝ) ≠ 0 := by unfold t; positivity
  have u : (t:ℝ)*Y i = max y 0 := mul_div_cancel₀ _ tp
  linarith only [eq,u,le_max_left y 0]

/-
The clockwise distances to the marks s places ahead in circular order sum to sM. The same
pairs cross the cut in the rank circle and in the distance circle.
-/
lemma oriented_length {M : ℕ} [NeZero M] (x y : ZMod M) :
    ((y-x).val:ℝ) + x.val - y.val = if y.val < x.val then (M:ℝ) else 0 := by
  split
  next h =>
    have xM := x.val_lt
    have e : (((M+y.val-x.val:ℕ)):ZMod M) = y-x := by
      rw [Nat.cast_sub (by omega : x.val ≤ M+y.val), Nat.cast_add, ZMod.natCast_self,
        zero_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have f : (y-x).val = M+y.val-x.val := by
      conv => lhs; rw [← e]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [f, Nat.cast_sub (by omega), Nat.cast_add]
    ring
  next h =>
    rw [ZMod.val_sub (le_of_not_gt h), Nat.cast_sub (le_of_not_gt h)]
    ring

lemma row_lengths {k M : ℕ} [NeZero k] [NeZero M] (a : ZMod k → ZMod M)
    (ord : ∀ i j, (a i).val < (a j).val ↔ i.val < j.val)
    (s : ℕ) (hs : s < k) :
    ∑ i : ZMod k, (((a (i+s)-a i).val):ℝ) = (s:ℝ)*M := by
  have h (i : ZMod k) :
      (((a (i+s)-a i).val:ℝ)+(a i).val-(a (i+s)).val)*k =
        ((s:ℝ)+i.val-(i+s).val)*M := by
    have e := oriented_length i (i+s)
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hs] at e
    rw [oriented_length,e]
    simp only [ord]
    split <;> ring
  have l := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  have A := Equiv.sum_comp (Equiv.addRight (s:ZMod k)) (fun i => ((a i).val:ℝ))
  have I := Equiv.sum_comp (Equiv.addRight (s:ZMod k)) (fun i => (i.val:ℝ))
  simp only [Equiv.coe_addRight] at A I
  simp only [← sum_mul,sum_sub_distrib,sum_add_distrib,A,I,add_sub_cancel_right,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul] at l
  have kp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  apply mul_right_cancel₀ kp.ne'
  linarith only [l]

/-
Enumerate all pairs by starting rank and forward rank displacement.
-/
lemma circle_index {k : ℕ} [NeZero k] (g : ZMod k → ℝ) (i : ZMod k) :
    ∑ s ∈ range k, g (i+s) = ∑ j, g j := by
  refine (sum_bij (s:=range k) (t:=univ) (g:=fun j : ZMod k => g (i+j))
    (fun s _ => (s:ZMod k)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)).trans
      (Equiv.sum_comp (Equiv.addLeft i) g)
  · intro s hs r hr he
    have h := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hs),
      ZMod.val_natCast_of_lt (mem_range.mp hr)] at h
  · exact fun j _ => ⟨j.val,mem_range.mpr j.val_lt,j.natCast_zmod_val⟩

lemma rank_correlation {k M : ℕ} [NeZero k] [NeZero M] (a : ZMod k → ZMod M)
    (inj : Function.Injective a) (d : ℕ) :
    let B := univ.image a
    let f := fun x : ZMod M => if x ∈ B then (1:ℝ) else 0
    ∑ x, f x*f (x-d) =
      ∑ s ∈ range k, ∑ i : ZMod k, if a (i+s)-a i = (d:ZMod M) then (1:ℝ) else 0 := by
  intro B f
  have expand (x : ZMod M) :
      f x = ∑ i, if a i = x then (1:ℝ) else 0 := by
    rw [← sum_image (f:=fun y => if y = x then (1:ℝ) else 0) inj.injOn]
    simp [f,B]
  rw [sum_comm (s:=range k)]
  have h (i : ZMod k) : (∑ s ∈ range k, if a (i+s)-a i = (d:ZMod M) then (1:ℝ) else 0) =
      ∑ j, if a j-a i = (d:ZMod M) then (1:ℝ) else 0 :=
    circle_index (fun j => if a j-a i = (d:ZMod M) then (1:ℝ) else 0) i
  simp_rw [h]
  rw [sum_comm (s:=univ) (f:=fun i j => if a j-a i = (d:ZMod M) then (1:ℝ) else 0)]
  have h' (x : ZMod M) : f x*f (x-d) = if x ∈ B then f (x-d) else 0 := by
    by_cases hx : x ∈ B <;> simp [f,hx]
  simp_rw [h']
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold B
  rw [sum_image inj.injOn]
  refine sum_congr rfl fun j _ => ?_
  rw [expand]
  have hsub (x y z : ZMod M) : x-y=z ↔ y=x-z := by
    rw [sub_eq_iff_eq_add',eq_sub_iff_add_eq,eq_comm]
  simp_rw [hsub]

/-
Each nondiagonal chord contributes at least the positive part of t minus its length to the
triangular correlation sum.
-/
lemma chord_charge {M : ℕ} [NeZero M] (t : ℕ) (z : ZMod M) (hz : z ≠ 0) :
    max ((t:ℝ)-z.val) 0 ≤
      ∑ d ∈ range t, ((t-(d+1):ℕ):ℝ) * (if z = ((d+1:ℕ):ZMod M) then (1:ℝ) else 0) := by
  have hp (d : ℕ) (_ : d ∈ range t) :
      0 ≤ ((t-(d+1):ℕ):ℝ) * (if z = ((d+1:ℕ):ZMod M) then (1:ℝ) else 0) := by
    split <;> positivity
  refine max_le ?_ (sum_nonneg hp)
  by_cases h : z.val ≤ t
  · have hp' : z.val ≠ 0 := mt (ZMod.val_eq_zero _).mp hz
    apply le_trans _ (single_le_sum hp (mem_range.mpr (by omega : z.val - 1 < t)))
    rw [show z.val-1+1=z.val by omega,ZMod.natCast_zmod_val,if_pos rfl,mul_one,Nat.cast_sub h]
  · have : (t:ℝ) ≤ z.val := by exact_mod_cast le_of_not_ge h
    exact (sub_nonpos.mpr this).trans (sum_nonneg hp)

lemma rank_triangle {k M : ℕ} [NeZero k] [NeZero M] (a : ZMod k → ZMod M)
    (inj : Function.Injective a) (t : ℕ) :
    let B := univ.image a
    let f := fun x : ZMod M => if x ∈ B then (1:ℝ) else 0
    let c := fun d : ℕ => ∑ x, f x * f (x-d)
    (∑ j ∈ range (k-1), ∑ i : ZMod k, max ((t:ℝ)-(a (i+↑(j+1:ℕ))-a i).val) 0) ≤
      ∑ d ∈ range t, ((t-(d+1):ℕ):ℝ)*c (d+1) := by
  intro B f c
  let G (s d : ℕ) (i : ZMod k) := ((t-(d+1):ℕ):ℝ) *
    (if a (i+s)-a i = ((d+1:ℕ):ZMod M) then (1:ℝ) else 0)
  have ce (d : ℕ) : ((t-(d+1):ℕ):ℝ)*c (d+1) =
      ∑ s ∈ range k, ∑ i : ZMod k, G s d i := by
    have he := rank_correlation a inj (d+1)
    change c (d+1) = _ at he
    rw [he]
    simp only [G,mul_sum]
  simp_rw [ce]
  rw [sum_comm (s:=range t)]
  let H (s : ℕ) := ∑ d ∈ range t, ∑ i, G s d i
  have kp := Nat.pos_of_ne_zero (NeZero.ne k)
  have cut : ∑ s ∈ range k, H s = (∑ j ∈ range (k-1), H (j+1)) + H 0 := by
    have h := sum_range_succ' H (k-1)
    rwa [show k-1+1=k by omega] at h
  rw [cut]
  have hn : 0 ≤ H 0 := by
    unfold H G
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> positivity
  refine le_trans ?_ (le_add_of_nonneg_right hn)
  refine sum_le_sum fun j hj => ?_
  unfold H
  rw [sum_comm (s:=range t)]
  refine sum_le_sum fun i _ => chord_charge _ _ ?_
  intro he
  have z := add_left_cancel (show i+((j+1:ℕ):ZMod k) = i+0 by
    rw [add_zero]; exact inj (sub_eq_zero.mp he))
  have u := congrArg ZMod.val z
  have := mem_range.mp hj
  rw [ZMod.val_natCast_of_lt (by omega : j+1 < k),ZMod.val_zero] at u
  omega

/-
Use the linear lower bound t minus the chord length in the first r rows and zero elsewhere.
For ordinary forward chords in the middle band retain the exact gain over this lower bound.
-/
lemma straight_charge {k M : ℕ} [NeZero k] [NeZero M] (a : ZMod k → ZMod M)
    (ord : ∀ i j, (a i).val < (a j).val ↔ i.val < j.val)
    (t r s : ℕ) (hs : s < k) :
    let X := fun i : ZMod k =>
      let j := i + s
      let d := ((a j).val:ℝ) - (a i).val
      if i.val < j.val ∧ r ≤ 2*s ∧ s ≤ 2*r then
        if s ≤ r then max (d-t) 0 else max (t-d) 0
      else 0
    (if s ≤ r then (k:ℝ)*t - s*M else 0) + ∑ i, X i ≤
      ∑ i, max ((t:ℝ)-(a (i+s)-a i).val) 0 := by
  intro X
  let U (i : ZMod k) := (t:ℝ) - (a (i+s)-a i).val
  have eq : (if s ≤ r then (k:ℝ)*t - s*M else 0) =
      ∑ i : ZMod k, if s ≤ r then U i else 0 := by
    by_cases h : s ≤ r
    · simp only [h,if_true,U,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
        row_lengths a ord s hs]
    · simp [h]
  rw [eq,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  change _ ≤ max (U i) 0
  by_cases c : i.val < (i+s).val ∧ r ≤ 2*s ∧ s ≤ 2*r
  · have e : U i = (t:ℝ)-(((a (i+s)).val:ℝ)-(a i).val) := by
      have h := (ord i (i+s)).mpr c.1
      unfold U
      rw [ZMod.val_sub h.le,Nat.cast_sub h.le]
    simp only [e,X,if_pos c]
    by_cases h : s ≤ r
    · simp only [h,if_true]
      rw [add_max]
      apply max_le
      · rw [show (t:ℝ)-(((a (i+s)).val:ℝ)-(a i).val) +
            (((a (i+s)).val:ℝ)-(a i).val-t) = 0 by ring]
        exact le_max_right _ _
      · rw [add_zero]
        exact le_max_left _ _
    · simp [h]
  · simp only [X,if_neg c,add_zero]
    split
    · exact le_max_left _ _
    · exact le_max_right _ _

lemma straight_sum (k M r t : ℕ) (hr : r < k) :
    2 * (∑ j ∈ range (k-1), if j+1 ≤ r then (k:ℝ)*t - ↑(j+1:ℕ)*M else 0) =
      2*r*(k:ℝ)*t-(r:ℝ)*(r+1)*M := by
  have c : (range (k-1)).filter (fun j => j+1 ≤ r) = range r := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,c]
  clear hr c
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    linarith only [ih]

lemma tri_weight (t : ℕ) :
    2*∑ d ∈ range t, ((t-(d+1):ℕ):ℝ) = (t:ℝ)^2-t := by
  have h : ∑ d ∈ range t, ((t-(d+1):ℕ):ℝ) = ∑ d ∈ range t, (d:ℝ) := by
    rw [← sum_range_reflect (fun i => (i:ℝ))]
    exact sum_congr rfl fun i _ => by rw [show t-(i+1)=t-1-i by omega]
  rw [h]
  clear h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih]

lemma rank_lower {k M : ℕ} [NeZero k] [NeZero M] (a : ZMod k → ZMod M)
    (inj : Function.Injective a)
    (ord : ∀ i j, (a i).val < (a j).val ↔ i.val < j.val)
    (r t : ℕ) (hr : r < k) :
    let B := univ.image a
    let f := fun x : ZMod M => if x ∈ B then (1:ℝ) else 0
    let X := fun s : ℕ => fun i : ZMod k =>
      let j := i + s
      let d := ((a j).val:ℝ) - (a i).val
      if i.val < j.val ∧ r ≤ 2*s ∧ s ≤ 2*r then
        if s ≤ r then max (d-t) 0 else max (t-d) 0
      else 0
    (k:ℝ)*t + 2*r*(k:ℝ)*t - (r:ℝ)*(r+1)*M +
      2*(∑ j ∈ range (k-1), ∑ i, X (j+1) i) ≤
        ∑ x, (∑ d ∈ range t, f (x-d))^2 := by
  intro B f X
  let c (d : ℕ) := ∑ x, f x * f (x-d)
  let W (d : ℕ) := ((t-(d+1):ℕ):ℝ)
  have diag : c 0 = k := by
    have h (x : ZMod M) : f x * f x = f x := by unfold f; split <;> simp
    have card : B.card = k := by
      unfold B
      rw [card_image_of_injective _ inj,card_univ,ZMod.card]
    simp only [c,Nat.cast_zero,sub_zero,h]
    simp [f,card]
  have en := energy_triangle f t
  change _ = (t:ℝ)^2+(c 0-1)*t+2*∑ d ∈ range t, W d*(c (d+1)-1) at en
  rw [diag] at en
  simp_rw [mul_sub,mul_one] at en
  rw [sum_sub_distrib] at en
  have st := rank_triangle a inj t
  change _ ≤ ∑ d ∈ range t, W d*c (d+1) at st
  have lb := le_trans (sum_le_sum
    (fun j hj => straight_charge a ord t r (j+1) (by have := mem_range.mp hj; omega))) st
  rw [sum_add_distrib] at lb
  have h := tri_weight t
  change 2*∑ d ∈ range t, W d = _ at h
  unfold X
  linarith only [en,lb,h,straight_sum k M r t hr]

/-
Integer Sidon uniqueness separates the two sides of the cut. A positive lag below M sees at
most one pair on each side. When 2d = M the two orientations are both counted.
-/
lemma side_hit {A : Finset ℕ} (d : ℕ) (dp : 0 < d)
    (sid : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a+e = b+c → a=b ∨ a=c) :
    let h := if ∃ x ∈ A, x+d ∈ A then (1:ℝ) else 0
    (∑ x ∈ A, if ∃ y ∈ A, y+d=x then (1:ℝ) else 0) = h ∧
    (∑ x ∈ A, if x+d ∈ A then (1:ℝ) else 0) = h := by
  intro h
  have unique (x : ℕ) (hx : x ∈ A) (hxd : x+d ∈ A)
      (y : ℕ) (hy : y ∈ A) (hyd : y+d ∈ A) : x=y := by
    rcases sid x hx y hy (x+d) hxd (y+d) hyd (by omega) with e|e <;> omega
  by_cases hit : ∃ x ∈ A, x+d ∈ A
  · obtain ⟨z,hz,hzd⟩ := hit
    have e : h = 1 := if_pos ⟨z,hz,hzd⟩
    rw [e]
    constructor
    · rw [sum_eq_single_of_mem (z+d) hzd]
      · exact if_pos ⟨z,hz,rfl⟩
      · intro x hx hne
        apply if_neg
        rintro ⟨y,hy,rfl⟩
        exact hne (by rw [unique y hy hx z hz hzd])
    · rw [sum_eq_single_of_mem z hz]
      · exact if_pos hzd
      · exact fun x hx hne => if_neg fun hxd => hne (unique x hx hxd z hz hzd)
  · rw [show h = 0 from if_neg hit]
    constructor
    · refine sum_eq_zero fun x hx => if_neg ?_
      rintro ⟨y,hy,rfl⟩
      exact hit ⟨y,hy,hx⟩
    · exact sum_eq_zero fun x hx => if_neg fun hxd => hit ⟨x,hx,hxd⟩

lemma across_cut {M u d x y : ℕ} [NeZero M] (hd : d < M)
    (lx : u ≤ x) (ly : u ≤ y) (hx : x-u < M) (hy : y-u < M) :
    (((y-u:ℕ):ZMod M) = ((x-u:ℕ):ZMod M) - d) ↔ y+d=x ∨ x+(M-d)=y := by
  rw [eq_sub_iff_add_eq,← Nat.cast_add]
  by_cases q : y-u+d < M
  · have eq : (((y-u+d:ℕ):ZMod M) = ((x-u:ℕ):ZMod M)) ↔ y-u+d=x-u := by
      refine ⟨fun h => ?_,fun h => by rw [h]⟩
      have e := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt q,ZMod.val_natCast_of_lt hx] at e
    rw [eq]
    omega
  · have eq : (((y-u+d:ℕ):ZMod M) = ((x-u:ℕ):ZMod M)) ↔ y-u+d-M=x-u := by
      rw [show y-u+d=(y-u+d-M)+M by omega,Nat.cast_add,ZMod.natCast_self,add_zero,
        Nat.add_sub_cancel]
      refine ⟨fun h => ?_,fun h => by rw [h]⟩
      have e := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (by omega : y-u+d-M<M),ZMod.val_natCast_of_lt hx] at e
    rw [eq]
    omega

lemma split_correlation {A : Finset ℕ} {M u : ℕ} [NeZero M]
    (lo : ∀ x ∈ A, u ≤ x) (hi : ∀ x ∈ A, x-u < M)
    (sid : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a+e = b+c → a=b ∨ a=c)
    (d : ℕ) (dp : 0 < d) (dm : d < M) :
    let B := A.image fun x => ((x-u:ℕ) : ZMod M)
    let f := fun x : ZMod M => if x ∈ B then (1:ℝ) else 0
    let H := fun j : ℕ => if ∃ x ∈ A, x+j ∈ A then (1:ℝ) else 0
    ∑ z, f z*f (z-d) = H d + H (M-d) := by
  intro B f H
  let b := fun x : ℕ => ((x-u:ℕ):ZMod M)
  have inj : Set.InjOn b A := by
    intro x hx y hy e
    have h := congrArg ZMod.val e
    unfold b at h
    rw [ZMod.val_natCast_of_lt (hi x hx),ZMod.val_natCast_of_lt (hi y hy)] at h
    have := lo x hx
    have := lo y hy
    omega
  have h' (z : ZMod M) : f z*f (z-d) = if z ∈ B then f (z-d) else 0 := by
    by_cases h : z ∈ B <;> simp [f,h]
  simp_rw [h']
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold B
  rw [sum_image inj]
  have e : H d = ∑ x ∈ A, if ∃ y ∈ A, y+d=x then (1:ℝ) else 0 :=
    (side_hit d dp sid).1.symm
  have e' : H (M-d) = ∑ x ∈ A, if x+(M-d) ∈ A then (1:ℝ) else 0 :=
    (side_hit (M-d) (by omega) sid).2.symm
  rw [e,e',← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have pair : b x - d ∈ B ↔ (∃ y ∈ A, y+d=x) ∨ x+(M-d) ∈ A := by
    constructor
    · intro h
      obtain ⟨y,hy,ey⟩ := mem_image.mp h
      rcases (across_cut dm (lo x hx) (lo y hy) (hi x hx) (hi y hy)).mp ey with h|h
      · exact Or.inl ⟨y,hy,h⟩
      · exact Or.inr (h.symm ▸ hy)
    · rintro (⟨y,hy,ey⟩|h)
      · exact mem_image.mpr ⟨y,hy,
          (across_cut dm (lo x hx) (lo y hy) (hi x hx) (hi y hy)).mpr (Or.inl ey)⟩
      · exact mem_image.mpr ⟨_,h,
          (across_cut dm (lo x hx) (lo _ h) (hi x hx) (hi _ h)).mpr (Or.inr rfl)⟩
  change (if b x - d ∈ B then (1:ℝ) else 0) = _
  by_cases p : ∃ y ∈ A, y+d=x
  · have n : x+(M-d) ∉ A := by
      obtain ⟨y,hy,e⟩ := p
      intro h
      have := lo y hy
      have := hi _ h
      omega
    rw [if_pos (pair.mpr (Or.inl p)),if_pos p,if_neg n,add_zero]
  · simp only [pair,p,false_or,if_false,zero_add]

/-
The starting energy is exactly k²+2U. Keeping U retains the saving from every missing short
difference.
-/
lemma short_exact {A : Finset ℕ} {k u M : ℕ} [NeZero M]
    (kp : 0 < k) (hk : A.card = k)
    (lo : ∀ a ∈ A, u ≤ a) (hi : ∀ a ∈ A, a-u+k ≤ M)
    (sid : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+d = b+c → a=b ∨ a=c) :
    let B := A.image fun a => ((a-u:ℕ) : ZMod M)
    let f := fun x : ZMod M => if x ∈ B then (1:ℝ) else 0
    let U := ∑ d ∈ range k, if ∃ x ∈ A, x+(d+1) ∈ A then ((k-(d+1):ℕ):ℝ) else 0
    (∑ x, (∑ i ∈ range k, f (x-i))^2) = (k:ℝ)^2+2*U ∧ k^2 ≤ 2*M := by
  intro B f U
  obtain ⟨x,hx⟩ := card_pos.mp (hk.symm ▸ kp : 0 < A.card)
  have km : k ≤ M := by have := hi x hx; omega
  have lt (y : ℕ) (hy : y ∈ A) : y-u < M := by have := hi y hy; omega
  have card : B.card = k := by
    rw [← hk]
    apply card_image_of_injOn
    intro x hx y hy he
    have e := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (lt x hx),ZMod.val_natCast_of_lt (lt y hy)] at e
    have := lo x hx
    have := lo y hy
    omega
  let c (d : ℕ) := ∑ x, f x * f (x-d)
  let W (d : ℕ) := ((k-(d+1):ℕ):ℝ)
  have tot : ∑ x, f x = k := by simp [f,card]
  have diag : c 0 = k := by
    have h (x : ZMod M) : f x * f x = f x := by unfold f; split <;> simp
    simpa only [c,Nat.cast_zero,sub_zero,h] using tot
  have ws : ∑ d ∈ range k, W d * c (d+1) = U := by
    refine sum_congr rfl fun d hd => ?_
    by_cases e : d+1 < k
    · have h := split_correlation lo lt sid (d+1) (by omega) (by omega)
      have hn : ¬ ∃ y ∈ A, y+(M-(d+1)) ∈ A := by
        rintro ⟨y,hy,hz⟩
        have := lo y hy
        have := hi _ hz
        omega
      dsimp only at h
      rw [if_neg hn,add_zero] at h
      change c (d+1) = _ at h
      rw [h]
      split <;> simp [W]
    · simp [W,show k-(d+1)=0 by omega]
  have en := energy_triangle f k
  change _ = (k:ℝ)^2+(c 0-1)*k+2*∑ d ∈ range k, W d*(c (d+1)-1) at en
  rw [diag] at en
  simp_rw [mul_sub,mul_one] at en
  rw [sum_sub_distrib,ws] at en
  have h' := tri_weight k
  change 2*∑ d ∈ range k, W d = _ at h'
  constructor
  · linarith only [en,h']
  · apply padded_length f k kp tot
    have h : U ≤ ∑ d ∈ range k, W d := by
      refine sum_le_sum fun d _ => ?_
      split
      · exact le_rfl
      · exact Nat.cast_nonneg _
    linarith only [en,h,h']

lemma ranked_embed {A : Finset ℕ} {k u M : ℕ} [NeZero k] [NeZero M]
    (a : ZMod k → ℕ) (hk : A.card = k)
    (lo : ∀ x ∈ A, u ≤ x) (hi : ∀ x ∈ A, x - u + k ≤ M)
    (am : ∀ i, a i ∈ A) (ao : ∀ i j, a i < a j ↔ i.val < j.val) :
    let B := A.image fun x => ((x-u:ℕ) : ZMod M)
    let b := fun i => ((a i-u:ℕ) : ZMod M)
    Function.Injective b ∧ (∀ i j, (b i).val < (b j).val ↔ i.val < j.val) ∧
      univ.image b = B ∧ ∀ i j, ((b j).val:ℝ)-(b i).val = (a j:ℝ)-a i := by
  intro B b
  have kp := Nat.pos_of_ne_zero (NeZero.ne k)
  have val (i : ZMod k) : (b i).val = a i-u := by
    exact ZMod.val_natCast_of_lt (by have := hi _ (am i); omega)
  have ord (i j : ZMod k) : (b i).val < (b j).val ↔ i.val < j.val := by
    rw [val,val,← ao]
    have := lo _ (am i)
    have := lo _ (am j)
    omega
  have inj : Function.Injective b := by
    intro i j eq
    apply ZMod.val_injective
    apply le_antisymm <;> apply le_of_not_gt
    · rw [← ord,eq]
      exact lt_irrefl _
    · rw [← ord,eq]
      exact lt_irrefl _
  refine ⟨inj,ord,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨a i,am i,rfl⟩
    · rw [card_image_of_injective _ inj,card_univ,ZMod.card,← hk]
      exact card_image_le
  · intro i j
    rw [val,val,Nat.cast_sub (lo _ (am j)),Nat.cast_sub (lo _ (am i))]
    ring

/-
Return from circular coordinates to the original ordered marks. This discards all crossing
costs of chords that pass the cut.
-/
lemma unroll_ranks {k : ℕ} [NeZero k] (r t : ℕ) (a : Fin k → ℕ) :
    let p := fun i : ZMod k => (⟨i.val,i.val_lt⟩ : Fin k)
    let g := fun i => a (p i)
    let W := fun s : ℕ => fun i : ZMod k =>
      let j := i + s
      let d := (g j:ℝ) - g i
      if i.val < j.val ∧ r ≤ 2*s ∧ s ≤ 2*r then
        if s ≤ r then max (d-t) 0 else max (t-d) 0
      else 0
    let X := fun i j : Fin k =>
      let s := j.val-i.val
      let d := (a j:ℝ) - a i
      if i < j ∧ r ≤ 2*s ∧ s ≤ 2*r then
        if s ≤ r then max (d-t) 0 else max (t-d) 0
      else 0
    (∑ j ∈ range (k-1), ∑ i, W (j+1) i) = ∑ i, ∑ j, X i j := by
  intro p g W X
  have reindex (f : Fin k → ℝ) : ∑ i, f (p i) = ∑ j, f j := by
    refine sum_bij (fun i _ => p i) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · exact fun i _ j _ e => ZMod.val_injective k (congrArg Fin.val e)
    · intro j _
      exact ⟨(j.val:ZMod k),mem_univ _,Fin.ext (ZMod.val_natCast_of_lt j.isLt)⟩
  have e (i : ZMod k) (s : ℕ) (hs : s ∈ range k) :
      W s i = X (p i) (p (i+s)) := by
    have sk := mem_range.mp hs
    by_cases h : i.val < (i+s).val
    · have sum := ZMod.val_add i (s:ZMod k)
      rw [ZMod.val_natCast_of_lt sk] at sum
      have v : (i+s).val-i.val = s := by
        by_cases l : i.val+s < k
        · rw [Nat.mod_eq_of_lt l] at sum
          omega
        · have := i.val_lt
          rw [Nat.mod_eq_sub_mod (le_of_not_gt l),
            Nat.mod_eq_of_lt (by omega : i.val+s-k<k)] at sum
          omega
      simp only [W,X,g,p,Fin.mk_lt_mk,v]
    · have h' : ¬p i < p (i+s) := h
      simp [W,X,h,h']
  have row (i : ZMod k) :
      ∑ s ∈ range (k-1), W (s+1) i = ∑ j, X (p i) j := by
    rw [← reindex (X (p i)),← circle_index (fun j => X (p i) (p j)) i,
      ← sum_congr rfl (e i)]
    have h := sum_range_succ' (fun s => W s i) (k-1)
    have kp := Nat.pos_of_ne_zero (NeZero.ne k)
    rw [show k-1+1=k by omega,show W 0 i=0 by simp [W],add_zero] at h
    exact h.symm
  rw [sum_comm]
  simp_rw [row]
  exact reindex (fun i => ∑ j, X i j)

lemma ordinary_tents {A : Finset ℕ} {k M u : ℕ} [NeZero M]
    (lo : ∀ x ∈ A, u ≤ x) (hi : ∀ x ∈ A, x-u < M)
    (sid : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+d=b+c → a=b ∨ a=c)
    (n : ℕ) (ht : k*2^n < M) :
    let B := A.image fun x => ((x-u:ℕ) : ZMod M)
    let f := fun x : ZMod M => if x ∈ B then (1:ℝ) else 0
    let c := fun d : ℕ => ∑ x, f x*f (x-d)
    let Z := fun i : ℕ =>
      let t := k*2^i
      let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
      max (∑ j ∈ range (2*t), T (j+1)*(c (j+1)-1)) 0 / t
    let D := fun d : ℕ => if ∃ x ∈ A, x+d ∈ A then (1:ℝ) else 0
    let Y := fun i : ℕ =>
      let t := k*2^i
      let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
      max (∑ j ∈ range (2*t), T (j+1)*(D (j+1)+D (M-(j+1))-1)) 0 / t
    ∑ i ∈ range n, Z i = ∑ i ∈ range n, Y i := by
  intro B f c Z D Y
  refine sum_congr rfl fun i h => ?_
  let t := k*2^i
  have pow : 2^(i+1) ≤ (2:ℕ)^n := pow_le_pow_right₀ (by decide) (mem_range.mp h)
  have small : 2*t < M := by
    rw [show 2*t=k*2^(i+1) by unfold t; ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left k pow) ht
  have eq (j : ℕ) (hj : j ∈ range (2*t)) :
      c (j+1) = D (j+1)+D (M-(j+1)) :=
    split_correlation lo hi sid (j+1) (by omega) (by have := mem_range.mp hj; omega)
  unfold Z Y
  dsimp only
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [eq j hj]

lemma short_scales {k r M : ℕ} (h : 5 ≤ k) (hr : r^2 ≤ k)
    (hM : k^2 ≤ 2*M) : k*r < M := by
  have e : 2*r < k := by nlinarith
  nlinarith

/-
Compare the rank lower bound at t = kr with the accumulated upper bound from width k.
-/
lemma cyclic_obstruction {A : Finset ℕ} {k u M : ℕ} [NeZero k] [NeZero M]
    (a : ZMod k → ℕ) (hk : A.card = k)
    (lo : ∀ x ∈ A, u ≤ x) (hi : ∀ x ∈ A, x - u + k ≤ M)
    (sid : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+d = b+c → a=b ∨ a=c)
    (am : ∀ i, a i ∈ A) (ao : ∀ i j, a i < a j ↔ i.val < j.val)
    (n : ℕ) (hr : 2^n < k) :
    let B := A.image fun x => ((x-u:ℕ) : ZMod M)
    let f := fun x : ZMod M => if x ∈ B then (1:ℝ) else 0
    let c := fun d : ℕ => ∑ x, f x*f (x-d)
    let Y := fun i : ℕ =>
      let t := k*2^i
      let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
      max (∑ j ∈ range (2*t), T (j+1)*(c (j+1)-1)) 0 / t
    let r := 2^n
    let t := k*r
    let U := ∑ d ∈ range k, if ∃ x ∈ A, x+(d+1) ∈ A then ((k-(d+1):ℕ):ℝ) else 0
    let X := fun s : ℕ => fun i : ZMod k =>
      let j := i + s
      let d := (a j:ℝ) - a i
      if i.val < j.val ∧ r ≤ 2*s ∧ s ≤ 2*r then
        if s ≤ r then max (d-t) 0 else max (t-d) 0
      else 0
    (r:ℝ)*(r+1)*((k:ℝ)^2-M) ≤
      2*r*U - 2*(∑ j ∈ range (k-1), ∑ i, X (j+1) i) + t*∑ i ∈ range n, Y i := by
  intro B f c Y r t U X
  have kp := Nat.pos_of_ne_zero (NeZero.ne k)
  let b := fun i => ((a i-u:ℕ) : ZMod M)
  obtain ⟨inj,ord,eq,sub⟩ := ranked_embed a hk lo hi am ao
  change univ.image b = B at eq
  change ∀ i j, ((b j).val:ℝ)-(b i).val = (a j:ℝ)-a i at sub
  have low := rank_lower b inj ord r t hr
  rw [eq] at low
  dsimp only at low
  simp only [sub] at low
  let E := ∑ x, (∑ d ∈ range t, f (x-d))^2
  change (k:ℝ)*t + 2*r*(k:ℝ)*t - (r:ℝ)*(r+1)*M +
      2*(∑ j ∈ range (k-1), ∑ i, X (j+1) i) ≤ E at low
  have up := tent_upper f n kp U ((short_exact kp hk lo hi sid).1.le)
  change E ≤ 2*r*U+(t:ℝ)^2+t*∑ i ∈ range n, Y i at up
  have q : (t:ℝ) = (k:ℝ)*r := Nat.cast_mul _ _
  rw [q] at up low ⊢
  linarith only [up,low]

/-
Finite inequality for every dyadic r with r² ≤ k. The entire proof of this inequality is
independent of the two asymptotic hypotheses.
-/
lemma local_obstruction {A : Finset ℕ} {k u M : ℕ}
    (a : Fin k → ℕ) (hk : A.card = k) (kg : 5 ≤ k)
    (lo : ∀ x ∈ A, u ≤ x) (hi : ∀ x ∈ A, x - u + k ≤ M)
    (sid : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+d = b+c → a=b ∨ a=c)
    (am : ∀ i, a i ∈ A) (ao : StrictMono a)
    (n : ℕ) (hr : (2^n)^2 ≤ k) :
    let r := 2^n
    let t := k*r
    let U := ∑ d ∈ range k, if ∃ x ∈ A, x+(d+1) ∈ A then ((k-(d+1):ℕ):ℝ) else 0
    let X := fun i j : Fin k =>
      let s := j.val-i.val
      let d := (a j:ℝ) - a i
      if i < j ∧ r ≤ 2*s ∧ s ≤ 2*r then
        if s ≤ r then max (d-t) 0 else max (t-d) 0
      else 0
    let D := fun d : ℕ => if ∃ x ∈ A, x+d ∈ A then (1:ℝ) else 0
    let Y := fun i : ℕ =>
      let t := k*2^i
      let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
      max (∑ j ∈ range (2*t), T (j+1)*(D (j+1)+D (M-(j+1))-1)) 0 / t
    (r:ℝ)*(r+1)*((k:ℝ)^2-M) ≤
      2*r*U - 2*(∑ i, ∑ j, X i j) + (k:ℝ)*r*∑ i ∈ range n, Y i := by
  intro r t U X D Y
  have kp : 0 < k := by omega
  have : NeZero k := ⟨kp.ne'⟩
  obtain ⟨x,hx⟩ := card_pos.mp (hk.symm ▸ kp : 0 < A.card)
  have : NeZero M := ⟨by have := hi x hx; omega⟩
  let p := fun i : ZMod k => (⟨i.val,i.val_lt⟩ : Fin k)
  let g := fun i => a (p i)
  have gm (i) : g i ∈ A := am _
  have go (i j) : g i < g j ↔ i.val < j.val := ao.lt_iff_lt
  have bounds := (short_exact kp hk lo hi sid).2
  have ht : k*2^n < M := short_scales kg hr bounds
  have lt (y : ℕ) (hy : y ∈ A) : y-u < M := by have := hi y hy; omega
  have h := cyclic_obstruction g hk lo hi sid gm go n (by nlinarith)
  have sides := ordinary_tents lo lt sid n ht
  have rows := unroll_ranks r t a
  dsimp only at h sides rows
  rw [sides] at h
  rw [← show ((k*r:ℕ):ℝ) = (k:ℝ)*r from Nat.cast_mul _ _]
  change _ = ∑ i, ∑ j, X i j at rows
  rw [← rows]
  exact h

/-
Apply both estimates at half the requested exponent to absorb the two errors and the padding.
-/
open Filter

lemma growth_cutoff {η : ℝ} (p : 0 < η) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 5 ≤ k ∧ 3 ≤ (k:ℝ)^(η/2) := by
  have cast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := ((tendsto_rpow_atTop (half_pos p)).comp cast).eventually_ge_atTop 3
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 5,he] with k hk h
  exact ⟨hk,h⟩

lemma squeeze_bound {M k r b U X Y : ℝ} (kp : 0 < k) (rp : 0 < r) (bg : 3 ≤ b)
    (low : r*(r+1)*(k^2-M) ≤ 2*r*U - 2*X + (k*r)*Y)
    (hx : 2*r*U-2*X ≤ b*k*r^2)
    (hy : Y ≤ b*r) :
    k^2-k*b^2 ≤ M-k := by
  have h : k^2-M ≤ 2*b*k := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < r*(r+1))
    linarith only [low,hx,mul_le_mul_of_nonneg_left hy (show 0 ≤ k*r by positivity),
      show 0 ≤ b*k*r by positivity]
  have v : 2*b+1 ≤ b^2 := by nlinarith
  linarith only [h,mul_le_mul_of_nonneg_right v kp.le]

lemma power_sq {η k : ℝ} (p : 0 < k) :
    k^(1+η) = k*(k^(η/2))^2 := by
  rw [Real.rpow_add p,Real.rpow_one,← Real.rpow_two,← Real.rpow_mul p.le]
  ring_nf

lemma sid_pair {A : Finset ℕ} (h : IsSidon (A : Set ℕ)) :
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+d = b+c → a=b ∨ a=c := by
  intro a ha b hb c hc d hd eq
  rcases lt_trichotomy a b with ab|ab|ab
  · exact Or.inr (Finset.IsSidon.eq_of_tsub h hb ha hd hc ab (by omega) (by omega)).2
  · exact Or.inl ab
  · exact Or.inr (Finset.IsSidon.eq_of_tsub h ha hb hc hd ab (by omega) (by omega)).1

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1.H2 := by
  intro h1 h2 η p _
  obtain ⟨K₀,h₀⟩ := growth_cutoff p
  obtain ⟨K₁,h₁⟩ := h1 (η/2) (half_pos p)
  obtain ⟨K₂,h₂⟩ := h2 (η/2) (half_pos p)
  refine ⟨max K₀ (max K₁ K₂),?_⟩
  intro A sid big
  let k := A.card
  have hk : A.card = k := rfl
  obtain ⟨k0,k1,k2⟩ : K₀ ≤ k ∧ K₁ ≤ k ∧ K₂ ≤ k := by omega
  obtain ⟨kbig,bg⟩ := h₀ k k0
  have kp : 0 < k := by omega
  have pk : 0 < (k:ℝ) := by positivity
  have ne : A.Nonempty := card_pos.mp kp
  let u := A.min' ne
  let v := A.max' ne
  have hu : u ∈ A := A.min'_mem ne
  have hv : v ∈ A := A.max'_mem ne
  have lo (x) (hx : x ∈ A) : u ≤ x := A.min'_le _ hx
  have hi (x) (hx : x ∈ A) : x ≤ v := A.le_max' _ hx
  have uv := lo v hv
  let M := v-u+k
  have mp : (M:ℝ)-k = (v:ℝ)-u := by
    unfold M
    rw [Nat.cast_add,Nat.cast_sub uv]
    ring
  refine ⟨u,hu,v,hv,?_⟩
  rw [hk,power_sq pk,← mp]
  by_cases mk : M ≤ k^2
  · have hh : ∀ x ∈ A, ∀ y ∈ A, y-x+k ≤ k^2 := by
      intro x hx y hy
      have := hi y hy
      have := lo x hx
      unfold M at mk
      omega
    have hh' (x) (hx : x ∈ A) : x-u+k ≤ M := by
      unfold M
      have := hi x hx
      omega
    let a := A.orderEmbOfFin hk
    have am : ∀ i, a i ∈ A := A.orderEmbOfFin_mem hk
    have ao : StrictMono a := a.strictMono
    obtain ⟨n,r1,r2,hx⟩ := h₁ k k1 A hk sid hh a am ao
    have hy := h₂ k M k2 mk A hk sid u hu v hv
      (fun x h => ⟨lo x h,hi x h⟩) rfl n r1 r2
    have low := local_obstruction a hk kbig lo hh' (sid_pair sid) am ao n r2
    dsimp only at low
    exact squeeze_bound pk (by positivity) bg low hx hy
  · have km : (k:ℝ)^2 ≤ M := by exact_mod_cast (le_of_not_ge mk)
    have bb : 1 ≤ ((k:ℝ)^(η/2))^2 := by nlinarith
    linarith only [km,mul_le_mul_of_nonneg_left bb pk.le]

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R2
