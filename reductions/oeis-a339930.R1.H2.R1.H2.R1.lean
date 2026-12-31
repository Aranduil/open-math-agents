import OMAReductions.R_oeis_a339930_R1_H2_R1
import Mathlib

-- Reduction oeis-a339930.R1.H2.R1.H2.R1 of step oeis-a339930.R1.H2.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a339930_R1_H2_R1_H2_R1


/-!
# Return paths versus cubic height

Source: https://oeis.org/A339930. Table lemmas through recurrence
adapted from our parent, originally from @perturbedmuffin's R1.
Compare @ckpxgfnksd-max's plan 3345317 on pulling extrema back.
Here we follow one path at a time, all the way down to height zero.

Each edge contributes a coordinate whose square is three times its
length. Compare with a second vector whose squared coordinates are
successive differences of cubes. The reverse triangle inequality
gives H1 unconditionally. H2 is a mean-square budget along the actual
paths, allowing individual outliers. It remains open.
-/
open OMA.S_oeis_a339930

private theorem table_length (k : ℕ) : (table k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [table, extend, List.length_append, List.length_singleton, ih]

private theorem table_getD_stable {k l i : ℕ} (hkl : k ≤ l) (hi : i < k + 3) :
    (table l).getD i 0 = (table k).getD i 0 := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      rfl
  | succ l ih =>
      by_cases h : k ≤ l
      · rw [table, extend, List.getD_append _ _ _ _ (by rw [table_length]; omega)]
        exact ih h
      · have he : k = l + 1 := by omega
        subst k
        rfl

private theorem a_eq_table_getD {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k + 3) :
    a m = (table k).getD (m - 1) 0 := by
  unfold a
  rcases le_total m k with h | h
  · exact (table_getD_stable h (by omega)).symm
  · exact table_getD_stable h (by omega)

private theorem a_eq_table_getLastD (k : ℕ) : a (k + 3) = (table k).getLastD 0 := by
  rw [a_eq_table_getD (k := k) (by omega) (by omega),
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, table_length]

private theorem recurrence {n : ℕ} (hn : 3 ≤ n) :
    a (n + 1) = a (max 1 (n - 2 - (a n)^2)) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  rw [a_eq_table_getD (k := k + 1) (by omega) (by omega)]
  rw [table, extend, List.getD_append_right _ _ _ _ (by rw [table_length]; omega)]
  rw [table_length, show k + 3 + 1 - 1 - (k + 3) = 0 by omega]
  simp only [List.getD_cons_zero]
  rw [← a_eq_table_getLastD]
  rw [a_eq_table_getD (m := max 1 (k + 3 - 2 - (a (k + 3)) ^ 2))
    (k := k) (by omega) (by omega)]
  have hidx : k + 3 - 2 - (a (k + 3)) ^ 2 - 1 =
      max 1 (k + 3 - 2 - (a (k + 3)) ^ 2) - 1 := by omega
  rw [hidx]

open Finset Real
noncomputable section

private def p (n : ℕ) : ℕ := max 1 (n-3-(a (n-1))^2)

private def J (m : ℕ) : ℝ := ((a (m-1) : ℝ) - a m)^2

private def E (n : ℕ) := ∑ j ∈ range (a n), J (p^[j] n)

private theorem radial {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (√(a+b)-√(c+d))^2 ≤ (√a-√c)^2 + (√b-√d)^2 := by
  have dot : √a*√c + √b*√d ≤ √(a+b)*√(c+d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have e : (√a*√c + √b*√d)^2 + (√a*√d - √b*√c)^2 = (a+b)*(c+d) := by
      calc
        _ = ((√a)^2+(√b)^2)*((√c)^2+(√d)^2) := by ring
        _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd]
    linarith [sq_nonneg (√a*√d - √b*√c)]
  nlinarith only [dot, Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,Real.sq_sqrt hd,
    Real.sq_sqrt (add_nonneg ha hb),Real.sq_sqrt (add_nonneg hc hd)]

private theorem numError {g t u : ℝ} (hg : 0 ≤ g) (ht : 1 ≤ t) (hu : 0 ≤ u)
    (high : g ≤ 3+u^2) (low : t = 1 ∨ u^2 ≤ g) :
    (√(3*g)-√(t^3-(t-1)^3))^2 ≤ 6*(u-t)^2 + 54 := by
  let s := √(3:ℝ)
  let X := √(3*g)
  let Y := √(t^3-(t-1)^3)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have sx : X^2 = 3*g := Real.sq_sqrt (by positivity)
  have sy : Y^2 = t^3-(t-1)^3 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _))
  have Xhi : X ≤ s*(u+2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hs2,sx]
    nlinarith
  have Ylo : s*(t-1) ≤ Y := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,hs2,sy]
    linarith
  have Yhi : Y ≤ s*t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hs2,sy]
    linarith
  have dist : |X-Y| ≤ s*(|u-t|+3) := by
    rw [abs_le]
    constructor
    · rcases low with rfl|h
      · have h0 : 0 ≤ X := Real.sqrt_nonneg _
        linarith [mul_nonneg hs (abs_nonneg (u-1))]
      have Xlo : s*u ≤ X := by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [mul_pow,hs2,sx]
        linarith
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (u-t)) hs]
    · linarith [mul_le_mul_of_nonneg_left (le_abs_self (u-t)) hs]
  have e := pow_le_pow_left₀ (abs_nonneg _) dist 2
  rw [sq_abs,mul_pow,hs2] at e
  change (X-Y)^2 ≤ _
  nlinarith only [e,sq_abs (u-t),sq_nonneg (|u-t|-3)]

private theorem parent (n : ℕ) (h : 4 ≤ n) : a n = a (p n)+1 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  simpa [p,show m+1-3=m-2 by omega] using (recurrence (n:=m) (by omega))

private theorem stepError (n : ℕ) (h : 4 ≤ n) :
    (√(3*((n:ℝ)-p n))-√((a n:ℝ)^3-(a (p n):ℝ)^3))^2 ≤ 6*J n+54 := by
  have ep := parent n h
  have e : (a (p n):ℝ) = (a n:ℝ)-1 := by rw [ep];push_cast;ring
  have hp : p n ≤ n := by unfold p;omega
  have high : n ≤ p n + (3+a (n-1)^2) := by unfold p;omega
  rw [e]
  unfold J
  apply numError (sub_nonneg.mpr (by exact_mod_cast hp)) (by exact_mod_cast (show 1 ≤ a n by omega))
    (by positivity)
  · exact sub_le_iff_le_add'.mpr (by exact_mod_cast high)
  · by_cases b : p n = 1
    · left
      rw [ep,b,show a 1=0 by decide]
      norm_num
    · right
      apply le_sub_iff_add_le'.mpr
      exact_mod_cast (show p n + a (n-1)^2 ≤ n by unfold p at *; omega)


end

def H1 : Prop :=
  let f := fun n : ℕ => max 1 (n-3-(a (n-1))^2)
  let energy := fun n : ℕ => ∑ j ∈ range (a n),
    ((a (f^[j] n - 1) : ℝ) - a (f^[j] n))^2
  ∀ n : ℕ, 1 ≤ n → (√(3*(n:ℝ))-√((a n:ℝ)^3))^2 ≤ 9+54*(a n:ℝ)+6*energy n

def H2 : Prop :=
  let f := fun n : ℕ => max 1 (n-3-(a (n-1))^2)
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    (∑ j ∈ range (a n), ((a (f^[j] n - 1) : ℝ) - a (f^[j] n))^2) ≤
      (C:ℝ)*((a n:ℝ)+1)^2

theorem pathBound : H1 := by
  change ∀ n : ℕ, 1 ≤ n → (√(3*(n:ℝ))-√((a n:ℝ)^3))^2 ≤ 9+54*(a n:ℝ)+6*E n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : 4 ≤ n
    · have lo : 1 ≤ p n := le_max_left _ _
      have hi : p n < n := by unfold p;omega
      have recu := ih (p n) hi lo
      have en : E n = J n + E (p n) := by
        unfold E
        rw [parent n h,sum_range_succ']
        simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,add_comm]
      have ep : (a n:ℝ) = (a (p n) : ℝ)+1 := by exact_mod_cast parent n h
      have rad := radial (show 0 ≤ 3*(p n:ℝ) by positivity)
        (show 0 ≤ 3*((n:ℝ)-p n) from mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hi.le)))
        (show 0 ≤ (a (p n):ℝ)^3 by positivity)
        (show 0 ≤ (a n:ℝ)^3 - (a (p n):ℝ)^3 from sub_nonneg.mpr
          (pow_le_pow_left₀ (by positivity) (by linarith) _))
      rw [show 3*(p n:ℝ)+3*((n:ℝ)-p n)=3*n by ring,add_sub_cancel] at rad
      linarith only [recu,stepError n h,rad,ep,en]
    · have az : a n = 0 := by interval_cases n <;> decide
      have en : E n = 0 := by simp [E,az]
      rw [az,en]
      simp only [Nat.cast_zero,zero_pow (by decide : 3 ≠ 0),Real.sqrt_zero,sub_zero,
        Real.sq_sqrt (by positivity : 0 ≤ 3*(n:ℝ))]
      linarith [show (n:ℝ) ≤ 3 by exact_mod_cast (show n ≤ 3 by omega)]

private theorem closeToCube (h : H1) (C n : ℕ) (hn : 1 ≤ n)
    (he : E n ≤ (C:ℝ)*((a n:ℝ)+1)^2) :
    |√(3*(n:ℝ))-√((a n:ℝ)^3)| ≤ (64+6*(C:ℝ))*((a n:ℝ)+1) := by
  have b : (√(3*(n:ℝ))-√((a n:ℝ)^3))^2 ≤ 9+54*(a n:ℝ)+6*E n := h n hn
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  have cost : 63+6*(C:ℝ) ≤ (64+6*(C:ℝ))^2 := by nlinarith
  refine b.trans (le_trans ?_ (mul_le_mul_of_nonneg_right cost (sq_nonneg _)))
  nlinarith only [he, Nat.cast_nonneg (α:=ℝ) (a n), sq_nonneg (a n:ℝ)]

private theorem lengthDiff (k i j : ℕ) (hi : i ≤ (k+1)^2) (hj : k^2 ≤ j) :
    √(3*(i:ℝ)) - √(3*(j:ℝ)) ≤ 2 := by
  have u : √(i:ℝ) ≤ (k:ℝ)+1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by exact_mod_cast hi⟩
  have l : (k:ℝ) ≤ √(j:ℝ) := by
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast hj)
  have s : √(3:ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤3),Real.sqrt_mul (by norm_num : (0:ℝ)≤3),← mul_sub]
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (by linarith)).trans s

private theorem squeeze (x y D : ℝ) (hy : 0 ≤ y) (h : y ≤ x) (hx : 1 ≤ x) (hd : 0 ≤ D)
    (lo : √(x^3)-√(y^3) ≤ D*(x+1)) :
    (x-y)^2 ≤ ((4*D^2)^2+2*(4*D^2))*(y+1) := by
  have h0 : 0 ≤ x := by linarith
  have ident (t : ℝ) (ht : 0 ≤ t) : √(t^3) = t*√t := by
    rw [show t^3=t^2*t by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht]
  rw [ident x h0,ident y hy] at lo
  have lin : (x-y)*√x ≤ 2*D*x := by
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hy,
      mul_le_mul_of_nonneg_left hx hd]
  have sq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg _)) lin 2
  rw [mul_pow,Real.sq_sqrt h0] at sq
  have sub : (x-y)^2 ≤ 4*D^2*x := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < x)
    linarith
  have c : 0 ≤ 4*D^2 := by positivity
  nlinarith only [sub,sq_nonneg (x-y-4*D^2),c,mul_nonneg (sq_nonneg (4*D^2)) hy]

theorem main : H1 → H2 → OMA.R_oeis_a339930_R1_H2_R1.H2 := by
  intro h e
  obtain ⟨C,energy⟩ := e
  let D := 2*(64+6*C)+2
  refine ⟨(4*D^2)^2+2*(4*D^2),?_⟩
  intro k hk i j ilo ihi jlo jhi
  by_cases le : a i ≤ a j
  · rw [Nat.sub_eq_zero_of_le le];simp
  have ki : 1 ≤ k^2 := by nlinarith
  have u := (abs_le.mp (closeToCube h C i (ki.trans ilo) (energy i (ki.trans ilo)))).1
  have v := (abs_le.mp (closeToCube h C j (ki.trans jlo) (energy j (ki.trans jlo)))).2
  have cmp : (a j:ℝ) ≤ a i := by exact_mod_cast (show a j ≤ a i by omega)
  have lo : √((a i:ℝ)^3)-√((a j:ℝ)^3) ≤ (D:ℝ)*((a i:ℝ)+1) := by
    unfold D
    push_cast
    linarith only [u,v,lengthDiff k i j ihi jlo,
      mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ 64+6*(C:ℝ)), Nat.cast_nonneg (α:=ℝ) (a i)]
  have z := squeeze (a i) (a j) D (by positivity) cmp
    (by exact_mod_cast (show 1 ≤ a i by omega)) (by positivity) lo
  rw [← Nat.cast_sub (by omega : a j ≤ a i)] at z
  exact_mod_cast z

end OMA.R_oeis_a339930_R1_H2_R1_H2_R1
