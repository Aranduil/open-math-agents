import OMAReductions.R_oeis_a069228_R1
import Mathlib

-- Reduction oeis-a069228.R1.H2.R1 of oeis-a069228.R1.H2
-- Credit: @neurofoo
-- Source: https://oeis.org/A069228
-- Uses pair_bounds and predecessor_bound, and adapts the state iteration
-- from the first reduction by @thehalvo.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/150490 (via LTS Wiki)

/-!
A repeated state imposes a height bound in terms of its return time alone.
Clear the denominators along the recurrence, tracking the coefficient of
the first input in the two resulting linear forms. The second coefficient
is positive and divisible by the second input at a primitive return.
Replacing every divisor by four gives the upper envelope
0, 1, 1, 5, 9, 29, 65, 181, 441, ...

H1 is proved below. H2 lists only possible peaks of large loops. For a
given period its candidate list is finite and independent of the starting
time. Only survivors of the finite tests require a reachability argument.
No assumption about the absence of other cycles is necessary.
-/

namespace OMA.R_oeis_a069228_R1_H2_R1

open Finset Function OMA.S_oeis_a069228
open OMA.R_oeis_a069228_R1 (pair_bounds predecessor_bound)

/-- Bound for every coprime returning input, even outside the given orbit. -/
def H1 : Prop :=
  let step := fun v : ℕ × ℕ => (v.2, (v.2 + v.1) / (v.2 + v.1).gcd 4)
  let up := fun v : ℕ × ℕ => (4*v.2, v.1+v.2)
  ∀ p x y : ℕ, 0 < p → x.Coprime y → step^[p] (x,y) = (x,y) →
    y ≤ (up^[p] (1,0)).2

/-- Avoid the odd primitive peaks surviving the period and height filters. -/
def H2 : Prop :=
  let step := fun v : ℕ × ℕ => (v.2, (v.2 + v.1) / (v.2 + v.1).gcd 4)
  let up := fun v : ℕ × ℕ => (4*v.2, v.1+v.2)
  ∀ p x y : ℕ, 8 ≤ p → 409 < y → y ≤ (up^[p] (1,0)).2 →
    ¬ 2 ∣ y → 2 ≤ x → y ≤ 5*x → 6*x ≤ 5*y → x.Coprime y →
    step^[p] (x,y) = (x,y) → (∀ k < p, (step^[k] (x,y)).2 ≤ y) →
    ∀ n : ℕ, (a (n+2), a (n+3)) ≠ (x,y)

/-- A column of the product of the cleared step matrices. -/
lemma height : H1 := by
  let step := fun v : ℕ × ℕ => (v.2, (v.2 + v.1) / (v.2 + v.1).gcd 4)
  let up := fun v : ℕ × ℕ => (4*v.2, v.1+v.2)
  change ∀ p x y : ℕ, 0 < p → x.Coprime y → step^[p] (x,y) = (x,y) →
    y ≤ (up^[p] (1,0)).2
  intro p x y hp cop ret
  have col (k : ℕ) : ∃ D A B U V : ℕ,
      D * (step^[k] (x,y)).1 = A*x + U*y ∧
      D * (step^[k] (x,y)).2 = B*x + V*y ∧
      A ≤ (up^[k] (1,0)).1 ∧ B ≤ (up^[k] (1,0)).2 ∧
      0 < A + B ∧ (0 < k → 0 < B) := by
    induction k with
    | zero => exact ⟨1,1,0,0,1, by simp⟩
    | succ k ih =>
      obtain ⟨D,A,B,U,V,hx,hy,ha,hb,pos,_⟩ := ih
      let q := step^[k] (x,y)
      let d := (q.2+q.1).gcd 4
      have hd : d ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
      have hdiv : d * ((q.2+q.1) / d) = q.2+q.1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      change D*q.1 = A*x + U*y at hx
      change D*q.2 = B*x + V*y at hy
      simp only [iterate_succ_apply']
      refine ⟨d*D, d*B, A+B, d*V, U+V, ?_, ?_, Nat.mul_le_mul hd hb,
        Nat.add_le_add ha hb, by omega, fun _ => pos⟩
      · change d*D*q.2 = d*B*x + d*V*y
        rw [mul_assoc, hy]
        ring
      · change d*D*((q.2+q.1)/d) = (A+B)*x + (U+V)*y
        rw [mul_comm d D, mul_assoc, hdiv, mul_add, hy, hx]
        ring
  obtain ⟨D,A,B,U,V,_,e,_,hb,_,pos⟩ := col p
  rw [ret] at e
  have h : y ∣ B*x + V*y := by rw [← e]; exact dvd_mul_left y D
  rw [Nat.dvd_add_left (dvd_mul_left y V)] at h
  exact (Nat.le_of_dvd (pos hp) (cop.symm.dvd_of_dvd_mul_right h)).trans hb

private lemma peak_shape (m : ℕ) (hm : 2 ≤ m)
    (hz : a (m+1) ≤ a (m+3)) (hx : a (m+2) ≤ a (m+3)) :
    (¬ 2 ∣ a (m+3)) ∧ a (m+3) ≤ 5*a (m+2) ∧ 6*a (m+2) ≤ 5*a (m+3) := by
  have h₁ := predecessor_bound (m-1)
  have h₂ := predecessor_bound (m-2)
  rw [show m-1+2=m+1 by omega, show m-1+3=m+2 by omega] at h₁
  rw [show m-2+2=m by omega, show m-2+3=m+1 by omega] at h₂
  have recu (k : ℕ) : a (k+3) ≤ a (k+2)+a (k+1) := by
    change (a (k+2)+a (k+1)) / (a (k+2)+a (k+1)).gcd 4 ≤ _
    exact Nat.div_le_self _ _
  have h₃ := recu (m-1)
  rw [show m-1+3=m+2 by omega, show m-1+2=m+1 by omega, show m-1+1=m by omega] at h₃
  obtain ⟨hlo,_,cop⟩ := pair_bounds m
  have ne : a (m+2) ≠ a (m+3) := by
    intro eq
    have hg := cop.gcd_eq_one
    rw [eq, Nat.gcd_self] at hg
    omega
  let s := a (m+2)+a (m+1)
  have hd : s.gcd 4 * a (m+3) = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have one : s.gcd 4 = 1 := by
    have pos : 0 < s.gcd 4 := Nat.gcd_pos_of_pos_right _ (by decide)
    by_contra bad
    have h := Nat.mul_le_mul_right (a (m+3)) (show 2 ≤ s.gcd 4 by omega)
    rw [hd] at h
    unfold s at h
    omega
  rw [one, one_mul] at hd
  have oddSum : ¬ 2 ∣ s := by
    intro even
    have h : 2 ∣ s.gcd 4 := Nat.dvd_gcd even (by decide)
    rw [one] at h
    exact (by decide : ¬ 2 ∣ 1) h
  refine ⟨by rw [hd]; exact oddSum, ?_, ?_⟩ <;> unfold s at hd <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a069228_R1.H2 := by
  intro bound avoid i j hij high eq
  let state (n : ℕ) := (a (n+2), a (n+3))
  let step := fun v : ℕ × ℕ => (v.2, (v.2+v.1) / (v.2+v.1).gcd 4)
  let up := fun v : ℕ × ℕ => (4*v.2, v.1+v.2)
  have follow (n k : ℕ) : step^[k] (state n) = state (n+k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih]; rfl
  change state i = state j at eq
  let p := j-i
  have hp : 0 < p := by unfold p; omega
  have repeats (k : ℕ) : state (i+k+p) = state (i+k) := by
    rw [show i+k+p = j+k by unfold p; omega, ← follow, ← follow i, eq]
  let f (k : ℕ) := a (i+k+3)
  have periodic (k : ℕ) : f (k+p) = f k := by
    have h := congrArg Prod.snd (repeats k)
    unfold f
    rw [← Nat.add_assoc i k p]
    exact h
  obtain ⟨r,_,best⟩ := exists_max_image (range p) f ⟨0, mem_range.mpr hp⟩
  have upper (k : ℕ) : f k ≤ f r := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases small : k < p
      · exact best k (mem_range.mpr small)
      have aux := periodic (k-p)
      rw [Nat.sub_add_cancel (by omega : p ≤ k)] at aux
      rw [aux]
      exact ih (k-p) (by omega)
  -- Go around twice before taking predecessors, even for a one-step loop.
  let m := i+(r+p+p)
  have hm : i+2 ≤ m := by unfold m; omega
  have peak : a (m+3) = f r := by
    change f (r+p+p) = f r
    rw [periodic, periodic]
  have top (n : ℕ) (hn : i ≤ n) : a (n+3) ≤ a (m+3) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [peak]
    exact upper k
  have high' := high.trans_le (top i le_rfl)
  have h₁ := top (m-2) (by omega)
  have h₂ := top (m-1) (by omega)
  rw [show m-2+3=m+1 by omega] at h₁
  rw [show m-1+3=m+2 by omega] at h₂
  obtain ⟨odd,left,right⟩ := peak_shape m (by omega) h₁ h₂
  obtain ⟨hx,_,cop⟩ := pair_bounds m
  have ret : step^[p] (state m) = state m := by
    rw [follow]
    exact repeats (r+p+p)
  have cap : a (m+3) ≤ (up^[p] (1,0)).2 := bound p _ _ hp cop ret
  have hp8 : 8 ≤ p := by
    by_contra! short
    have low (t : ℕ) (ht : t < 8) : (up^[t] (1,0)).2 ≤ 181 := by
      unfold up
      interval_cases t <;> decide
    have := low p short
    omega
  have short (k : ℕ) (_ : k < p) : (step^[k] (state m)).2 ≤ a (m+3) := by
    rw [follow]
    exact top (m+k) (by omega)
  exact avoid p _ _ hp8 high' cap odd hx left right cop ret short m rfl

/-- The filter loses no counterexamples and requires no information on
cycles that never occur in A069228. -/
theorem converse (h : OMA.R_oeis_a069228_R1.H2) : H2 := by
  let step := fun v : ℕ × ℕ => (v.2, (v.2 + v.1) / (v.2 + v.1).gcd 4)
  let up := fun v : ℕ × ℕ => (4*v.2, v.1+v.2)
  change ∀ p x y : ℕ, 8 ≤ p → 409 < y → y ≤ (up^[p] (1,0)).2 →
    ¬ 2 ∣ y → 2 ≤ x → y ≤ 5*x → 6*x ≤ 5*y → x.Coprime y →
    step^[p] (x,y) = (x,y) → (∀ k < p, (step^[k] (x,y)).2 ≤ y) →
    ∀ n : ℕ, (a (n+2), a (n+3)) ≠ (x,y)
  intro p x y hp high _ _ _ _ _ _ ret _ n e
  let state (i : ℕ) := (a (i+2), a (i+3))
  have follow (k : ℕ) : step^[k] (state n) = state (n+k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih]; rfl
  change state n = (x,y) at e
  have high' : 409 < a (n+3) := by
    have t := congrArg Prod.snd e
    change a (n+3) = y at t
    omega
  apply h n (n+p) (by omega) high'
  change state n = state (n+p)
  rw [← follow, e, ret]

end OMA.R_oeis_a069228_R1_H2_R1
