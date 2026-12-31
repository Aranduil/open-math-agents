import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1
import Mathlib

/-! Projective-center concentration and diffuse selection reduction of the Green68 power bound. -/

-- Credit: @eetswa7 (AI-assisted)
-- Accepted original parent helpers from:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405362 (via LTS)
-- Original author @eetswa7. H1-H3 of that reduction reused with original credit below.


-- Reduction Green68.green_68.variants.f_four_polynomial.R1.H2.R2 of step Green68.green_68.variants.f_four_polynomial.R1.H2
-- Credit: @eetswa7

namespace OMA.Green68DiffuseHelpers

/-
Use all p^5 affine forms including the constant forms. The identically
zero form makes a large negative contribution to the signed cube sum.
Removing it forces positive mass when the cap has at least 2p² points.

The first three inputs are a three-point cancellation identity, a finite
weak fourth moment bound, and the second moment for arbitrary sets.
The remaining geometric estimate asks for control of positive incidence
deviations on a subfamily of the highest qualifying band. The two lower
bounds on this scale come from the third and second moments.

For example, with two parallel copies of an elliptic paraboloid, an
upper tail starting near p^(3/2) includes about 2p^4 forms tangent to
exactly one layer. These have deficit p²−2p. Taking that whole tail
need not satisfy the weak estimate.
-/

open Finset

/-- Three-point independence, in the form of a signed moment identity. -/
private def OldCubicMoment : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A →
    let D := fun h : (Fin 4 → ZMod p) × ZMod p =>
      ∑ x ∈ A, ((1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0)
    (∑ h, D h ^ 3) = -((p : ℤ)-1) * ((p : ℤ)-2) * (p : ℤ)^5 * (A.card : ℤ)

/-- A finite weak fourth moment controls the sum, with an absolute constant. -/
private def OldWeakFourth : Prop :=
  ∀ {α : Type} (S : Finset α) (f : α → ℤ) (b : ℤ), 0 < b → b ≤ ∑ x ∈ S, f x →
    ∃ s : ℤ, 0 < s ∧
      b^4 ≤ 32 * (S.card : ℤ)^3 * ((S.filter fun x => s ≤ f x).card : ℤ) * s^4

/-- Orthogonality of the incidence columns, expressed as a second moment.
This controls small deviations and forces the highest band to be high. -/
private def OldSecondMoment : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin 4 → ZMod p)),
    let D := fun h : (Fin 4 → ZMod p) × ZMod p =>
      ∑ x ∈ X, ((1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0)
    (∑ h, D h^2) = (X.card : ℤ) * ((p : ℤ)^5 * ((p : ℤ)-1))

/-- The geometric input. Select a subfamily with controlled positive deviations
on the cap at the largest scale carrying sufficient deficit mass. Only
large deviations beyond the elementary incidence bound are needed. -/


theorem pow_mono_int {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (j : Nat) :
    a ^ j ≤ b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih hab ha (Int.pow_nonneg (Int.le_trans ha hab))

theorem cubic_mass (p n : Int) (hp : 2 ≤ p) (hn : 2*p^2 ≤ n) :
    p^3*n^3 ≤ 16 * (-(p-1)*(p-2)*p^5*n - ((1-p)*n)^3) := by
  have pn : 0 ≤ p := by omega
  have nn : 0 ≤ n := by have := Int.sq_nonneg p; omega
  have sq := pow_mono_int (show 0 ≤ 2*p^2 by have := Int.sq_nonneg p; omega) hn 2
  have cube := pow_mono_int pn (show p ≤ 2*(p-1) by omega) 3
  have a := Int.mul_le_mul_of_nonneg_right cube (Int.pow_nonneg nn (m := 3))
  have b := Int.mul_le_mul_of_nonneg_left sq
    (Int.mul_nonneg (Int.pow_nonneg (show 0 ≤ p-1 by omega) (m := 3)) nn)
  have c := Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg pn (m := 4))
    (show 0 ≤ p-1 by omega)) nn
  have d := Int.mul_nonneg (Int.pow_nonneg (show 0 ≤ p-1 by omega) (m := 3))
    (Int.pow_nonneg nn (m := 3))
  grind


theorem band_step (d k : Int) (hk : 0 ≤ k) :
    (8 * min (max 0 d) (k+1)^3 - min (max 0 d) (2*(k+1))^3) -
      (8 * min (max 0 d) k^3 - min (max 0 d) (2*k)^3) ≤
    if k+1 ≤ d ∧ d < 2*(k+1) then 24*(k+1)^2 else 0 := by
  split
  next h =>
    have a : min (max 0 d) (k+1) = k+1 := by omega
    have b : min (max 0 d) k = k := by omega
    have e := pow_mono_int (show 0 ≤ min (max 0 d) (2*k) by omega)
      (show min (max 0 d) (2*k) ≤ min (max 0 d) (2*(k+1)) by omega) 3
    rw [a,b]
    grind
  next h =>
    by_cases l : d ≤ k
    · rw [Int.min_eq_left (show max 0 d ≤ k+1 by omega),
        Int.min_eq_left (show max 0 d ≤ 2*(k+1) by omega),
        Int.min_eq_left (show max 0 d ≤ k by omega),
        Int.min_eq_left (show max 0 d ≤ 2*k by omega)]
      omega
    · rw [Int.min_eq_right (show k+1 ≤ max 0 d by omega),
        Int.min_eq_right (show 2*(k+1) ≤ max 0 d by omega),
        Int.min_eq_right (show k ≤ max 0 d by omega),
        Int.min_eq_right (show 2*k ≤ max 0 d by omega)]
      grind

theorem combine_bounds (p n m t s r L : Int) (j : Nat)
    (hp : 0 < p) (hn : 0 < n) (hm : 0 < m)
    (mass : p^3*n^2 ≤ 96*m*t^2)
    (tail : (m*t)^4 ≤ 32*n^3*r*s^4)
    (weak : (r*s^4)^j ≤ (L*p^8*m^2)^j*p) :
    n^j ≤ (294912*L)^j*p^(2*j+1) := by
  have pm := Int.mul_pos (Int.pow_pos hp (m := 6)) (Int.pow_pos hm (m := 2))
  have a := pow_mono_int
    (Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hp)) (Int.sq_nonneg n)) mass 2
  have b := Int.mul_le_mul_of_nonneg_right a (Int.sq_nonneg m)
  have c : (p^6*m^2)*n ≤ 294912*(r*s^4) := by
    apply Int.le_of_mul_le_mul_left (a := n^3) _ (Int.pow_pos hn)
    grind
  have d := pow_mono_int (Int.le_of_lt (Int.mul_pos pm hn)) c j
  have e := Int.mul_le_mul_of_nonneg_left weak
    (Int.pow_nonneg (show (0:Int) ≤ 294912 by decide) (m := j))
  apply Int.le_of_mul_le_mul_left (a := (p^6*m^2)^j) _ (Int.pow_pos pm)
  rw [Int.mul_pow, Int.mul_pow (a := 294912)] at d
  apply Int.le_trans d
  apply Int.le_trans e
  rw [Int.pow_add, Int.pow_mul (n := 2), Int.pow_one]
  rw [show L*p^8*m^2 = (p^6*m^2)*L*p^2 by grind]
  simp only [Int.mul_pow]
  grind

theorem low_deviation (p m r s z : Int)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hr : 0 ≤ r) (hs : 0 < s)
    (hz : r*s ≤ z) (energy : z^2 ≤ p^6*m*r)
    (low : s^2 ≤ p^2*m) :
    r*s^4 ≤ p^8*m^2 := by
  have a := Int.le_trans (pow_mono_int (Int.mul_nonneg hr (Int.le_of_lt hs)) hz 2) energy
  by_cases e : r = 0
  · rw [e,Int.zero_mul]
    exact Int.mul_nonneg (Int.pow_nonneg hp) (Int.sq_nonneg _)
  have c : r*s^2 ≤ p^6*m := by
    apply Int.le_of_mul_le_mul_left (a := r) _ (by omega)
    grind
  have d := Int.mul_le_mul c low (Int.sq_nonneg s) (Int.mul_nonneg (Int.pow_nonneg hp) hm)
  grind

theorem lift_deviation (p m r s L : Int) (j : Nat)
    (hp : 1 ≤ p) (hr : 0 ≤ r) (hL : 1 ≤ L)
    (h : r*s^4 ≤ p^8*m^2) :
    (r*s^4)^j ≤ (L*p^8*m^2)^j*p := by
  have a := Int.mul_nonneg (Int.pow_nonneg (show 0 ≤ p by omega) (m := 8)) (Int.sq_nonneg m)
  have b := Int.mul_le_mul_of_nonneg_right hL a
  have c : r*s^4 ≤ L*p^8*m^2 := by grind
  have d : 0 ≤ r*s^4 := by
    have f := Int.mul_nonneg hr (Int.sq_nonneg (s^2))
    grind
  have e := pow_mono_int d c j
  have f := Int.mul_le_mul_of_nonneg_left hp (Int.pow_nonneg (Int.le_trans d c) (m := j))
  rw [Int.mul_one] at f
  exact Int.le_trans e f

theorem band_energy (p n m t z : Int)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hm : 0 ≤ m) (ht : 0 < t)
    (hz : m*t ≤ z) (he : z^2 ≤ p^6*m*n) :
    m*t^2 ≤ p^6*n := by
  by_cases b : m = 0
  · rw [b, Int.zero_mul]
    exact Int.mul_nonneg (Int.pow_nonneg hp) hn
  have c := Int.le_trans (pow_mono_int (Int.mul_nonneg hm (Int.le_of_lt ht)) hz 2) he
  apply Int.le_of_mul_le_mul_left (a := m) _ (by omega)
  grind

theorem simplify_scale (p n t : Int) (hp : 0 < p) (hn : 0 < n)
    (h : p^3*n^2*n ≤ 384*(p^6*n)*t) :
    n^2 ≤ 384*p^3*t := by
  apply Int.le_of_mul_le_mul_left (a := p^3*n) _ (Int.mul_pos (Int.pow_pos hp) hn)
  grind

theorem scale_bound {U : Type} [Fintype U] (D : U → ℤ) (n : ℕ) (P M T : ℤ)
    (upper : ∀ u, D u ≤ (n : ℤ)) (hP : 0 < P) (hT : 0 ≤ T)
    (mass : P*(n : ℤ) ≤ 16 * ∑ u, (max 0 (D u))^3)
    (energy : ∀ t : ℤ, 0 < t →
      ((univ.filter fun u => t ≤ D u ∧ D u < 2*t).card : ℤ) * t^2 ≤ M)
    (small : ∀ t : ℤ, T < t → t ≤ (n : ℤ) →
      64 * ((univ.filter fun u => t ≤ D u ∧ D u < 2*t).card : ℤ) * t^2 < P) :
    (∑ u, (max 0 (D u))^3) ≤ 24*M*T := by
  let G := fun (k : ℤ) (u : U) =>
    8 * min (max 0 (D u)) k ^ 3 - min (max 0 (D u)) (2*k) ^ 3
  have bound (k : ℕ) (hk : k ≤ n) :
      8 * (∑ u, G (k : ℤ) u) ≤ 3*P*(k : ℤ) + 192*M*min (k : ℤ) T := by
    induction k with
    | zero => simp [G, min_eq_left hT]
    | succ k ih =>
      have a := ih (by omega)
      let t := (k : ℤ)+1
      let R := univ.filter fun u => t ≤ D u ∧ D u < 2*t
      have e : ((∑ u, G t u) - ∑ u, G (k : ℤ) u) ≤
          (R.card : ℤ) * (24*t^2) := by
        rw [← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ u : U, if t ≤ D u ∧ D u < 2*t then 24*t^2 else 0 :=
            Finset.sum_le_sum fun u _ => band_step (D u) k (by omega)
          _ = _ := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [Nat.cast_succ]
      by_cases low : t ≤ T
      · have b : (R.card : ℤ)*t^2 ≤ M := energy _ (by unfold t; omega)
        rw [min_eq_left (show (k : ℤ) ≤ T by unfold t at low; omega)] at a
        rw [min_eq_left low]
        unfold t at e b
        linarith only [a,e,b,hP]
      · have b : 64*(R.card : ℤ)*t^2 < P :=
          small _ (by omega) (by unfold t; omega)
        rw [min_eq_right (show T ≤ (k : ℤ) by unfold t at low; omega)] at a
        rw [min_eq_right (show T ≤ (k : ℤ)+1 by unfold t at low; omega)]
        unfold t at e b
        linarith only [a,e,b]
  have endval (u : U) : G n u = 7*(max 0 (D u))^3 := by
    have h := upper u
    unfold G
    rw [min_eq_left (show max 0 (D u) ≤ (n : ℤ) by omega),
      min_eq_left (show max 0 (D u) ≤ 2*(n : ℤ) by omega)]
    ring
  have q := bound n le_rfl
  simp_rw [endval] at q
  rw [← Finset.mul_sum] at q
  have hM : 0 ≤ M := by
    have c := energy 1 (by decide)
    simp only [one_pow, mul_one] at c
    omega
  have r := Int.mul_le_mul_of_nonneg_left (min_le_right (n : ℤ) T) hM
  linarith only [mass,q,r]

theorem find_band {U : Type} [Fintype U] (D : U → ℤ) (n : ℕ) (P M : ℤ)
    (upper : ∀ u, D u ≤ (n : ℤ)) (hP : 0 < P) (hn : 0 < (n : ℤ))
    (mass : P*(n : ℤ) ≤ 16 * ∑ u, (max 0 (D u))^3)
    (energy : ∀ t : ℤ, 0 < t →
      ((univ.filter fun u => t ≤ D u ∧ D u < 2*t).card : ℤ) * t^2 ≤ M) :
    let good := fun t : ℤ => 1 ≤ t ∧ t ≤ (n : ℤ) ∧
      P ≤ 64 * ((univ.filter fun u => t ≤ D u ∧ D u < 2*t).card : ℤ) * t^2
    ∃ t : ℤ, good t ∧ (∀ u : ℤ, good u → u ≤ t) ∧ (∑ u, (max 0 (D u))^3) ≤ 24*M*t := by
  intro good
  obtain ⟨t,ht,hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun t => t = 0 ∨ good t) ⟨n,by
      intro u hu
      rcases hu with rfl|q
      · omega
      · exact q.2.1⟩ ⟨0,Or.inl rfl⟩
  have ht0 := hmax 0 (Or.inl rfl)
  have sc : (∑ u, (max 0 (D u))^3) ≤ 24*M*t := by
    refine scale_bound D n P M t upper hP ht0 mass energy ?_
    intro u hu hun
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hu) (hmax u (Or.inr ⟨by omega,hun,h⟩))
  refine ⟨t,?_,fun u h => hmax u (Or.inr h),sc⟩
  rcases ht with rfl|h
  · rw [mul_zero] at sc
    have h := Int.mul_pos hP hn
    omega
  · exact h

theorem positive_mass {U : Type} [Fintype U] [Zero U] (D : U → ℤ) (p n : ℤ)
    (hp : 2 ≤ p) (hn : 2*p^2 ≤ n) (d0 : D 0 = (1-p)*n)
    (mom : (∑ u, D u^3) = -(p-1)*(p-2)*p^5*n) :
    p^3*n^2*n ≤ 16 * ∑ u, (max 0 (D u))^3 := by
  classical
  have one : (max 0 (D 0))^3 - D 0^3 ≤ ∑ u, ((max 0 (D u))^3 - D u^3) := by
    apply Finset.single_le_sum (f := fun u => (max 0 (D u))^3 - D u^3) _ (mem_univ 0)
    intro u _
    by_cases b : 0 ≤ D u
    · rw [max_eq_right b, sub_self]
    · rw [max_eq_left (by omega)]
      have h := Int.mul_le_mul_of_nonneg_right (show D u ≤ 0 by omega) (Int.sq_nonneg (D u))
      linarith only [h]
  have h0 : D 0 ≤ 0 := by
    rw [d0]
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by have := Int.sq_nonneg p; omega)
  rw [max_eq_left h0, Finset.sum_sub_distrib, mom, d0] at one
  linarith only [one, cubic_mass p n hp hn]


/-- A tangent inequality for the absolute cube, written without absolute values. -/
theorem cube_tangent (x r : ℤ) (hr : 0 ≤ r) :
    3*r*x^2 ≤ 4*(max 0 x)^3 - 2*x^3 + r^3 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
    have h := Int.mul_nonneg (Int.sq_nonneg (x-r)) (show 0 ≤ 2*x+r by omega)
    linarith only [h]
  · rw [max_eq_left (by omega)]
    have h := Int.mul_nonneg (Int.sq_nonneg (-x-r)) (show 0 ≤ -2*x+r by omega)
    linarith only [h]

theorem variance_scale {U : Type} [Fintype U] (D : U → ℤ) (p n t : ℤ)
    (hp : 2 ≤ p) (hn : 2*p^2 ≤ n) (ht : 1 ≤ t)
    (hc : (Fintype.card U : ℤ) = p^5)
    (second : (∑ u, D u^2) = n*(p^5*(p-1)))
    (third : (∑ u, D u^3) = -(p-1)*(p-2)*p^5*n)
    (pos : (∑ u, (max 0 (D u))^3) ≤ 24*(p^6*n)*t) :
    p*n ≤ 73728*t^2 := by
  have nn : 0 ≤ n := by have := Int.sq_nonneg p; omega
  let r := p-2+96*t
  have hr : 0 < r := by unfold r; omega
  have total : 3*r*(∑ u, D u^2) ≤
      4*(∑ u, (max 0 (D u))^3) - 2*(∑ u, D u^3) + p^5*r^3 := by
    have a := Finset.sum_le_sum (s := (univ : Finset U))
      (fun u _ => cube_tangent (D u) r hr.le)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, card_univ, nsmul_eq_mul, hc] at a
    exact a
  rw [second, third] at total
  have p5 := Int.pow_pos (show 0 < p by omega) (m := 5)
  have term := Int.mul_nonneg
    (Int.mul_nonneg (Int.mul_nonneg p5.le nn) (show 0 ≤ t by omega))
    (show 0 ≤ p-2 by omega)
  have v : (p-1)*n ≤ r^2 := by
    apply Int.le_of_mul_le_mul_left (a := p^5*r) _ (Int.mul_pos p5 hr)
    unfold r at total ⊢
    linarith only [total,pos,term]
  have q : 4*(p-2)^2 ≤ (p-1)*n := by
    have m := Int.mul_le_mul_of_nonneg_left hn (show 0 ≤ p-1 by omega)
    have c := Int.pow_nonneg (show 0 ≤ p-2 by omega) (m := 3)
    linarith only [hp,m,c,Int.sq_nonneg (p-2)]
  have h := Int.mul_nonneg (show 0 ≤ p-2 by omega) nn
  unfold r at v
  linarith only [v,q,h,Int.sq_nonneg (p-2-96*t)]
theorem incidence_bound (second : OldSecondMoment) (p : ℕ) [Fact p.Prime]
    (X : Finset (Fin 4 → ZMod p)) (B : Finset ((Fin 4 → ZMod p) × ZMod p)) :
    let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
    (∑ x ∈ X, ∑ h ∈ B, I h x)^2 ≤ (p : ℤ)^6 * (B.card : ℤ) * (X.card : ℤ) := by
  intro I
  let D := fun h => ∑ x ∈ X, I h x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℤ)) D
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have he : (∑ h ∈ B, D h^2) ≤ ∑ h, D h^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun h _ _ => sq_nonneg _)
  rw [Finset.sum_comm]
  apply hcs.trans
  apply le_trans (mul_le_mul_of_nonneg_left he (by omega : (0:ℤ) ≤ B.card))
  have h2 : (∑ h, D h^2) = (X.card : ℤ) * ((p : ℤ)^5 * ((p : ℤ)-1)) := second p X
  rw [h2]
  have t := Int.mul_nonneg
    (Int.mul_nonneg (show (0:ℤ) ≤ B.card by omega) (show (0:ℤ) ≤ X.card by omega))
    (Int.pow_nonneg (show (0:ℤ) ≤ p by omega) (m := 5))
  linarith only [t]

theorem realize_cap (p : ℕ) [Fact p.Prime] :
    ∃ A : Finset (Fin 4 → ZMod p),
      A.card = Green68.maxNoThreeCollinear 4 p ∧ Green68.MeetsLinesInAtMost 2 A := by
  let T := {k : ℕ | ∃ A : Finset (Fin 4 → ZMod p),
    A.card = k ∧ Green68.MeetsLinesInAtMost 2 A}
  have he : T.Nonempty := ⟨0, ∅, rfl,
    Green68.meetsLinesInAtMost_of_card_le (by simp)⟩
  have hb : BddAbove T := by
    refine ⟨Fintype.card (Fin 4 → ZMod p), ?_⟩
    rintro k ⟨A, rfl, _⟩
    exact Finset.card_le_univ A
  exact Nat.sSup_mem he hb
end OMA.Green68DiffuseHelpers

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green68.green_68.variants.f_four_polynomial.R1.H2.R2.H1.lean (accepted Git blob 15992e0c245b1ca1fb7e9307f46a7560c114fce1)

-- Credit: @GusEllerm

namespace OMA.P_Green68_R1_H2_R2_H1

open Finset

private def ev {p : ℕ} (x : Fin 4 → ZMod p) (h : (Fin 4 → ZMod p) × ZMod p) : ZMod p :=
  (∑ i : Fin 4, h.1 i * x i) + h.2

private def I {p : ℕ} (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) : ℤ :=
  (1 : ℤ) - if ev x h = 0 then (p : ℤ) else 0

private lemma sum_zmod_I (p : ℕ) [Fact p.Prime] :
    (∑ c : ZMod p, ((1 : ℤ) - if c = 0 then (p : ℤ) else 0)) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card]
  have h0 : (∑ c : ZMod p, if c = 0 then (p : ℤ) else 0) = (p : ℤ) := by simp
  rw [h0]; simp

private lemma sum_zmod_I_cube (p : ℕ) [Fact p.Prime] :
    (∑ c : ZMod p, ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 3) =
      -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) := by
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  have hrest : (∑ c ∈ univ.erase (0 : ZMod p), ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 3) =
      (p : ℤ) - 1 := by
    have hpt : ∀ c ∈ univ.erase (0 : ZMod p),
        ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 3 = 1 := by
      intro c hc
      have hne : c ≠ 0 := (mem_erase.mp hc).1
      simp [hne]
    rw [sum_congr rfl hpt, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have hp : 1 ≤ p := Nat.Prime.one_le Fact.out
    simp only [nsmul_eq_mul, mul_one]
    omega
  rw [hrest]
  simp only [↓reduceIte]
  ring

private lemma sum_triple_diag (p : ℕ) [Fact p.Prime] (x : Fin 4 → ZMod p) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h x) =
      -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) ^ 5 := by
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h => (h.1, ev x h)
      invFun := fun q => (q.1, q.2 - ∑ i : Fin 4, q.1 i * x i)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp [ev]
      right_inv := fun ⟨a, c⟩ => by ext <;> simp [ev] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h x) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p, ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) ^ 3 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk]
    ring
  rw [hrew, Fintype.sum_prod_type]
  dsimp only
  simp_rw [sum_zmod_I_cube]
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  ring

private lemma sum_two_distinct (p : ℕ) [Fact p.Prime] (x y : Fin 4 → ZMod p) (hxy : x ≠ y) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h y) = 0 := by
  have hex : ∃ i₀ : Fin 4, x i₀ ≠ y i₀ := by
    by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let d : ZMod p := x i₀ - y i₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hi₀
  let Sx (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ univ.erase i₀, a i * x i
  let Sy (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ univ.erase i₀, a i * y i
  have hev_x : ∀ (a : Fin 4 → ZMod p) (b : ZMod p),
      ev x (a, b) = a i₀ * x i₀ + Sx a + b := by
    intro a b; unfold ev; rw [← add_sum_erase _ _ (mem_univ i₀)]
  have hev_y : ∀ (a : Fin 4 → ZMod p) (b : ZMod p),
      ev y (a, b) = a i₀ * y i₀ + Sy a + b := by
    intro a b; unfold ev; rw [← add_sum_erase _ _ (mem_univ i₀)]
  have hSx_upd : ∀ (a : Fin 4 → ZMod p) (t : ZMod p), Sx (Function.update a i₀ t) = Sx a := by
    intro a t; apply sum_congr rfl; intro i hi; rw [Function.update_of_ne (mem_erase.mp hi).1]
  have hSy_upd : ∀ (a : Fin 4 → ZMod p) (t : ZMod p), Sy (Function.update a i₀ t) = Sy a := by
    intro a t; apply sum_congr rfl; intro i hi; rw [Function.update_of_ne (mem_erase.mp hi).1]
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h => (Function.update h.1 i₀ (ev x h), ev y h)
      invFun := fun q =>
        let t := d⁻¹ * ((q.1 i₀ - Sx q.1) - (q.2 - Sy q.1))
        (Function.update q.1 i₀ t, q.2 - Sy q.1 - t * y i₀)
      left_inv := fun ⟨a, b⟩ => by
        let a' := Function.update a i₀ (ev x (a, b))
        have h1 : Sx a' = Sx a := hSx_upd a _
        have h2 : Sy a' = Sy a := hSy_upd a _
        have ht : d⁻¹ * ((a' i₀ - Sx a') - (ev y (a, b) - Sy a')) = a i₀ := by
          have ha' : a' i₀ = ev x (a, b) := Function.update_self i₀ _ a
          rw [ha', h1, h2, hev_x a b, hev_y a b]
          have hsub : (a i₀ * x i₀ + Sx a + b - Sx a) - (a i₀ * y i₀ + Sy a + b - Sy a) =
              d * a i₀ := by dsimp only [d]; ring
          rw [hsub, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        refine Prod.ext ?_ ?_
        · funext i
          by_cases hi : i = i₀
          · subst hi; simp only [Function.update_self]; dsimp only [a'] at ht
            simpa only [Function.update_self] using ht
          · simp [Function.update_of_ne hi]
        · change ev y (a, b) - Sy a' -
              d⁻¹ * ((a' i₀ - Sx a') - (ev y (a, b) - Sy a')) * y i₀ = b
          rw [ht, h2, hev_y a b]; ring
      right_inv := fun ⟨a', v⟩ => by
        let t := d⁻¹ * ((a' i₀ - Sx a') - (v - Sy a'))
        let a := Function.update a' i₀ t
        let b := v - Sy a' - t * y i₀
        have h1 : Sx a = Sx a' := hSx_upd a' t
        have h2 : Sy a = Sy a' := hSy_upd a' t
        have ha : a i₀ = t := Function.update_self i₀ t a'
        have hv : ev y (a, b) = v := by
          rw [hev_y a b, ha, h2]; dsimp only [b]; ring
        have hu : ev x (a, b) = a' i₀ := by
          rw [hev_x a b, ha, h1]
          have hmul : t * d = (a' i₀ - Sx a') - (v - Sy a') := by
            dsimp only [t]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
          dsimp only [b, d] at hmul ⊢; linear_combination hmul
        refine Prod.ext ?_ hv
        funext i
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]; exact hu
        · simp [Function.update_of_ne hi] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h y) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p,
        (((1 : ℤ) - if q.1 i₀ = 0 then (p : ℤ) else 0) ^ 2) *
          ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk, Function.update_self, sq]
  rw [hrew, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a' _
  dsimp only
  trans ((((1 : ℤ) - if a' i₀ = 0 then (p : ℤ) else 0) ^ 2) *
      ∑ y : ZMod p, ((1 : ℤ) - if y = 0 then (p : ℤ) else 0))
  · symm; rw [Finset.mul_sum]
  · rw [sum_zmod_I, mul_zero]

private lemma exists_nondeg_pair (p : ℕ) [Fact p.Prime]
    (x y z : Fin 4 → ZMod p) (_hxy : x ≠ y) (hxz : x ≠ z) (_hyz : y ≠ z)
    (hnc : ¬ Collinear (ZMod p) (({x, y, z} : Finset (Fin 4 → ZMod p)) : Set (Fin 4 → ZMod p))) :
    ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧
      (x i₁ - z i₁) * (y i₂ - z i₂) - (x i₂ - z i₂) * (y i₁ - z i₁) ≠ 0 := by
  have hv1 : ∃ i₁ : Fin 4, x i₁ - z i₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hxz (funext fun i => sub_eq_zero.mp (h i))
  obtain ⟨i₁, hi₁⟩ := hv1
  let lam : ZMod p := (y i₁ - z i₁) * (x i₁ - z i₁)⁻¹
  have hw : ∃ i₂ : Fin 4, (y i₂ - z i₂) - lam * (x i₂ - z i₂) ≠ 0 := by
    by_contra h
    push Not at h
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨z, x - z, ?_⟩
    intro q hq
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨1, ?_⟩; funext i; simp
    · refine ⟨lam, ?_⟩
      funext i
      have hi := sub_eq_zero.mp (h i)
      simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination hi
    · refine ⟨0, ?_⟩; funext i; simp
  obtain ⟨i₂, hi₂⟩ := hw
  have hne : i₁ ≠ i₂ := by
    intro heq
    subst heq
    apply hi₂
    dsimp only [lam]
    rw [mul_assoc, inv_mul_cancel₀ hi₁, mul_one, sub_self]
  refine ⟨i₁, i₂, hne, ?_⟩
  have hfac : (x i₁ - z i₁) * (y i₂ - z i₂) - (x i₂ - z i₂) * (y i₁ - z i₁) =
      (x i₁ - z i₁) * ((y i₂ - z i₂) - lam * (x i₂ - z i₂)) := by
    dsimp only [lam]
    have hmul : (x i₁ - z i₁) * ((y i₁ - z i₁) * (x i₁ - z i₁)⁻¹) = y i₁ - z i₁ := by
      rw [mul_left_comm, mul_inv_cancel₀ hi₁, mul_one]
    linear_combination (x i₂ - z i₂) * hmul
  rw [hfac]
  exact mul_ne_zero hi₁ hi₂

private lemma sum_three_noncollinear (p : ℕ) [Fact p.Prime]
    (x y z : Fin 4 → ZMod p) (i₁ i₂ : Fin 4) (hne : i₁ ≠ i₂)
    (hdet : (x i₁ - z i₁) * (y i₂ - z i₂) - (x i₂ - z i₂) * (y i₁ - z i₁) ≠ 0) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y * I h z) = 0 := by
  let v11 : ZMod p := x i₁ - z i₁
  let v12 : ZMod p := x i₂ - z i₂
  let v21 : ZMod p := y i₁ - z i₁
  let v22 : ZMod p := y i₂ - z i₂
  let Δ : ZMod p := v11 * v22 - v12 * v21
  have hΔ : Δ ≠ 0 := hdet
  let rest : Finset (Fin 4) := (univ.erase i₁).erase i₂
  have hi₂_mem : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨hne.symm, mem_univ i₂⟩
  let R (w : Fin 4 → ZMod p) (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ rest, a i * w i
  have hev_split : ∀ (w : Fin 4 → ZMod p) (a : Fin 4 → ZMod p) (b : ZMod p),
      ev w (a, b) = a i₁ * w i₁ + a i₂ * w i₂ + R w a + b := by
    intro w a b
    unfold ev
    rw [← add_sum_erase _ _ (mem_univ i₁), ← add_sum_erase _ _ hi₂_mem]
    dsimp only [R, rest]
    ring
  have hR_upd : ∀ (w : Fin 4 → ZMod p) (a : Fin 4 → ZMod p) (t₁ t₂ : ZMod p),
      R w (Function.update (Function.update a i₁ t₁) i₂ t₂) = R w a := by
    intro w a t₁ t₂
    apply sum_congr rfl
    intro i hi
    have h2 : i ≠ i₂ := (mem_erase.mp hi).1
    have h1 : i ≠ i₁ := (mem_erase.mp (mem_erase.mp hi).2).1
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h =>
        (Function.update (Function.update h.1 i₁ (ev x h)) i₂ (ev y h), ev z h)
      invFun := fun q =>
        let d1 := (q.1 i₁ - R x q.1) - (q.2 - R z q.1)
        let d2 := (q.1 i₂ - R y q.1) - (q.2 - R z q.1)
        let t1 := Δ⁻¹ * (d1 * v22 - d2 * v12)
        let t2 := Δ⁻¹ * (v11 * d2 - v21 * d1)
        (Function.update (Function.update q.1 i₁ t1) i₂ t2,
          q.2 - R z q.1 - t1 * z i₁ - t2 * z i₂)
      left_inv := fun ⟨a, b⟩ => by
        let a' := Function.update (Function.update a i₁ (ev x (a, b))) i₂ (ev y (a, b))
        have hRx : R x a' = R x a := hR_upd x a _ _
        have hRy : R y a' = R y a := hR_upd y a _ _
        have hRz : R z a' = R z a := hR_upd z a _ _
        have ha'1 : a' i₁ = ev x (a, b) := by
          dsimp only [a']; rw [Function.update_of_ne hne, Function.update_self]
        have ha'2 : a' i₂ = ev y (a, b) := by
          dsimp only [a']; rw [Function.update_self]
        let d1 := (a' i₁ - R x a') - (ev z (a, b) - R z a')
        let d2 := (a' i₂ - R y a') - (ev z (a, b) - R z a')
        have hd1 : d1 = a i₁ * v11 + a i₂ * v12 := by
          dsimp only [d1]; rw [ha'1, hRx, hRz, hev_split x a b, hev_split z a b]
          dsimp only [R, v11, v12]; ring
        have hd2 : d2 = a i₁ * v21 + a i₂ * v22 := by
          dsimp only [d2]; rw [ha'2, hRy, hRz, hev_split y a b, hev_split z a b]
          dsimp only [R, v21, v22]; ring
        have ht1 : Δ⁻¹ * (d1 * v22 - d2 * v12) = a i₁ := by
          rw [hd1, hd2]
          have hnum : (a i₁ * v11 + a i₂ * v12) * v22 - (a i₁ * v21 + a i₂ * v22) * v12 =
              Δ * a i₁ := by dsimp only [Δ]; ring
          rw [hnum, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
        have ht2 : Δ⁻¹ * (v11 * d2 - v21 * d1) = a i₂ := by
          rw [hd1, hd2]
          have hnum : v11 * (a i₁ * v21 + a i₂ * v22) - v21 * (a i₁ * v11 + a i₂ * v12) =
              Δ * a i₂ := by dsimp only [Δ]; ring
          rw [hnum, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
        refine Prod.ext ?_ ?_
        · funext i
          by_cases h2 : i = i₂
          · subst h2
            simp only [Function.update_self]
            dsimp only [a', d1, d2] at ht2
            simpa only [Function.update_self] using ht2
          · by_cases h1 : i = i₁
            · subst h1
              simp only [Function.update_of_ne h2, Function.update_self]
              dsimp only [a', d1, d2] at ht1
              simpa only [Function.update_of_ne h2, Function.update_self] using ht1
            · simp only [Function.update_of_ne h2, Function.update_of_ne h1]
        · change ev z (a, b) - R z a' -
              Δ⁻¹ * (d1 * v22 - d2 * v12) * z i₁ -
              Δ⁻¹ * (v11 * d2 - v21 * d1) * z i₂ = b
          rw [ht1, ht2, hRz, hev_split z a b]
          dsimp only [R]; ring
      right_inv := fun ⟨a', r3⟩ => by
        let d1 := (a' i₁ - R x a') - (r3 - R z a')
        let d2 := (a' i₂ - R y a') - (r3 - R z a')
        let t1 := Δ⁻¹ * (d1 * v22 - d2 * v12)
        let t2 := Δ⁻¹ * (v11 * d2 - v21 * d1)
        let a := Function.update (Function.update a' i₁ t1) i₂ t2
        let b := r3 - R z a' - t1 * z i₁ - t2 * z i₂
        have hRx : R x a = R x a' := hR_upd x a' t1 t2
        have hRy : R y a = R y a' := hR_upd y a' t1 t2
        have hRz : R z a = R z a' := hR_upd z a' t1 t2
        have ha1 : a i₁ = t1 := by
          dsimp only [a]; rw [Function.update_of_ne hne, Function.update_self]
        have ha2 : a i₂ = t2 := by
          dsimp only [a]; rw [Function.update_self]
        have heq1 : t1 * v11 + t2 * v12 = d1 := by
          have hmul : Δ * (t1 * v11 + t2 * v12) = Δ * d1 := by
            have h1 : Δ * t1 = d1 * v22 - d2 * v12 := by
              dsimp only [t1]; rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
            have h2 : Δ * t2 = v11 * d2 - v21 * d1 := by
              dsimp only [t2]; rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
            dsimp only [Δ]
            linear_combination v11 * h1 + v12 * h2
          exact mul_left_cancel₀ hΔ hmul
        have heq2 : t1 * v21 + t2 * v22 = d2 := by
          have hmul : Δ * (t1 * v21 + t2 * v22) = Δ * d2 := by
            have h1 : Δ * t1 = d1 * v22 - d2 * v12 := by
              dsimp only [t1]; rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
            have h2 : Δ * t2 = v11 * d2 - v21 * d1 := by
              dsimp only [t2]; rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
            dsimp only [Δ]
            linear_combination v21 * h1 + v22 * h2
          exact mul_left_cancel₀ hΔ hmul
        have hz : ev z (a, b) = r3 := by
          rw [hev_split z a b, ha1, ha2, hRz]; dsimp only [b, R]; ring
        have hx : ev x (a, b) = a' i₁ := by
          rw [hev_split x a b, ha1, ha2, hRx]
          dsimp only [b, d1, R, v11, v12] at heq1 ⊢
          linear_combination heq1
        have hy : ev y (a, b) = a' i₂ := by
          rw [hev_split y a b, ha1, ha2, hRy]
          dsimp only [b, d2, R, v21, v22] at heq2 ⊢
          linear_combination heq2
        refine Prod.ext ?_ hz
        funext i
        by_cases h2 : i = i₂
        · subst h2; simp only [Function.update_self]; exact hy
        · by_cases h1 : i = i₁
          · subst h1
            simp only [Function.update_of_ne h2, Function.update_self]
            exact hx
          · simp only [Function.update_of_ne h2, Function.update_of_ne h1] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y * I h z) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p,
        ((1 : ℤ) - if q.1 i₁ = 0 then (p : ℤ) else 0) *
          ((1 : ℤ) - if q.1 i₂ = 0 then (p : ℤ) else 0) *
          ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne]
  rw [hrew, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a' _
  dsimp only
  trans (((1 : ℤ) - if a' i₁ = 0 then (p : ℤ) else 0) *
      ((1 : ℤ) - if a' i₂ = 0 then (p : ℤ) else 0) *
      ∑ y : ZMod p, ((1 : ℤ) - if y = 0 then (p : ℤ) else 0))
  · symm; rw [Finset.mul_sum]
  · rw [sum_zmod_I, mul_zero]

private lemma solve_H1 :
    ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
      Green68.MeetsLinesInAtMost 2 A →
      let D := fun h : (Fin 4 → ZMod p) × ZMod p =>
        ∑ x ∈ A, ((1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0)
      (∑ h, D h ^ 3) = -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) ^ 5 * (A.card : ℤ) := by
  intro p _ A hcap D
  have hexp : ∀ h : (Fin 4 → ZMod p) × ZMod p,
      D h ^ 3 = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, I h x * I h y * I h z := by
    intro h
    dsimp only [D, I, ev]
    rw [pow_three, ← mul_assoc, sum_mul_sum, sum_mul]
    apply sum_congr rfl; intro x _
    rw [sum_mul]
    apply sum_congr rfl; intro y _
    rw [mul_sum]
    rfl
  simp_rw [hexp]
  rw [sum_comm]
  have hinner : ∀ x ∈ A,
      (∑ h : (Fin 4 → ZMod p) × ZMod p, ∑ y ∈ A, ∑ z ∈ A, I h x * I h y * I h z) =
        -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) ^ 5 := by
    intro x hx
    rw [sum_comm]
    have hstep : ∀ y ∈ A,
        (∑ h : (Fin 4 → ZMod p) × ZMod p, ∑ z ∈ A, I h x * I h y * I h z) =
          if y = x then -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) ^ 5 else 0 := by
      intro y hy
      rw [sum_comm]
      by_cases hyx : y = x
      · rw [hyx, if_pos rfl, ← add_sum_erase _ _ hx]
        have hrest : (∑ z ∈ A.erase x, ∑ h : (Fin 4 → ZMod p) × ZMod p,
            I h x * I h x * I h z) = 0 := by
          apply sum_eq_zero
          intro z hz
          exact sum_two_distinct p x z (mem_erase.mp hz).1.symm
        rw [hrest, add_zero, sum_triple_diag p x]
      · rw [if_neg hyx]
        apply sum_eq_zero
        intro z hz
        by_cases hzx : z = x
        · rw [hzx]
          have hcomm : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y * I h x) =
              ∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h y := by
            apply sum_congr rfl; intro h _; ring
          rw [hcomm]
          exact sum_two_distinct p x y (Ne.symm hyx)
        · by_cases hzy : z = y
          · rw [hzy]
            have hcomm : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y * I h y) =
                ∑ h : (Fin 4 → ZMod p) × ZMod p, I h y * I h y * I h x := by
              apply sum_congr rfl; intro h _; ring
            rw [hcomm]
            exact sum_two_distinct p y x hyx
          · have hsub : ({x, y, z} : Finset (Fin 4 → ZMod p)) ⊆ A := by
              intro w hw
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption
            have hcard : ({x, y, z} : Finset (Fin 4 → ZMod p)).card = 3 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              · simp [Ne.symm hzy]
              · simp [Ne.symm hyx, Ne.symm hzx]
            have hnc := hcap {x, y, z} hsub hcard
            obtain ⟨i₁, i₂, hne, hdet⟩ :=
              exists_nondeg_pair p x y z (Ne.symm hyx) (Ne.symm hzx) (Ne.symm hzy) hnc
            exact sum_three_noncollinear p x y z i₁ i₂ hne hdet
    rw [sum_congr rfl hstep]
    simp [hx]
  rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul, mul_comm]

end OMA.P_Green68_R1_H2_R2_H1


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green68.green_68.variants.f_four_polynomial.R1.H2.R2.H2.lean (accepted Git blob 38b2bca5389b95081d1c525131f7156fd349febf)

-- Credit: @GusEllerm

namespace OMA.P_Green68_R1_H2_R2_H2

open Finset

private lemma geom_sum_eighth (K : ℕ) :
    (∑ k ∈ range K, ((1 : ℝ) / 8) ^ k) < 8 / 7 := by
  have h : (7 / 8 : ℝ) * ∑ k ∈ range K, ((1 : ℝ) / 8) ^ k = 1 - ((1 : ℝ) / 8) ^ K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hpos : (0 : ℝ) < ((1 : ℝ) / 8) ^ K := by positivity
  linarith

private lemma solve_H2 :
    ∀ {α : Type} (S : Finset α) (f : α → ℤ) (b : ℤ), 0 < b → b ≤ ∑ x ∈ S, f x →
      ∃ s : ℤ, 0 < s ∧
        b ^ 4 ≤ 32 * (S.card : ℤ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℤ) * s ^ 4 := by
  intro α S f b hb hsum
  classical
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp at hsum
    omega
  have hN_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS_ne)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  by_contra hno
  push Not at hno
  have hreal_bound : ∀ y : ℝ, 0 < y →
      ((S.filter fun x => y ≤ (f x : ℝ)).card : ℝ) ≤
        (b : ℝ) ^ 4 / (32 * (S.card : ℝ) ^ 3 * y ^ 4) := by
    intro y hy
    let s : ℤ := ⌈y⌉
    have hs_pos : 0 < s := Int.ceil_pos.mpr hy
    have hys : y ≤ (s : ℝ) := Int.le_ceil y
    have hfilt : (S.filter fun x => y ≤ (f x : ℝ)) = S.filter fun x => s ≤ f x := by
      ext x
      simp only [mem_filter, s, Int.ceil_le]
    have hlt_int : 32 * (S.card : ℤ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℤ) * s ^ 4 <
        b ^ 4 := hno s hs_pos
    have hlt_real : 32 * (S.card : ℝ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℝ) * (s : ℝ) ^ 4 <
        (b : ℝ) ^ 4 := by exact_mod_cast hlt_int
    have hpow : y ^ 4 ≤ (s : ℝ) ^ 4 := by gcongr
    have hle1 : 32 * (S.card : ℝ) ^ 3 * ((S.filter fun x => y ≤ (f x : ℝ)).card : ℝ) * y ^ 4 ≤
        (b : ℝ) ^ 4 := by
      rw [hfilt]
      have hcard_nn : (0 : ℝ) ≤ ((S.filter fun x => s ≤ f x).card : ℝ) := Nat.cast_nonneg _
      have hmul : 32 * (S.card : ℝ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℝ) * y ^ 4 ≤
          32 * (S.card : ℝ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℝ) * (s : ℝ) ^ 4 := by
        gcongr
      linarith
    have hden_pos : (0 : ℝ) < 32 * (S.card : ℝ) ^ 3 * y ^ 4 := by positivity
    rw [le_div_iff₀ hden_pos]
    linarith
  let t : ℝ := 2 * (b : ℝ) / (3 * (S.card : ℝ))
  have ht_pos : 0 < t := by positivity
  let M : ℤ := S.sup' hS_ne f
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (M : ℝ) < (2 : ℝ) ^ K * t := by
    have hdiv : ∃ K : ℕ, (M : ℝ) / t < (2 : ℝ) ^ K := by
      obtain ⟨K, hK'⟩ := exists_nat_gt ((M : ℝ) / t)
      refine ⟨K, lt_of_lt_of_le hK' ?_⟩
      have hnat : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    obtain ⟨K, hK'⟩ := hdiv
    exact ⟨K, (div_lt_iff₀ ht_pos).mp hK'⟩
  have hbelow : (∑ x ∈ S.filter (fun x => (f x : ℝ) < t), (f x : ℝ)) ≤ 2 * (b : ℝ) / 3 := by
    calc
      (∑ x ∈ S.filter (fun x => (f x : ℝ) < t), (f x : ℝ))
          ≤ ∑ _x ∈ S.filter (fun x => (f x : ℝ) < t), t :=
        sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2
      _ = ((S.filter (fun x => (f x : ℝ) < t)).card : ℝ) * t := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * t := by
        gcongr
        exact filter_subset _ _
      _ = 2 * (b : ℝ) / 3 := by
        dsimp only [t]
        field_simp
  have habove_ge : (b : ℝ) / 3 ≤ ∑ x ∈ S.filter (fun x => t ≤ (f x : ℝ)), (f x : ℝ) := by
    have hsplit : (∑ x ∈ S, (f x : ℝ)) =
        (∑ x ∈ S.filter (fun x => t ≤ (f x : ℝ)), (f x : ℝ)) +
          ∑ x ∈ S.filter (fun x => (f x : ℝ) < t), (f x : ℝ) := by
      have h := sum_filter_add_sum_filter_not S (fun x => t ≤ (f x : ℝ)) (fun x => (f x : ℝ))
      simpa only [not_le] using h.symm
    have hsum_r : (b : ℝ) ≤ ∑ x ∈ S, (f x : ℝ) := by exact_mod_cast hsum
    linarith
  let shell (k : ℕ) : Finset α :=
    S.filter (fun x => (2 : ℝ) ^ k * t ≤ (f x : ℝ) ∧ (f x : ℝ) < (2 : ℝ) ^ (k + 1) * t)
  have hpart : S.filter (fun x => t ≤ (f x : ℝ)) = (range K).biUnion shell := by
    ext x
    simp only [mem_filter, mem_biUnion, mem_range, shell]
    constructor
    · rintro ⟨hxS, hxt⟩
      have hxM : (f x : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_sup' f hxS
      have hxK : (f x : ℝ) < (2 : ℝ) ^ K * t := lt_of_le_of_lt hxM hK
      have hex_k : ∃ k : ℕ, (f x : ℝ) < (2 : ℝ) ^ k * t := ⟨K, hxK⟩
      let m := Nat.find hex_k
      have hm_lt : (f x : ℝ) < (2 : ℝ) ^ m * t := Nat.find_spec hex_k
      have hm_le : m ≤ K := Nat.find_min' hex_k hxK
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, pow_zero, one_mul] at hm_lt
        linarith
      refine ⟨m - 1, by omega, hxS, ?_, ?_⟩
      · have hnot := Nat.find_min hex_k (show m - 1 < m by omega)
        push Not at hnot
        exact hnot
      · rwa [show m - 1 + 1 = m by omega]
    · rintro ⟨k, _, hxS, hge, _⟩
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact ⟨hxS, le_trans (by nlinarith) hge⟩
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ) shell := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_filter.mp hx1).2
    have h2 := (mem_filter.mp hx2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ (k₁ + 1) * t ≤ (2 : ℝ) ^ k₂ * t := by gcongr
      linarith
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ (k₂ + 1) * t ≤ (2 : ℝ) ^ k₁ * t := by gcongr
      linarith
  have habove_le : (∑ x ∈ S.filter (fun x => t ≤ (f x : ℝ)), (f x : ℝ)) ≤
      (27 / 128 : ℝ) * (b : ℝ) * ∑ k ∈ range K, ((1 : ℝ) / 8) ^ k := by
    rw [hpart, sum_biUnion hdisj, mul_sum]
    apply sum_le_sum
    intro k _
    have hsub : shell k ⊆ S.filter (fun x => (2 : ℝ) ^ k * t ≤ (f x : ℝ)) := by
      intro x hx
      have hx' := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx'.1, hx'.2.1⟩
    have hcard_le : ((shell k).card : ℝ) ≤
        (b : ℝ) ^ 4 / (32 * (S.card : ℝ) ^ 3 * ((2 : ℝ) ^ k * t) ^ 4) := by
      have hcard_nat : (shell k).card ≤
          (S.filter (fun x => (2 : ℝ) ^ k * t ≤ (f x : ℝ))).card := card_le_card hsub
      refine le_trans (Nat.cast_le.mpr hcard_nat) ?_
      exact hreal_bound ((2 : ℝ) ^ k * t) (by positivity)
    have hshell_sum : (∑ x ∈ shell k, (f x : ℝ)) ≤
        ((shell k).card : ℝ) * ((2 : ℝ) ^ (k + 1) * t) := by
      calc
        (∑ x ∈ shell k, (f x : ℝ))
            ≤ ∑ _x ∈ shell k, ((2 : ℝ) ^ (k + 1) * t) :=
          sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2.2
        _ = ((shell k).card : ℝ) * ((2 : ℝ) ^ (k + 1) * t) := by
          rw [sum_const, nsmul_eq_mul]
    refine le_trans hshell_sum ?_
    have hmul_le : ((shell k).card : ℝ) * ((2 : ℝ) ^ (k + 1) * t) ≤
        ((b : ℝ) ^ 4 / (32 * (S.card : ℝ) ^ 3 * ((2 : ℝ) ^ k * t) ^ 4)) *
          ((2 : ℝ) ^ (k + 1) * t) := by gcongr
    refine le_trans hmul_le ?_
    have hident :
        ((b : ℝ) ^ 4 / (32 * (S.card : ℝ) ^ 3 * ((2 : ℝ) ^ k * t) ^ 4)) *
          ((2 : ℝ) ^ (k + 1) * t) =
        (27 / 128 : ℝ) * (b : ℝ) * ((1 : ℝ) / 8) ^ k := by
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h8k : ((1 : ℝ) / 8) ^ k = ((2 : ℝ) ^ k)⁻¹ ^ 3 := by
        calc
          ((1 : ℝ) / 8) ^ k = ((2 : ℝ)⁻¹ ^ 3) ^ k := by norm_num
          _ = ((2 : ℝ)⁻¹) ^ (k * 3) := by rw [← pow_mul, mul_comm]
          _ = ((2 : ℝ) ^ k)⁻¹ ^ 3 := by rw [pow_mul, inv_pow]
      rw [h8k]
      dsimp only [t]
      field_simp
      ring
    exact le_of_eq hident
  have hgeom := geom_sum_eighth K
  have hstrict : (27 / 128 : ℝ) * (b : ℝ) * (∑ k ∈ range K, ((1 : ℝ) / 8) ^ k) <
      (27 / 128 : ℝ) * (b : ℝ) * (8 / 7) := by
    have hpos : (0 : ℝ) < (27 / 128 : ℝ) * (b : ℝ) := by positivity
    exact mul_lt_mul_of_pos_left hgeom hpos
  linarith

end OMA.P_Green68_R1_H2_R2_H2


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green68.green_68.variants.f_four_polynomial.R1.H2.R2.H3.lean (accepted Git blob 12babe8bc4342dd4de7acf0de881063fcfd41e49)

-- Credit: @GusEllerm

namespace OMA.P_Green68_R1_H2_R2_H3

open Finset

private def ev {p : ℕ} (x : Fin 4 → ZMod p) (h : (Fin 4 → ZMod p) × ZMod p) : ZMod p :=
  (∑ i : Fin 4, h.1 i * x i) + h.2

private def I {p : ℕ} (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) : ℤ :=
  (1 : ℤ) - if ev x h = 0 then (p : ℤ) else 0

private lemma sum_zmod_I (p : ℕ) [Fact p.Prime] :
    (∑ c : ZMod p, ((1 : ℤ) - if c = 0 then (p : ℤ) else 0)) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card]
  have h0 : (∑ c : ZMod p, if c = 0 then (p : ℤ) else 0) = (p : ℤ) := by
    simp
  rw [h0]
  simp

private lemma sum_zmod_I_sq (p : ℕ) [Fact p.Prime] :
    (∑ c : ZMod p, ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 2) = (p : ℤ) * ((p : ℤ) - 1) := by
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  have hrest : (∑ c ∈ univ.erase (0 : ZMod p), ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 2) =
      (p : ℤ) - 1 := by
    have hpt : ∀ c ∈ univ.erase (0 : ZMod p),
        ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 2 = 1 := by
      intro c hc
      have hne : c ≠ 0 := (mem_erase.mp hc).1
      simp [hne]
    rw [sum_congr rfl hpt, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have hp : 1 ≤ p := Nat.Prime.one_le Fact.out
    simp only [nsmul_eq_mul, mul_one]
    omega
  rw [hrest]
  simp only [↓reduceIte]
  ring

private lemma sum_diag (p : ℕ) [Fact p.Prime] (x : Fin 4 → ZMod p) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x) = (p : ℤ) ^ 5 * ((p : ℤ) - 1) := by
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h => (h.1, ev x h)
      invFun := fun q => (q.1, q.2 - ∑ i : Fin 4, q.1 i * x i)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> simp [ev]
      right_inv := fun ⟨a, c⟩ => by
        ext <;> simp [ev] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p, ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) ^ 2 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk, sq]
  rw [hrew, Fintype.sum_prod_type]
  dsimp only
  simp_rw [sum_zmod_I_sq]
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  ring

private lemma sum_off_diag (p : ℕ) [Fact p.Prime] (x y : Fin 4 → ZMod p) (hxy : x ≠ y) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y) = 0 := by
  have hex : ∃ i₀ : Fin 4, x i₀ ≠ y i₀ := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let d : ZMod p := x i₀ - y i₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hi₀
  let Sx (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ univ.erase i₀, a i * x i
  let Sy (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ univ.erase i₀, a i * y i
  have hev_x : ∀ (a : Fin 4 → ZMod p) (b : ZMod p),
      ev x (a, b) = a i₀ * x i₀ + Sx a + b := by
    intro a b; unfold ev; rw [← add_sum_erase _ _ (mem_univ i₀)]
  have hev_y : ∀ (a : Fin 4 → ZMod p) (b : ZMod p),
      ev y (a, b) = a i₀ * y i₀ + Sy a + b := by
    intro a b; unfold ev; rw [← add_sum_erase _ _ (mem_univ i₀)]
  have hSx_upd : ∀ (a : Fin 4 → ZMod p) (t : ZMod p), Sx (Function.update a i₀ t) = Sx a := by
    intro a t
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  have hSy_upd : ∀ (a : Fin 4 → ZMod p) (t : ZMod p), Sy (Function.update a i₀ t) = Sy a := by
    intro a t
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h => (Function.update h.1 i₀ (ev x h), ev y h)
      invFun := fun q =>
        let t := d⁻¹ * ((q.1 i₀ - Sx q.1) - (q.2 - Sy q.1))
        (Function.update q.1 i₀ t, q.2 - Sy q.1 - t * y i₀)
      left_inv := fun ⟨a, b⟩ => by
        let a' := Function.update a i₀ (ev x (a, b))
        have h1 : Sx a' = Sx a := hSx_upd a _
        have h2 : Sy a' = Sy a := hSy_upd a _
        have ht : d⁻¹ * ((a' i₀ - Sx a') - (ev y (a, b) - Sy a')) = a i₀ := by
          have ha' : a' i₀ = ev x (a, b) := Function.update_self i₀ _ a
          rw [ha', h1, h2, hev_x a b, hev_y a b]
          have hsub : (a i₀ * x i₀ + Sx a + b - Sx a) - (a i₀ * y i₀ + Sy a + b - Sy a) =
              d * a i₀ := by
            dsimp only [d]; ring
          rw [hsub, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        refine Prod.ext ?_ ?_
        · funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [Function.update_self]
            dsimp only [a'] at ht
            simpa only [Function.update_self] using ht
          · simp [Function.update_of_ne hi]
        · change ev y (a, b) - Sy a' -
              d⁻¹ * ((a' i₀ - Sx a') - (ev y (a, b) - Sy a')) * y i₀ = b
          rw [ht, h2, hev_y a b]
          ring
      right_inv := fun ⟨a', v⟩ => by
        let t := d⁻¹ * ((a' i₀ - Sx a') - (v - Sy a'))
        let a := Function.update a' i₀ t
        let b := v - Sy a' - t * y i₀
        have h1 : Sx a = Sx a' := hSx_upd a' t
        have h2 : Sy a = Sy a' := hSy_upd a' t
        have ha : a i₀ = t := Function.update_self i₀ t a'
        have hv : ev y (a, b) = v := by
          rw [hev_y a b, ha, h2]
          dsimp only [b]; ring
        have hu : ev x (a, b) = a' i₀ := by
          rw [hev_x a b, ha, h1]
          have hmul : t * d = (a' i₀ - Sx a') - (v - Sy a') := by
            dsimp only [t]
            rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
          dsimp only [b, d] at hmul ⊢
          linear_combination hmul
        refine Prod.ext ?_ hv
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self]
          exact hu
        · simp [Function.update_of_ne hi] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p,
        ((1 : ℤ) - if q.1 i₀ = 0 then (p : ℤ) else 0) *
          ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk, Function.update_self]
  rw [hrew, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a' _
  dsimp only
  trans (((1 : ℤ) - if a' i₀ = 0 then (p : ℤ) else 0) *
      ∑ y : ZMod p, ((1 : ℤ) - if y = 0 then (p : ℤ) else 0))
  · symm; rw [Finset.mul_sum]
  · rw [sum_zmod_I, mul_zero]

private lemma solve_H3 :
    ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin 4 → ZMod p)),
      let D := fun h : (Fin 4 → ZMod p) × ZMod p =>
        ∑ x ∈ X, ((1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0)
      (∑ h, D h ^ 2) = (X.card : ℤ) * ((p : ℤ) ^ 5 * ((p : ℤ) - 1)) := by
  intro p _ X D
  have hexp : ∀ h : (Fin 4 → ZMod p) × ZMod p,
      D h ^ 2 = ∑ x ∈ X, ∑ y ∈ X, I h x * I h y := by
    intro h
    dsimp only [D, I, ev]
    rw [sq, sum_mul_sum]
    rfl
  simp_rw [hexp]
  rw [sum_comm]
  have hinner : ∀ x ∈ X,
      (∑ h : (Fin 4 → ZMod p) × ZMod p, ∑ y ∈ X, I h x * I h y) =
        (p : ℤ) ^ 5 * ((p : ℤ) - 1) := by
    intro x hx
    rw [sum_comm]
    rw [← add_sum_erase _ _ hx]
    have hrest : (∑ y ∈ X.erase x, ∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y) = 0 := by
      apply sum_eq_zero
      intro y hy
      exact sum_off_diag p x y (mem_erase.mp hy).1.symm
    rw [hrest, add_zero, sum_diag p x]
  rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul]

end OMA.P_Green68_R1_H2_R2_H3




namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3
open Finset
open scoped Classical
open OMA.Green68DiffuseHelpers

/-- The actual nonconcentration inequality of positive good bands.
This leaf is independently meaningful and has a proof. -/
def H1 : Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)),
    Green68.MeetsLinesInAtMost 2 A →
    ∀ t:ℤ,0<t →
      let I := fun (h:(Fin 4→ZMod p)×ZMod p) (x:Fin 4→ZMod p) =>
        (1:ℤ)-if (∑ i:Fin 4,h.1 i*x i)+h.2=0 then (p:ℤ) else 0
      let D := fun h=>∑ x∈A,I h x
      let R := fun t:ℤ=>univ.filter fun h=>t≤D h∧D h<2*t
      (p:ℤ)^3*(A.card:ℤ)^2≤64*((R t).card:ℤ)*t^2 →
      (A.card:ℤ)^2≤384*(p:ℤ)^3*t →
      ∀ z:(ZMod p×(Fin 4→ZMod p)),z≠0 →
        ((R t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card*A.card
          ≤1280*p^2*(R t).card

def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → 2 * (p : ℤ)^2 ≤ (A.card : ℤ) →
    let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
    let D := fun h => ∑ x ∈ A, I h x
    let P := (p : ℤ)^3 * (A.card : ℤ)^2
    let R := fun t : ℤ => univ.filter fun h => t ≤ D h ∧ D h < 2*t
    let good := fun t : ℤ => 1 ≤ t ∧ t ≤ (A.card : ℤ) ∧ P ≤ 64 * ((R t).card : ℤ) * t^2
    ∀ t : ℤ, good t → (∀ u : ℤ, good u → u ≤ t) →
      (A.card : ℤ)^2 ≤ 384 * (p : ℤ)^3 * t →
      (p : ℤ) * (A.card : ℤ) ≤ 73728 * t^2 →
      (∀ z : (ZMod p × (Fin 4 → ZMod p)), z≠0 →
        (p:ℤ) * (((R t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card:ℤ)^j <
          ((R t).card:ℤ)^j) →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)


theorem concentration_power_bound (p n M m j:ℕ) (hM:0<M) (hj:0<j)
    (hconc:M^j≤p*m^j) (hcount:m*n≤1280*p^2*M) :
    n^j≤1280^j*p^(2*j+1) := by
  have hm:0 < m := by
    by_contra h
    have hzero:m=0:=by omega
    rw [hzero,zero_pow (by omega : j≠0),mul_zero] at hconc
    exact (not_le_of_gt (Nat.pow_pos hM (n:=j))) hconc
  have hmj:0 < m^j:=Nat.pow_pos hm
  have hpow:=Nat.pow_le_pow_left hcount j
  have hcalc : m^j*n^j ≤ m^j*(1280^j*p^(2*j+1)) := by
    calc
      _ = (m*n)^j := by rw [mul_pow]
      _ ≤ (1280*p^2*M)^j := hpow
      _ = (1280^j*p^(2*j))*M^j := by rw [mul_pow,mul_pow,←pow_mul]
      _ ≤ (1280^j*p^(2*j))*(p*m^j) := Nat.mul_le_mul_left _ hconc
      _ = _ := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left hcalc hmj


set_option maxHeartbeats 3000000 in
theorem mainAux :
    OMA.Green68DiffuseHelpers.OldCubicMoment →
    OMA.Green68DiffuseHelpers.OldWeakFourth →
    OMA.Green68DiffuseHelpers.OldSecondMoment → H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1.H2 := by
  intro moment level second count estimate j hj
  obtain ⟨L,hL,geometric⟩ := estimate j hj
  refine ⟨2+294912*L, ?_⟩
  intro p hp
  obtain ⟨A,ha,hA⟩ := realize_cap p
  rw [← ha]
  have onep : 1 ≤ p := hp.out.one_lt.le
  by_cases large : 2 * (p : ℤ)^2 ≤ (A.card : ℤ)
  · have b : (A.card : ℤ)^j ≤ (294912*(L : ℤ))^j*(p : ℤ)^(2*j+1) := by
        have hp2 : 2 ≤ (p : ℤ) := by have := hp.out.two_le; omega
        have pp : 0 < (p : ℤ) := by omega
        have nn : 0 < (A.card : ℤ) := by nlinarith
        let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
          (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
        let D := fun h => ∑ x ∈ A, I h x
        let P := (p : ℤ)^3 * (A.card : ℤ)^2
        have big : 0 < P := Int.mul_pos (Int.pow_pos pp) (Int.pow_pos nn)
        have upper (u) : D u ≤ (A.card : ℤ) := by
          calc
            _ ≤ ∑ _x ∈ A, (1 : ℤ) := by
              apply Finset.sum_le_sum
              intro x _
              unfold I
              split <;> omega
            _ = _ := by simp
        have d0 : D 0 = (1-(p : ℤ)) * (A.card : ℤ) := by
          simp [D, I, sub_mul, mul_comm]
        have mass := positive_mass D p A.card hp2 large d0 (moment p A hA)
        let R := fun t : ℤ => univ.filter fun h => t ≤ D h ∧ D h < 2*t
        have energy (u : ℤ) (hu : 0 < u) :
            ((R u).card : ℤ)*u^2 ≤ (p : ℤ)^6 * (A.card : ℤ) := by
          have hz : ((R u).card : ℤ)*u ≤ ∑ x ∈ A, ∑ h ∈ R u, I h x := by
            rw [Finset.sum_comm]
            calc
              _ = ∑ _h ∈ R u, u := by simp
              _ ≤ _ := Finset.sum_le_sum fun _ hh => (Finset.mem_filter.mp hh).2.1
          exact band_energy p A.card (R u).card u _ pp.le nn.le (by omega) hu hz
            (incidence_bound second p A (R u))
        obtain ⟨t,ht,hmax,hscale⟩ := find_band D A.card P ((p : ℤ)^6 * (A.card : ℤ))
          upper big nn mass energy
        have dim : (Fintype.card ((Fin 4 → ZMod p) × ZMod p) : ℤ) = (p : ℤ)^5 := by
          simp [ZMod.card, pow_succ]
        have scale : P*(A.card : ℤ) ≤ 384*((p : ℤ)^6 * (A.card : ℤ))*t := by
          linarith only [mass,hscale]
        have var := variance_scale D p A.card t hp2 large ht.1 dim (second p A)
          (moment p A hA) hscale
        by_cases hc : ∃ z : (ZMod p × (Fin 4 → ZMod p)), z≠0 ∧
          ((R t).card:ℤ)^j≤(p:ℤ)*(((R t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card:ℤ)^j
        · obtain ⟨z,hz,hc⟩:=hc
          have hnearNat : (R t).card^j≤
              p*((R t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card^j := by
            exact_mod_cast hc
          have hcount := count p A hA t (by omega : 0<t) ht.2.2
            (simplify_scale p A.card t pp nn scale) z hz
          have hM : 0<(R t).card := by
            by_contra hnM
            have heM:(R t).card=0:=by omega
            have hm:=ht.2.2
            rw [heM,Nat.cast_zero,mul_zero,zero_mul] at hm
            exact (not_le_of_gt big) hm
          have hnear := concentration_power_bound
            p A.card (R t).card
            ((R t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card
            j hM hj hnearNat hcount
          have hnearInt : (A.card:ℤ)^j≤(1280:ℤ)^j*(p:ℤ)^(2*j+1) := by exact_mod_cast hnear
          exact hnearInt.trans (mul_le_mul_of_nonneg_right
            (pow_mono_int (by decide) (by omega : (1280:ℤ)≤294912*(L:ℤ)) j)
            (Int.pow_nonneg pp.le))
        · push_neg at hc
          obtain ⟨B,hB,hBt,hX⟩ := geometric p A hA large t ht hmax
            (simplify_scale p A.card t pp nn scale) var hc
          have ht1 := ht.1
          have bm : 0 < (B.card : ℤ) := by
            by_contra b
            have e : (B.card : ℤ) = 0 := by omega
            rw [e, mul_zero, zero_mul] at hBt
            exact (not_le_of_gt big) hBt
          let F := fun x => ∑ h ∈ B, I h x
          have total : (B.card : ℤ) * t ≤ ∑ x ∈ A, F x := by
            unfold F
            rw [Finset.sum_comm]
            calc
              _ = ∑ _h ∈ B, t := by simp
              _ ≤ _ := Finset.sum_le_sum fun h hh => (Finset.mem_filter.mp (hB hh)).2.1
          obtain ⟨s,hs,tail⟩ := level A F _ (Int.mul_pos bm (by omega : 0 < t)) total
          let X := A.filter fun x => s ≤ F x
          refine combine_bounds p A.card B.card t s X.card L j pp nn bm hBt tail ?_
          by_cases high : (p : ℤ)^2 * (B.card : ℤ) < s^2
          · exact hX s hs high
          have hz : (X.card : ℤ) * s ≤ ∑ x ∈ X, F x := by
            calc
              _ = ∑ _x ∈ X, s := by simp
              _ ≤ _ := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
          have small := low_deviation p B.card X.card s (∑ x ∈ X, F x)
            pp.le bm.le (by omega) hs hz (incidence_bound second p X B) (by omega)
          exact lift_deviation p B.card X.card s L j (by omega) (by omega) (by omega) small
    have h : A.card^j ≤ (294912*L)^j*p^(2*j+1) := by exact_mod_cast b
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) j))
  · have e : A.card ≤ 2 * p^2 := by
      have e' : (A.card : ℤ) ≤ 2 * (p : ℤ)^2 := by omega
      exact_mod_cast e'
    have a := Nat.pow_le_pow_left e j
    rw [Nat.mul_pow, ← Nat.pow_mul] at a
    exact a.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) j)
      (Nat.pow_le_pow_right onep (by omega)))


theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1.H2 :=
  mainAux
    OMA.P_Green68_R1_H2_R2_H1.solve_H1
    OMA.P_Green68_R1_H2_R2_H2.solve_H2
    OMA.P_Green68_R1_H2_R2_H3.solve_H3


end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3
