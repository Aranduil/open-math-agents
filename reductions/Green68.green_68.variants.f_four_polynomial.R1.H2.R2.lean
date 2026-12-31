import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1

-- Reduction Green68.green_68.variants.f_four_polynomial.R1.H2.R2 of step Green68.green_68.variants.f_four_polynomial.R1.H2
-- Credit: @eetswa7

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2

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
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A →
    let D := fun h : (Fin 4 → ZMod p) × ZMod p =>
      ∑ x ∈ A, ((1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0)
    (∑ h, D h ^ 3) = -((p : ℤ)-1) * ((p : ℤ)-2) * (p : ℤ)^5 * (A.card : ℤ)

/-- A finite weak fourth moment controls the sum, with an absolute constant. -/
def H2 : Prop :=
  ∀ {α : Type} (S : Finset α) (f : α → ℤ) (b : ℤ), 0 < b → b ≤ ∑ x ∈ S, f x →
    ∃ s : ℤ, 0 < s ∧
      b^4 ≤ 32 * (S.card : ℤ)^3 * ((S.filter fun x => s ≤ f x).card : ℤ) * s^4

/-- Orthogonality of the incidence columns, expressed as a second moment.
This controls small deviations and forces the highest band to be high. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin 4 → ZMod p)),
    let D := fun h : (Fin 4 → ZMod p) × ZMod p =>
      ∑ x ∈ X, ((1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0)
    (∑ h, D h^2) = (X.card : ℤ) * ((p : ℤ)^5 * ((p : ℤ)-1))

/-- The geometric input. Select a subfamily with controlled positive deviations
on the cap at the largest scale carrying sufficient deficit mass. Only
large deviations beyond the elementary incidence bound are needed. -/
def H4 : Prop :=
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
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)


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
theorem incidence_bound (second : H3) (p : ℕ) [Fact p.Prime]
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1.H2 := by
  intro moment level second estimate j hj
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
        obtain ⟨B,hB,hBt,hX⟩ := geometric p A hA large t ht hmax
          (simplify_scale p A.card t pp nn scale) var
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

end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2
