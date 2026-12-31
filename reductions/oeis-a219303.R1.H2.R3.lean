import OMAReductions.R_oeis_a219303_R1
import Mathlib

/-
# Bounded return to a common interval and descent through preimages

Credit: @retiredrats
Source: https://oeis.org/A219303

We work with a common interval rather than requiring a return below
each individual seed. For example 355 enters the 1927 cycle from
below. We verify every excursion from [0,524288), including its height.
For the tail, two ways to descend are available. Besides a drop on the
orbit itself, ANY factorization of ANY iterate can give a smaller
preimage in the same basin. A quadratic test also discards whole bands
of starting points. The residual assertion asks for a repetition.
-/

namespace OMA.R_oeis_a219303_R1_H2_R3
open OMA.S_oeis_a219303

/-- Every possible first step from below 2^19 returns to that interval.
The prefix before its return is bounded uniformly. -/
def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 724 → r ≤ 2*q →
    ∃ k : ℕ, g^[k] (q*r) < 524288 ∧ ∀ j < k, g^[j] (q*r) ≤ 17532745472

/-- Descending strips between adjacent squares. -/
def H2 : Prop :=
  ∀ m r d : ℕ, m+1 < r → r ≤ 2*m →
    (m+d)^2 ≤ m*r → m*r ≤ (m+d)^2+(m-d+1) →
    g (g (m^2+r)) < m^2+r

/-- No downward step below the start, no smaller preimage of an
orbit point, and none of the quadratic strips. -/
def H3 : Prop :=
  ∀ m r : ℕ, 524288 ≤ m^2+r → m+1 < r → r ≤ 2*m →
    (∀ d : ℕ, (m+d)^2 ≤ m*r → (m+d)^2+(m-d+1) < m*r) →
    (∀ i : ℕ, m^2+r ≤ g^[i] (m^2+r)) →
    (∀ i a b : ℕ, g^[i] (m^2+r) = a*b → b ≤ 2*a → m^2+r ≤ a^2+b) →
    ∃ i j : ℕ, i < j ∧ g^[i] (m^2+r) = g^[j] (m^2+r)

lemma row {m r : ℕ} (h : r ≤ 2*m) : g (m^2+r) = m*r := by
  have sq : m = Nat.sqrt (m^2+r) := Nat.eq_sqrt.mpr ⟨by nlinarith,by nlinarith⟩
  rw [g,← sq,Nat.add_sub_cancel_left]

lemma coords (n : ℕ) : ∃ m r : ℕ, n = m^2+r ∧ r ≤ 2*m := by
  have lo := Nat.sqrt_le n
  have hi := Nat.lt_succ_sqrt n
  refine ⟨n.sqrt,n-n.sqrt^2,?_,?_⟩
  · exact (Nat.add_sub_of_le (by nlinarith)).symm
  · have : n ≤ n.sqrt^2+2*n.sqrt := by nlinarith
    omega

theorem finite_bound (exc : H1) (k n : ℕ) (small : n < 524288) :
    g^[k] n ≤ 17532745472 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => change n ≤ _;omega
    | succ j =>
      obtain ⟨m,r,rfl,hr⟩ := coords n
      have hm : m ≤ 724 := by
        by_contra! hi
        nlinarith
      rw [Function.iterate_succ_apply,row hr]
      obtain ⟨t,back,pre⟩ := exc m r hm hr
      rcases lt_or_ge j t with lt|le
      · exact pre j lt
      · rw [show j=j-t+t by omega,Function.iterate_add_apply]
        exact ih (j-t) (by omega) _ back

lemma transfer (x j : ℕ) (tail : ∃ B : ℕ, ∀ k : ℕ, g^[k] (g^[j] x) ≤ B) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] x ≤ B := by
  induction j generalizing x with
  | zero => exact tail
  | succ j ih =>
    rw [Function.iterate_succ_apply] at tail
    obtain ⟨B,h⟩ := ih (g x) tail
    refine ⟨max x B,?_⟩
    rintro (_|k)
    · exact le_max_left _ _
    · rw [Function.iterate_succ_apply]
      exact le_max_of_le_right (h k)

lemma repeats {x i j : ℕ} (lt : i < j) (h : g^[i] x = g^[j] x) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] x ≤ B := by
  refine ⟨(Finset.range j).sup (fun k => g^[k] x),?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k j with small|big
    · exact Finset.le_sup (f := fun k => g^[k] x) (Finset.mem_range.mpr small)
    · have e : g^[k] x = g^[k-j+i] x := by
        rw [Function.iterate_add_apply, h,← Function.iterate_add_apply,Nat.sub_add_cancel big]
      rw [e]
      exact ih _ (by omega)

theorem closed (exc : H1) (strip : H2) (rest : H3) (n : ℕ) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 524288
    · exact ⟨_,fun k => finite_bound exc k n small⟩
    by_contra bad
    have low (i : ℕ) : n ≤ g^[i] n := by
      by_contra! lt
      exact bad (transfer n i (ih _ lt))
    have pre (i a b : ℕ) (hit : g^[i] n = a*b) (size : b ≤ 2*a) : n ≤ a^2+b := by
      by_contra! lt
      obtain ⟨B,bnd⟩ := ih _ lt
      apply bad
      refine transfer n i ⟨B,fun k => ?_⟩
      rw [hit,← row size,← Function.iterate_succ_apply]
      exact bnd _
    obtain ⟨m,r,rfl,hr⟩ := coords n
    have step : m^2+r ≤ m*r := by simpa only [Function.iterate_one,row hr] using low 1
    have gap : m+1 < r := by
      by_contra! le
      rcases Nat.lt_or_eq_of_le le with lt|eq
      · have p := Nat.mul_le_mul_left m (Nat.le_of_lt_succ lt)
        have z : r=0 := by nlinarith
        rw [z,mul_zero] at step
        omega
      · rw [eq] at step
        nlinarith
    have bands (d : ℕ) (dlo : (m+d)^2 ≤ m*r) : (m+d)^2+(m-d+1) < m*r := by
      by_contra! e
      exact (Nat.not_lt_of_le (low 2)) (strip m r d gap hr dlo e)
    obtain ⟨i,j,lt,e⟩ := rest m r (by omega) gap hr bands low pre
    exact bad (repeats lt e)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a219303_R1.H2 := by
  intro a b c n _
  exact closed a b c n

end OMA.R_oeis_a219303_R1_H2_R3
