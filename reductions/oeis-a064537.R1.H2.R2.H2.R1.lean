import OMAReductions.R_oeis_a064537_R1_H2_R2
import Mathlib

/-!
# A real geometric progression and four target intervals
Credit: @Zihanbubu. Source: https://oeis.org/A064537.
A two-step treatment of the exceptional orbits in the parent reduction.
An exceptional seed forces one real progression to remain inside four fixed
short intervals per period. The escape statement is open.
-/

namespace OMA.R_oeis_a064537_R1_H2_R2_H2_R1
open OMA.S_oeis_a064537

/-- A family of approximate geometric sequences can be shadowed uniformly. -/
def H1 : Prop :=
  ∀ z : ℕ → ℕ, (∀ j, 9*z (j+1)+8 ≤ 25*z j ∧ 25*z j ≤ 9*z (j+1)+40) →
    ∃ b : ℝ, ∀ j : ℕ, b*(25/9:ℝ)^j+1/2 ≤ z j ∧ (z j:ℝ) ≤ b*(25/9:ℝ)^j+5/2

/-- Escape from a periodic set of four short intervals modulo 100. -/
def H2 : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∀ r : ℕ, r < 4 → ∃ j : ℕ, ∀ y : ℕ,
    y % 4 = r → y % 25 ∈ ({8,13,15,20} : Finset ℕ) →
    ¬ (b*(25/9:ℝ)^j+1/2 ≤ y ∧ (y:ℝ) ≤ b*(25/9:ℝ)^j+5/2)

theorem shadow : H1 := by
  intro z hz
  let q : ℝ := 25/9
  have hq : 0 < q := by norm_num [q]
  let l (i : ℕ) := ((z i : ℝ)-5/2)/q^i
  let u (i : ℕ) := ((z i : ℝ)-1/2)/q^i
  have hl : Monotone l := by
    apply monotone_nat_of_le_succ
    intro i
    have h : 25*(z i:ℝ) ≤ 9*(z (i+1):ℝ)+40 := by exact_mod_cast (hz i).2
    unfold l
    rw [pow_succ', div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (le_div_iff₀ hq).2
    unfold q
    linarith
  have hu : Antitone u := by
    apply antitone_nat_of_succ_le
    intro i
    have h : 9*(z (i+1):ℝ)+8 ≤ 25*(z i:ℝ) := by exact_mod_cast (hz i).1
    unfold u
    rw [pow_succ', div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ hq).2
    unfold q
    linarith
  have same (i : ℕ) : l i ≤ u i := by
    unfold l u
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have all (i j : ℕ) : l i ≤ u j := by
    rcases le_total i j with h|h
    · exact (hl h).trans (same j)
    · exact (same i).trans (hu h)
  let b := sSup (Set.range l)
  have hb : BddAbove (Set.range l) := ⟨u 0, by
    rintro _ ⟨i,rfl⟩
    exact all i 0⟩
  refine ⟨b,fun i => ?_⟩
  have he : l i ≤ b := le_csSup hb (Set.mem_range_self i)
  have ha : b ≤ u i := by
    apply csSup_le (Set.range_nonempty l)
    rintro _ ⟨j,rfl⟩
    exact all j i
  have p : 0 < q^i := by positivity
  have h₁ := (le_div_iff₀ p).mp ha
  have h₂ := (div_le_iff₀ p).mp he
  change b*q^i+1/2 ≤ _ ∧ _ ≤ b*q^i+5/2
  constructor <;> linarith

/-- The interval constraints have no spurious infinite solutions. -/
theorem recover (h : ¬ H2) :
    let f := fun n : ℕ => if n%3 = 1 then 5*(n/3) else 5*(n/3)+3
    ∃ x : ℕ, ∀ j : ℕ, f^[j] x % 3 ≠ 0 := by
  let f := fun n : ℕ => if n%3 = 1 then 5*(n/3) else 5*(n/3)+3
  unfold H2 at h
  push Not at h
  obtain ⟨b,_,r,_,h⟩ := h
  choose z hz using h
  have lift (i : ℕ) : z i % 3 ≠ 0 ∧ f (z i) % 3 ≠ 0 ∧ f (f (z i)) = z (i+1) := by
    obtain ⟨h0,_,l,u⟩ := hz i
    obtain ⟨h1,hr,l',u'⟩ := hz (i+1)
    rw [pow_succ] at l' u'
    have hi : 25*z i ≤ 9*z (i+1) + 58 := by
      have e : 25*(z i:ℝ) ≤ 9*(z (i+1):ℝ)+58 := by linarith only [u,l']
      exact_mod_cast e
    have lo : 9*z (i+1) ≤ 25*z i + 10 := by
      have e : 9*(z (i+1):ℝ) ≤ 25*(z i:ℝ)+10 := by linarith only [l,u']
      exact_mod_cast e
    clear l u l' u'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    have dd : 25*z i = 9*z (i+1)+8 ∨ 25*z i = 9*z (i+1)+20 ∨
        25*z i = 9*z (i+1)+28 ∨ 25*z i = 9*z (i+1)+40 := by omega
    clear hr hi lo h0 h1
    unfold f
    split_ifs <;> omega
  have step (i : ℕ) : f^[2*i] (z 0) = z i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2*(i+1) = 2+2*i by omega, Function.iterate_add_apply, ih]
      exact (lift i).2.2
  refine ⟨z 0,?_⟩
  intro j
  change f^[j] (z 0) % 3 ≠ 0
  by_cases e : j % 2 = 0
  · rw [show j = 2*(j/2) by omega, step]
    exact (lift _).1
  · rw [show j = 2*(j/2)+1 by omega, Function.iterate_succ_apply', step]
    exact (lift _).2.1

theorem main : H1 → H2 → OMA.R_oeis_a064537_R1_H2_R2.H2 := by
  intro shadowing avoid
  let f (n : ℕ) := if n%3 = 1 then 5*(n/3) else 5*(n/3)+3
  let bad (n : ℕ) := ∀ j : ℕ, f^[j] n % 3 ≠ 0
  intro hi
  obtain ⟨x,hx⟩ := hi.nonempty
  change bad x at hx
  let w (i : ℕ) := f^[i] x
  have move (i : ℕ) : w (i+1) = f (w i) := Function.iterate_succ_apply' f i x
  have pair (i : ℕ) :
      (9*w (i+2)+8 ≤ 25*w i ∧ 25*w i ≤ 9*w (i+2)+40) ∧
      w (i+2) % 4 = w i % 4 ∧
      w (i+2) % 25 ∈ ({8,13,15,20} : Finset ℕ) := by
    have h0 : w i % 3 ≠ 0 := hx i
    have h1 : w (i+1) % 3 ≠ 0 := hx (i+1)
    have e := move i
    have g := move (i+1)
    rw [show i+1+1=i+2 by omega] at g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold f at e g
    split at e <;> split at g <;> omega
  let z (j : ℕ) := w (2*j+2)
  have h (j : ℕ) : 9*z (j+1)+8 ≤ 25*z j ∧ 25*z j ≤ 9*z (j+1)+40 := by
    unfold z
    rw [show 2*(j+1)+2 = 2*j+2+2 by omega]
    exact (pair _).1
  have same (j : ℕ) : z j % 4 = z 0 % 4 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine Eq.trans ?_ ih
      unfold z
      rw [show 2*(j+1)+2 = 2*j+2+2 by omega]
      exact (pair _).2.1
  obtain ⟨b,hb⟩ := shadowing z h
  have residue (j : ℕ) : z j % 25 ∈ ({8,13,15,20} : Finset ℕ) := (pair (2*j)).2.2
  have large : 1 ≤ b := by
    have m := residue 0
    simp at m
    have low : (8:ℝ) ≤ z 0 := by exact_mod_cast (show 8 ≤ z 0 by omega)
    have u := (hb 0).2
    rw [pow_zero,mul_one] at u
    linarith
  obtain ⟨j,hj⟩ := avoid b large (z 0 % 4) (Nat.mod_lt _ (by decide))
  exact (hj (z j) (same j) (residue j) (hb j)).elim

end OMA.R_oeis_a064537_R1_H2_R2_H2_R1
