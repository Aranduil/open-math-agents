import OMAReductions.R_oeis_a007850_R2_H1_R1

-- Reduction oeis-a007850.R2.H1.R1.H2.R1 of step oeis-a007850.R2.H1.R1.H2
-- Credit: @neurofoo
-- Source: https://oeis.org/A007850
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/30529 (via LTS Wiki)
-- Uses strip_largest and append_prime of @Pixelstorm44 (#30529)
-- on the odd core of @mushfique-dgist (#218131).

namespace OMA.R_oeis_a007850_R2_H1_R1_H2_R1

open OMA.S_oeis_a007850
open OMA.R_oeis_a007850_R2 hiding H1 H2 main

/- Write the odd core as x*p with largest prime p. Once the shorter
prefix x is fixed there is no search over p. With D the derivative of
x, (D*p+x)+1 = (q+1)*x*p forces the gap from D to the next multiple
of x to be (x+1)/p. The argument works for a general numerator D. -/
lemma forced_gap {x p D q : ℕ} (hx : 0 < x) (ox : Odd x) (op : Odd p)
    (hp : 3 ≤ p) (hq : 1 ≤ q) (eq : D*p + x + 1 = (q+1)*(x*p)) :
    x < D ∧ Even (x - D%x) ∧ (x - D%x)*p = x+1 := by
  rw [← Nat.mul_assoc] at eq
  have lt : D < (q+1)*x := by
    by_contra! bad
    have := Nat.mul_le_mul_right p bad
    omega
  let d := (q+1)*x - D
  have pos : 0 < d := Nat.sub_pos_of_lt lt
  have splitD : D + d = (q+1)*x := by unfold d; omega
  have link : d*p = x+1 := by
    have h := congrArg (fun a : ℕ => a*p) splitD
    change (D+d)*p = (q+1)*x*p at h
    rw [Nat.add_mul] at h
    omega
  have small : d < x := by
    have h := Nat.mul_le_mul_left d hp
    omega
  have ev : Even d := by
    rcases Nat.even_or_odd d with e|o
    · exact e
    · have h := Nat.odd_iff.mp (o.mul op)
      rw [link] at h
      have := Nat.odd_iff.mp ox
      omega
  have large : x < D := by
    have h := Nat.mul_le_mul_right x (show 2 ≤ q+1 by omega)
    omega
  have rest : D = x-d + x*q := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm q x] at splitD
    omega
  have rem : D%x = x-d := by
    rw [rest, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : x-d < x)]
  rw [show x - D%x = d by omega]
  exact ⟨large,ev,link⟩

/-- Exact test, including the multiplier threshold. Thus the sieve
discards no admissible prime and introduces no false unit gaps. -/
lemma prefix_iff {x p D : ℕ} (hx : 0 < x) (ox : Odd x) (op : Odd p) (hp : 3 ≤ p) :
    (∃ q : ℕ, 1 ≤ q ∧ D*p+x+1 = (q+1)*(x*p)) ↔
      x < D ∧ Even (x-D%x) ∧ (x-D%x)*p = x+1 := by
  constructor
  · rintro ⟨q,hq,eq⟩
    exact forced_gap hx ox op hp hq eq
  · rintro ⟨big,_,link⟩
    refine ⟨D/x,Nat.div_pos big.le hx,?_⟩
    have total : D + (x-D%x) = (D/x+1)*x := by
      have rem := Nat.mod_lt D hx
      have recov := Nat.mod_add_div D x
      rw [Nat.add_mul,one_mul,Nat.mul_comm (D/x) x]
      omega
    rw [Nat.add_assoc,← link,← Nat.add_mul,total,Nat.mul_assoc]

/-- Gap two forces a linear prime and a prefix congruent to one mod four. -/
def H1 : Prop :=
  ∀ x : ℕ, 0 < x → x % 4 = 1 → Squarefree x → x < arithDeriv x →
    x - arithDeriv x % x = 2 →
    let p := (x+1)/2
    let m := x*p
    (∀ r ∈ x.primeFactors, r < p) → p.Prime →
    ∀ u : ℕ, 0 < u → u < m → Even u → u ∣ m^2 - 1 →
      Even ((m^2 - 1)/u) → (m+u).Prime → ¬ (m+(m^2 - 1)/u).Prime

/-- For the other gaps, discard the prefix unless its gap divides x+1
and all its factors are below the forced prime, at most (x+1)/4. -/
def H2 : Prop :=
  ∀ x : ℕ, 0 < x → Odd x → Squarefree x → x < arithDeriv x →
    let d := x - arithDeriv x % x
    let p := (x+1)/d
    let m := x*p
    4 ≤ d → Even d → d ∣ x+1 → 4*p ≤ x+1 →
    (∀ r ∈ x.primeFactors, r < p) → p.Prime →
    ∀ u : ℕ, 0 < u → u < m → Even u → u ∣ m^2 - 1 →
      Even ((m^2 - 1)/u) → (m+u).Prime → ¬ (m+(m^2 - 1)/u).Prime

theorem main : H1 → H2 → OMA.R_oeis_a007850_R2_H1_R1.H2 := by
  intro linear short m hm om sf big gap card u v hu huv eu ev prod _ pu pv
  have hm1 : 1 < m :=
    Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega : 0 < m.primeFactors.card))
  have cut : u < m := by
    by_contra! bad
    have h := Nat.mul_le_mul bad (by omega : m ≤ v)
    rw [← pow_two] at h
    have : 0 < m^2 := by positivity
    omega
  have ud : u ∣ m^2 - 1 := ⟨v,prod.symm⟩
  have ve : (m^2 - 1)/u = v := by rw [← prod, Nat.mul_div_cancel_left _ hu]
  let q := arithDeriv m / m
  have hq : 1 ≤ q := Nat.div_pos (by omega : m ≤ arithDeriv m) hm
  have eq : arithDeriv m + 1 = (q+1)*m := by
    have rem := Nat.mod_lt (arithDeriv m) hm
    have recov := Nat.mod_add_div (arithDeriv m) m
    rw [Nat.add_mul,one_mul,Nat.mul_comm q m]
    unfold q
    omega
  obtain ⟨x,p,rfl,hx,hp,sx,top⟩ := strip_largest hm1 sf
  have ox : Odd x := by
    rcases Nat.even_or_odd x with e|o
    · exact False.elim ((Nat.not_even_iff_odd.mpr om) (e.mul_right p))
    · exact o
  have op : Odd p := by
    rcases Nat.even_or_odd p with e|o
    · exact False.elim ((Nat.not_even_iff_odd.mpr om) (e.mul_left x))
    · exact o
  have pmod := Nat.odd_iff.mp op
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [append_prime hx hp sf] at eq
  obtain ⟨large,ed,link⟩ := (prefix_iff (D := arithDeriv x) hx ox op hp3).mp ⟨q,hq,eq⟩
  let d := x - arithDeriv x % x
  change d*p = x+1 at link
  change Even d at ed
  have pos : 0 < d := by
    by_contra! bad
    rw [show d = 0 by omega, zero_mul] at link
    omega
  have uniq : (x+1)/d = p := by rw [← link,Nat.mul_div_cancel_left _ pos]
  have finish : ∀ f : ℕ, f = p →
      ((∀ r ∈ x.primeFactors, r < f) → f.Prime →
        ∀ a : ℕ, 0 < a → a < x*f → Even a → a ∣ (x*f)^2 - 1 →
          Even (((x*f)^2 - 1)/a) → (x*f+a).Prime → ¬ (x*f+((x*f)^2 - 1)/a).Prime) →
      False := by
    intro f hf check
    subst f
    have h := check top hp u hu cut eu ud
    rw [ve] at h
    exact h ev pu pv
  by_cases two : d = 2
  · rw [two] at link uniq
    exact finish _ uniq (linear x hx (by omega) sx large two)
  · have four : 4 ≤ d := by obtain ⟨i,hi⟩ := ed; omega
    have bound : 4*((x+1)/d) ≤ x+1 := by
      rw [uniq,← link]
      exact Nat.mul_le_mul_right p four
    exact finish _ uniq (short x hx ox sx large four ed ⟨p,link.symm⟩ bound)

end OMA.R_oeis_a007850_R2_H1_R1_H2_R1
