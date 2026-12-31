import OMAStatements.S_oeis_a193236
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
open OMA.S_oeis_a193236 PowerSeries Finset

variable {p : ℕ} {a b : PowerSeries (ZMod p)} {m : ℕ}

lemma factors (h : coeff m (a*b) ≠ 0) :
    ∃ i j : ℕ, (i:ZMod p) + j = m ∧ coeff i a ≠ 0 ∧ coeff j b ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨⟨i,j⟩,q,t⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,j,by rw [← Nat.cast_add,show i+j=m from mem_antidiagonal.mp q],
    left_ne_zero_of_mul t,right_ne_zero_of_mul t⟩

lemma strip [Fact p.Prime] (h : coeff m (a^p*b) ≠ 0) :
    ∃ j : ℕ, (j:ZMod p) = m ∧ coeff j b ≠ 0 := by
  obtain ⟨i,j,q,t,v⟩ := factors h
  have hp := (Fact.out : p.Prime).ne_zero
  have e : a^p = a.expand p hp := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f:=a) p hp).symm
  rw [e] at t
  have d : p ∣ i := by
    by_contra hn
    exact t (coeff_expand_of_not_dvd p hp _ hn)
  rw [(ZMod.natCast_eq_zero_iff i p).mpr d,zero_add] at q
  exact ⟨j,q,v⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a193236.main := by
  intro A S _ h g n
  let φ (p : ℕ) := map (Int.castRingHom (ZMod p))
  have inv (p) : φ p A ^ 3 * φ p S = 1 := by rw [← map_pow,← map_mul,g,map_one]
  -- At a nonzero term of S the shifted index 8m+1 is a nonzero square.
  have sqr {p m} (t : coeff m (φ p S) ≠ 0) :
      ∃ x : ZMod p, x ≠ 0 ∧ x^2 = 8*m+1 := by
    change (Int.castRingHom (ZMod p)) (coeff m S) ≠ 0 at t
    rw [h,map_sum] at t
    obtain ⟨k,_,e⟩ := exists_ne_zero_of_sum_ne_zero t
    split at e
    next q =>
      rw [map_mul,map_natCast] at e
      refine ⟨_,left_ne_zero_of_mul e,?_⟩
      have u : 2*m = k*(k+1) := q ▸ Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
      have y := congrArg (Nat.cast : ℕ → ZMod p) u
      push_cast at y ⊢
      linear_combination -4*y
    simp at e
  constructor
  · have e : ∀ x y z : ZMod 5, x≠0 → y≠0 → z≠0 → x^2+y^2+z^2≠0 := by decide
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_
    change coeff (5*n+4) (φ 5 A) = 0
    by_contra d
    have h5 := inv 5
    rw [show φ 5 A = (φ 5 A ^ 2)^5 * (φ 5 S * (φ 5 S * φ 5 S)) by grind] at d
    obtain ⟨m,u,r⟩ := strip d
    obtain ⟨i,j,v,t,w⟩ := factors r
    obtain ⟨k,l,f,b,c⟩ := factors w
    obtain ⟨x,hx,X⟩ := sqr t
    obtain ⟨y,hy,Y⟩ := sqr b
    obtain ⟨z,hz,Z⟩ := sqr c
    apply e _ _ _ hx hy hz
    rw [X,Y,Z]
    push_cast at u
    rw [u] at v
    grind
  · have e : ∀ x y : ZMod 7, x≠0 → y≠0 → x^2+y^2≠0 := by decide
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
    change coeff (7*n+5) (φ 7 A) = 0
    by_contra d
    have h7 := inv 7
    rw [show φ 7 A = (φ 7 A)^7 * (φ 7 S * φ 7 S) by grind] at d
    obtain ⟨m,u,r⟩ := strip d
    obtain ⟨i,j,v,t,w⟩ := factors r
    obtain ⟨x,hx,X⟩ := sqr t
    obtain ⟨y,hy,Y⟩ := sqr w
    apply e _ _ hx hy
    rw [X,Y]
    push_cast at u
    grind
