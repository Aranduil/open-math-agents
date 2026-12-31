import OMAStatements.S_oeis_a088254

/-!
A088254 via gaps of four. In contrast to #403790, this produces
non-twin terms. With x = p+2 the third polynomial is x^3-x+1.
H1 is an open special case of Schinzel's hypothesis H for two
linear polynomials and a monic cubic. For a monic cubic the absence
of integer roots suffices for irreducibility over the rationals.
H2 and H3 verify the global and local polynomial conditions.
-/

namespace OMA.R_oeis_a088254_R2
open Finset

def H1 : Prop :=
  ∀ h a b c : ℕ, 0 < h →
    (∀ z : ℤ, z^3 + a*z^2 + b*z + c ≠ 0) →
    (∀ l : ℕ, l.Prime → ∃ n : ℕ, ¬ l ∣ n*(n+h)*(n^3+a*n^2+b*n+c)) →
    Set.Infinite {n : ℕ | n.Prime ∧ (n+h).Prime ∧ (n^3+a*n^2+b*n+c).Prime}

def H2 : Prop := ∀ z : ℤ, z^3 + 6*z^2 + 11*z + 7 ≠ 0

def H3 : Prop :=
  ∀ l : ℕ, l.Prime → ∃ n : ℕ, ¬ l ∣ n*(n+4)*(n^3+6*n^2+11*n+7)

theorem H2_holds : H2 := by
  intro z
  rcases Int.even_or_odd z with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · have e : (t+t)^3 + 6*(t+t)^2 + 11*(t+t) + 7 =
        2*(4*t^3+12*t^2+11*t+3)+1 := by ring
    omega
  · have e : (2*t+1)^3 + 6*(2*t+1)^2 + 11*(2*t+1) + 7 =
        2*(4*t^3+18*t^2+26*t+12)+1 := by ring
    omega

theorem H3_holds : H3 := by
  intro l hl
  by_contra! all
  have d : l ∣ Nat.gcd 125 732 := Nat.dvd_gcd (all 1) (all 2)
  exact hl.not_dvd_one (by simpa using d)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a088254.main := by
  intro sch root localCond
  have inf := sch 4 6 11 7 (by decide) (by simpa [H2] using root) localCond
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hp,large⟩ := inf.exists_gt (B+3)
  obtain ⟨prime,last,cubic⟩ := hp
  have a := prime.eq_two_or_odd.resolve_left (by omega)
  have b : ¬ 3 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp d
    omega
  have c : ¬ 3 ∣ p+4 := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) last).mp d
    omega
  refine ⟨p,⟨prime,p+4,last,by omega,?_,?_⟩,by omega⟩
  · intro m l u pr
    have odd := pr.eq_two_or_odd.resolve_left (by omega)
    have eq : m = p+2 := by omega
    have bp : p % 3 ≠ 0 := fun e => b (Nat.dvd_of_mod_eq_zero e)
    have cp : (p+4) % 3 ≠ 0 := fun e => c (Nat.dvd_of_mod_eq_zero e)
    have dv : 3 ∣ m := by
      apply Nat.dvd_of_mod_eq_zero
      rw [eq,Nat.add_mod]
      rw [Nat.add_mod] at cp
      rcases show p % 3 = 1 ∨ p % 3 = 2 by omega with h|h
      · rw [h]
      · rw [h] at cp; exact False.elim (cp (by decide))
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp dv
    omega
  · have eq : Ioo p (p+4) = {p+1,p+2,p+3} := by
      ext x
      simp only [mem_Ioo,mem_insert,mem_singleton]
      omega
    rw [eq,prod_insert (by simp),prod_insert (by simp),prod_singleton]
    convert cubic using 1
    ring

end OMA.R_oeis_a088254_R2
