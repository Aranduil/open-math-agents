import OMAReductions.R_zariski_cancellation_affine_three_space_R1_H1_R2

/-!
The slice theorem for locally nilpotent derivations of complex algebras.

For the subalgebra B of constants of D, evaluation at the slice intertwines
formal differentiation on B[X] with D. Its kernel is zero by descent on degree.
Conversely, integrate a polynomial representing D a and correct its constant
term to represent a. Local nilpotence makes this induction terminate.
-/

open Polynomial

private lemma hasPrimitive {B : Type} [CommRing B] [Algebra ℂ B] (p : B[X]) :
    ∃ q : B[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact ⟨u + v, map_add derivative u v⟩
  | monomial n a =>
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hu : IsUnit ((n : B) + 1) := by
      simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ B)
    obtain ⟨b, hb⟩ := hu.exists_left_inv
    exact ⟨monomial (n + 1) (a * b), by
      rw [derivative_monomial_succ, mul_assoc, hb, mul_one]⟩

theorem OMA.solution : OMA.R_zariski_cancellation_affine_three_space_R1_H1_R2.H1 := by
  intro A _ _ D s hnil hs
  let B : Subalgebra ℂ A :=
    { carrier := {x | D x = 0}
      add_mem' := fun {x y} hx hy => by
        change D (x + y) = 0
        rw [map_add, show D x = 0 from hx, show D y = 0 from hy, add_zero]
      mul_mem' := fun {x y} hx hy => by
        change D (x * y) = 0
        rw [D.leibniz, show D x = 0 from hx, show D y = 0 from hy,
          smul_zero, smul_zero, add_zero]
      algebraMap_mem' := fun r => D.map_algebraMap r }
  have hc (b : B) : D (algebraMap B A b) = 0 := b.property
  have intertwine (p : B[X]) : D (aeval s p) = aeval s (derivative p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | monomial n b =>
      rw [derivative_monomial, aeval_monomial, aeval_monomial, D.leibniz,
        hc, D.leibniz_pow, hs, smul_zero, add_zero, smul_eq_mul,
        smul_eq_mul, mul_one, nsmul_eq_mul, map_mul, map_natCast, mul_assoc]
  have hinj : Function.Injective (aeval s : B[X] →ₐ[B] A) := by
    let : IsAddTorsionFree B := .of_isTorsionFree ℂ B
    rw [injective_iff_map_eq_zero]
    intro p hp
    induction he : p.natDegree using Nat.strong_induction_on generalizing p with
    | h n ih =>
      have hd : derivative p = 0 := by
        by_cases h : p.natDegree = 0
        · exact derivative_of_natDegree_zero h
        · have hlt : p.derivative.natDegree < n := he ▸ natDegree_derivative_lt h
          exact ih _ hlt p.derivative (by rw [← intertwine, hp, map_zero]) rfl
      have hconst := eq_C_of_derivative_eq_zero hd
      have hz : p.coeff 0 = 0 := by
        apply Subtype.ext
        change algebraMap B A (p.coeff 0) = 0
        rw [← aeval_C s, ← hconst, hp]
      exact hconst.trans (by rw [hz, map_zero])
  have hsurj : Function.Surjective (aeval s : B[X] →ₐ[B] A) := by
    intro a
    obtain ⟨m, hm⟩ := hnil a
    induction m generalizing a with
    | zero =>
      change a = 0 at hm
      exact ⟨0, (map_zero _).trans hm.symm⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hm
      obtain ⟨p, hp⟩ := ih (D a) hm
      obtain ⟨q, hq⟩ := hasPrimitive p
      have hz : D (a - aeval s q) = 0 := by
        rw [map_sub, intertwine, hq, hp, sub_self]
      let b : B := ⟨a - aeval s q, hz⟩
      refine ⟨C b + q, ?_⟩
      rw [map_add, aeval_C]
      exact sub_add_cancel a (aeval s q)
  exact ⟨B, inferInstance, inferInstance,
    ⟨((AlgEquiv.ofBijective (aeval s : B[X] →ₐ[B] A) ⟨hinj, hsurj⟩).restrictScalars ℂ).symm⟩⟩
