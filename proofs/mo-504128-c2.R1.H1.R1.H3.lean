import OMAReductions.R_mo_504128_c2_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

/-!
Twisting by a Jacobi symbol without a coprimality assumption on the moduli, selecting residue
classes by Dirichlet orthogonality, and bounding the proper prime powers by ψ − θ.
-/

section
open Finset DirichletCharacter
open scoped ArithmeticFunction

theorem OMA.solution : OMA.R_mo_504128_c2_R1_H1_R1.H3 := by
  intro m q t _ _ hl ho hs R hr B h
  have hT (χ : DirichletCharacter ℂ m) :
      ‖∑ n ∈ Icc 1 t, χ n * (jacobiSym n q * Λ n : ℂ)‖ ≤ B := by
    have val (n : ℕ) : χ (n : ZMod (m*q)).val * (jacobiSym (n : ZMod (m*q)).val q : ℂ)
        = χ n * jacobiSym n q := by
      rw [ZMod.val_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mul_right_mod n m q),
        jacobiSym.mod_left' (Int.natCast_modEq_iff.2 (Nat.mod_mul_left_mod n m q))]
    let ψ : DirichletCharacter ℂ (m*q) :=
      { toFun := fun x => χ x.val * jacobiSym x.val q
        map_one' := by simpa using val 1
        map_mul' := fun x y => by
          simpa [jacobiSym.mul_left, mul_mul_mul_comm] using val (x.val*y.val)
        map_nonunit' := fun x hx => by
          rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right,
            not_and'] at hx
          by_cases hc : x.val.Coprime q
          · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).1 (hx hc)), zero_mul]
          · rw [show jacobiSym x.val q = 0 from jacobiSym.eq_zero_iff_not_coprime.2 hc,
              Int.cast_zero, mul_zero] }
    have hv (n : ℕ) : ψ n = χ n * jacobiSym n q := val n
    simpa only [hv, mul_assoc] using h ψ fun heq => by
      obtain ⟨p, hp, hpq, hpm⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬ p ∣ m := by
        by_contra! hc
        have := prod_primes_dvd (s := q.primeFactors) m
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
          fun p hp => hc p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        rw [Nat.prod_primeFactors_of_squarefree hs] at this
        exact hl.not_ge (Nat.le_of_dvd (NeZero.pos m) this)
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod p)
        (by rw [ZMod.ringChar_zmod_n]; exact ho.ne_two_of_dvd_nat hpq)
      obtain ⟨r, rfl⟩ := hpq
      obtain ⟨n, hn, hn'⟩ := Nat.chineseRemainder
        ((hp.coprime_iff_not_dvd.2 hpm).mul_right (Nat.coprime_of_squarefree_mul hs)) b.val 1
      have hw := hv n
      rw [← ((ZMod.natCast_eq_natCast_iff ..).2 hn).trans (ZMod.natCast_zmod_val b),
        ← Int.cast_natCast (R := ZMod p), ← ZMod.nonsquare_iff_jacobiSym_eq_neg_one] at hb
      rw [heq, (ZMod.natCast_eq_natCast_iff ..).2 (hn'.of_mul_right r),
        jacobiSym.mul_right' _ hp.ne_zero (right_ne_zero_of_mul (NeZero.ne (p*r))), hb,
        jacobiSym.mod_left' (Int.natCast_modEq_iff.2 (hn'.of_mul_left m))] at hw
      by_cases hu : IsUnit (n : ZMod (m*(p*r))) <;>
        norm_num [hu, MulChar.one_apply, MulChar.map_nonunit] at hw
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [OMA.S_mo_504128_c2.greenIntegers, sum_filter]
  refine (norm_le_norm_add_norm_sub' _ (∑ r ∈ R, ∑ n ∈ Icc 1 t,
    if r = n % m then (jacobiSym n q * Λ n : ℂ) else 0)).trans (add_le_add ?_ ?_)
  · rw [← nsmul_eq_mul, ← sum_const]
    refine norm_sum_le_of_le _ fun r hrR =>
      le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Nat.totient_pos.2 (NeZero.pos m)))
    have key : (m.totient : ℂ) *
          (∑ n ∈ Icc 1 t, if r = n % m then (jacobiSym n q * Λ n : ℂ) else 0)
        = ∑ χ : DirichletCharacter ℂ m,
          χ (r : ZMod m)⁻¹ * ∑ n ∈ Icc 1 t, χ n * (jacobiSym n q * Λ n : ℂ) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      have e := sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime r m).2 (hr r hrR).2)
        (n : ZMod m)
      simp only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hr r hrR).1] at e
      rw [mul_ite, mul_zero, ← ite_zero_mul, ← e, sum_mul]
      simp_rw [mul_assoc]
    have := norm_sum_le_of_le univ fun (χ : DirichletCharacter ℂ m) _ =>
      (norm_mul_le (χ (r : ZMod m)⁻¹) _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hT χ)
    rwa [← key, norm_mul, Complex.norm_natCast, sum_const, card_univ,
      ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul] at this
  · rw [sum_comm, ← sum_sub_distrib, Chebyshev.psi_sub_theta_eq_sum_not_prime,
      Nat.floor_natCast, show Ioc 0 t = Icc 1 t from rfl, sum_filter]
    refine norm_sum_le_of_le _ fun n _ => ?_
    rw [sum_ite_eq']
    by_cases hp : n.Prime
    · simp [hp]
    have hf : ‖(jacobiSym n q * Λ n : ℂ)‖ ≤ Λ n := by
      simpa [abs_of_nonneg, ArithmeticFunction.vonMangoldt_nonneg] using mul_le_of_le_one_left
        ArithmeticFunction.vonMangoldt_nonneg (OMA.R_mo_504128_c2_R1.jacobi_abs q n)
    rw [if_pos hp]
    generalize (jacobiSym n q * Λ n : ℂ) = z at hf ⊢
    split_ifs <;> simp [hf, ArithmeticFunction.vonMangoldt_nonneg]

end
