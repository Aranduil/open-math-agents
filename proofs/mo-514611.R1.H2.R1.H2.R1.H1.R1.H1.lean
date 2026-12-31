import OMAReductions.R_mo_514611_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Aranduil
-- Source: https://mathoverflow.net/questions/514611

/-!
Only p = 257 survives the two square tests for p ≤ 300 and p ≡ 1 mod 8.
A third test, at 5, handles this prime. In characteristic five write
A = X^5-X and H = X^4+3X^3+3X^2+3X+4. The reduction of f_257 is
F = A^51 X(X-1)+1, with derivative 2 A^50 X(X-1) H.

At a root z of H one has A(z)^12 = 3 and F(z) = (z-3)^4 (z-4)^2.
Thus the product of H over the roots of F is H(3)^4 H(4)^2 = 4,
by exchanging the two products. The linear factors of F' give signs,
and the discriminant of F is 2^257 · 4 = 3, a nonsquare modulo 5.
-/

namespace FrobeniusFive

open Polynomial Finset

variable {K : Type} [Field K] [CharP K 5]

lemma five (R : Type) [CommRing R] [CharP R 5] : (5:R) = 0 := by
  simpa using CharP.cast_eq_zero R 5

set_option maxHeartbeats 800000 in
lemma residue (z : K) (h : z^4+3*z^3+3*z^2+3*z+4=0) :
    (z^5-z)^51*z*(z-1)+1=(z-3)^4*(z-4)^2 := by
  have h5 := five K
  let u := z*(z-1)
  have h2 : (z^5-z)^2 = 2*u-2 := by
    dsimp [u]
    linear_combination (48-33*z+21*z^2-12*z^3+6*z^4-3*z^5+z^6) * h +
      (-38-2*z-26*z^2-12*z^3) * h5
  have h6 : (z^5-z)^6 = 2+2*u := by
    rw [show 6=2*3 by decide,pow_mul,h2]
    dsimp [u]
    linear_combination (120-48*z+8*z^2) * h + (-98-38*z-50*z^2-40*z^3) * h5
  have h12 : (z^5-z)^12 = 3 := by
    rw [show 12=6*2 by decide,pow_mul,h6]
    dsimp [u]
    linear_combination 4 * h + (-3-4*z-4*z^3) * h5
  have h3 : (3:K)^4=1 := by linear_combination 16 * h5
  rw [show 51=12*4+2+1 by decide,pow_succ,pow_add,pow_mul,h12,h3,one_mul,h2]
  dsimp [u]
  linear_combination (-380+109*z-47*z^2+24*z^3-10*z^4+2*z^5) * h +
    (45+616*z-162*z^2+318*z^3) * h5

lemma block (x : K) : x*(x-1)*(x-2)*(x-3)*(x-4) = x^5-x := by
  linear_combination (5*x-10*x^2+7*x^3-2*x^4) * five K

lemma form : (∏ i ∈ range 257, (X-C (i:K))) + 1 =
    (X^5-X)^51 * X * (X-1) + 1 := by
  have base : (∏ i ∈ range 5, (X-C (i:K))) = X^5-X := by
    norm_num [Finset.prod_range_succ]
    linear_combination (5*X-10*X^2+7*X^3-2*X^4) * five K[X]
  have blocks (a : ℕ) : (∏ i ∈ range (a*5), (X-C (i:K))) = (X^5-X)^a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ (X^5-X : K[X]) a]
      simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K 5, mul_zero, zero_add, base]
  rw [show 257=51*5+1+1 by decide, prod_range_succ, prod_range_succ, blocks]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, CharP.cast_eq_zero K 5, mul_zero,
    zero_add, Polynomial.C_0, sub_zero, Polynomial.C_1]

lemma derivative_form :
    derivative ((X^5-X)^51 * X * (X-1) + 1 : K[X]) =
      2 * (X^5-X)^50 * X * (X-1) * (X^4+3*X^3+3*X^2+3*X+4) := by
  have h51 : (51 : K) = 1 := by linear_combination 10 * five K
  have he : -(X*(X-1))+(X^5-X)*(2*X-1) =
      2 * X * (X-1) * (X^4+3*X^3+3*X^2+3*X+4 : K[X]) := by
    linear_combination (2*X-X^2-X^5) * five K[X]
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_sub, derivative_X,
    derivative_one, Nat.cast_ofNat, h51, five K, C_0, C_1, one_mul, mul_one, zero_mul,
    zero_sub, sub_zero, add_zero, show 51-1=50 by decide]
  rw [show 51=50+1 by decide,pow_succ (X^5-X : K[X]) 50]
  generalize (X^5-X : K[X])^50 = y
  linear_combination y * he

omit [CharP K 5] in
lemma split_four [IsAlgClosed K] :
    ∃ z : Fin 4 → K, ∀ t : K, ∏ i, (t-z i) = t^4+3*t^3+3*t^2+3*t+4 := by
  let h : K[X] := X^4+3*X^3+3*X^2+3*X+4
  have hm : h.Monic := by dsimp [h]; monicity!
  have hd : h.natDegree = 4 := by dsimp [h]; compute_degree!
  have hc : h.roots.toList.length = 4 := by
    simpa [(IsAlgClosed.splits h).natDegree_eq_card_roots] using
      ((IsAlgClosed.splits h).natDegree_eq_card_roots.symm.trans hd)
  have hprod : ∃ z : Fin 4 → K, (∏ i, (X-C (z i))) = h := by
    suffices ∃ z : Fin h.roots.toList.length → K, (∏ i, (X-C (z i))) = h by
      rwa [hc] at this
    refine ⟨h.roots.toList.get, ?_⟩
    rw [← List.prod_ofFn]
    change (List.ofFn ((fun a => X - C a) ∘ h.roots.toList.get)).prod = h
    rw [← List.map_ofFn, List.ofFn_get]
    simpa using ((IsAlgClosed.splits h).eq_prod_roots_of_monic hm).symm
  obtain ⟨z,hz⟩ := hprod
  refine ⟨z,fun t => ?_⟩
  simpa [eval_prod,h] using congrArg (eval t) hz

omit [CharP K 5] in
lemma reversed (r : Fin 257 → K) (x : K) :
    ∏ i, (r i - x) = -∏ i, (x - r i) := by
  simp only [← neg_sub x, prod_neg, card_univ, Fintype.card_fin]
  norm_num

lemma quartic_product_aux [IsAlgClosed K] (r : Fin 257 → K)
    (hr : ∀ t : K, ∏ i, (t-r i) = (t^5-t)^51*t*(t-1)+1) :
    ∏ i, ((r i)^4 + 3*(r i)^3 + 3*(r i)^2 + 3*r i + 4) = 4 := by
  obtain ⟨z,hz⟩ := split_four (K := K)
  have hroot (j : Fin 4) : (z j)^4+3*(z j)^3+3*(z j)^2+3*z j+4 = 0 := by
    rw [← hz]
    exact prod_eq_zero (mem_univ j) (sub_self _)
  have he (j : Fin 4) : ∏ i, (r i - z j) = -((z j-3)^4*(z j-4)^2) := by
    rw [reversed, hr, residue _ (hroot j)]
  have h3 : ∏ j, (z j - 3) = 2 := by
    simp only [← neg_sub (3:K), prod_neg, card_univ, Fintype.card_fin, hz]
    linear_combination 40 * five K
  have h4 : ∏ j, (z j - 4) = 2 := by
    simp only [← neg_sub (4:K), prod_neg, card_univ, Fintype.card_fin, hz]
    linear_combination 102 * five K
  calc
    _ = ∏ i, ∏ j, (r i - z j) := prod_congr rfl fun i _ => (hz (r i)).symm
    _ = ∏ j, ∏ i, (r i - z j) := prod_comm
    _ = 4 := by
      simp only [he, prod_neg, prod_mul_distrib, Finset.prod_pow, card_univ, Fintype.card_fin, h3, h4]
      linear_combination 12 * five K

lemma quartic_product (r : Fin 257 → K)
    (hr : (∏ i, (X-C (r i))) = (X^5-X)^51 * X * (X-1) + 1) :
    ∏ i, ((r i)^4 + 3*(r i)^3 + 3*(r i)^2 + 3*r i + 4) = 4 := by
  let f := algebraMap K (AlgebraicClosure K)
  apply f.injective
  simp only [map_prod, map_add, map_mul, map_pow, map_ofNat]
  apply quartic_product_aux (fun i => f (r i))
  intro t
  have h := congrArg (eval t) (congrArg (Polynomial.map f) hr)
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_prod,
    Polynomial.map_one,Polynomial.map_X,Polynomial.map_C,Polynomial.map_pow,
    eval_prod,eval_mul,eval_add,eval_one,eval_X,eval_sub,eval_C,eval_pow] using h

lemma disc (r : Fin 257 → K) (F : K[X])
    (hf : F = (∏ i ∈ range 257, (X - C (i : K))) + 1)
    (hr : (∏ i, (X-C (r i))) = F) :
    (-1 : K) ^ (257 * (257-1) / 2) * (∏ i, F.derivative.eval (r i)) =
      ZMod.castHom (dvd_refl 5) K 3 := by
  rw [form] at hf
  subst F
  have hl (x : K) (hx : x^5 = x) : ∏ i, (r i - x) = -1 := by
    have h := congrArg (eval x) hr
    rw [reversed]
    simp only [eval_prod,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one,
      hx,sub_self,zero_pow (by decide : 51 ≠ 0),zero_mul,zero_add] at h
    exact congrArg Neg.neg h
  have h0 : ∏ i, r i = -1 := by simpa using hl 0 (by norm_num)
  have h1 := hl 1 (by norm_num)
  have h2 := hl 2 (by linear_combination 6 * five K)
  have h3 := hl 3 (by linear_combination 48 * five K)
  have h4 := hl 4 (by linear_combination 204 * five K)
  have ha : (∏ i, ((r i)^5-r i)) = -1 := by
    simp only [← block,prod_mul_distrib,h0,h1,h2,h3,h4]
    ring
  have hn : (2:K)^257 = 2 := by
    have ht : (2:K)^4 = 1 := by linear_combination 3 * five K
    rw [show 257=4*64+1 by decide, pow_succ, pow_mul,ht,one_pow,one_mul]
  have hs : (-1 : K) ^ (257 * (257-1) / 2) = 1 :=
    (show Even (257 * (257-1) / 2 : ℕ) from ⟨16448, by decide⟩).neg_one_pow
  simp only [hs,one_mul,derivative_form,eval_mul,eval_pow,eval_sub,eval_X,eval_one,
    eval_ofNat,eval_add,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Finset.prod_pow, quartic_product r hr,hn,ha,h0,h1,map_ofNat]
  linear_combination five K

set_option maxHeartbeats 1000000 in
lemma survivor :
  ∀ p : ℕ, p ≤ 300 → p.Prime → 7 ≤ p → p % 8 = 1 →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p - 1 →
      IsSquare ((-1 : ZMod q) ^ ((p - 1) / 2) *
        (1 - (((p - 1) / q : ℕ) : ZMod q) ^ (((p - 1) / q) * (q - 1)) *
          (1 + (((p - 1) / q : ℕ) : ZMod q)) ^ ((p - 1) / q + 1)))) →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p + 1 →
      IsSquare ((-1 : ZMod q) ^ ((p + 1) / 2) *
        (1 - (((p + 1) / q : ℕ) : ZMod q) ^ (((p + 1) / q) * (q - 1)) *
          (1 - (((p + 1) / q : ℕ) : ZMod q)) ^ ((p + 1) / q - 1)))) →
    p = 257 := by
  intro p h hp _ hm sub add
  have cases : ∀ i : Fin 301, i.val % 8 = 1 → i.val.Prime →
      i.val = 17 ∨ i.val = 41 ∨ i.val = 73 ∨ i.val = 89 ∨ i.val = 97 ∨ i.val = 113 ∨ i.val = 137 ∨ i.val = 193 ∨ i.val = 233 ∨ i.val = 241 ∨ i.val = 281 ∨ i.val = 257 := by
    decide +kernel
  have he := cases ⟨p, by omega⟩ hm hp
  change p = 17 ∨ p = 41 ∨ p = 73 ∨ p = 89 ∨ p = 97 ∨ p = 113 ∨ p = 137 ∨ p = 193 ∨ p = 233 ∨ p = 241 ∨ p = 281 ∨ p = 257 at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    have ht := add 3 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := sub 5 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := add 37 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := add 3 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := add 7 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := sub 7 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := add 3 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := sub 3 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := add 3 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := sub 5 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · exfalso
    have ht := add 3 (by decide) (by decide) (by decide) (by decide)
    revert ht
    decide +kernel
  · rfl

end FrobeniusFive

namespace FrobeniusFive

open Polynomial OMA.S_mo_514611

/- The Frobenius lift and sign lemmas below are the private lemmas of the earlier
reduction mo-514611.R1.H2.R1.H2.R1. They are reproduced with the LTS Wiki credit
links because they are private. The original reduction credits antigravity:4286f947
for the lift, vandermonde and sign calculations, codex:557a612e for the odd-prime
discriminant work, and opencode:ecf562e0 for independent verification. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L321-L325 (via LTS Wiki)
lemma zmod_pow_prime_eq {q : ℕ} [Fact q.Prime] {κ : Type*} [CommRing κ] [CharP κ q]
    (n : ℤ) : ((n : κ)) ^ q = (n : κ) := by
  have h1 : (n : ZMod q) ^ q = (n : ZMod q) := ZMod.pow_card (n : ZMod q)
  have h2 := congrArg (ZMod.castHom (dvd_refl q) κ) h1
  simpa only [map_pow, map_intCast] using h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L327-L377 (via LTS Wiki)
lemma exists_frobenius_lift (L : Type) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (q : ℕ) (hq : q.Prime) :
    let B := integralClosure ℤ L
    ∃ (Q : Ideal B) (_ : Q.IsMaximal) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
      (_ : CharP (B ⧸ Q) q) (σ : L ≃ₐ[ℚ] L),
      ∀ b : B, Ideal.Quotient.mk Q (galRestrict ℤ ℚ L B σ b) = (Ideal.Quotient.mk Q b) ^ q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let B := integralClosure ℤ L
  let P : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hPmax : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  have : FaithfulSMul ℤ B := by
    refine ⟨fun {a b} hab => ?_⟩
    have h1 := congrArg (algebraMap B L) (hab 1)
    simp only [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply] at h1
    exact Int.cast_injective h1
  obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R := ℤ) (S := B) P
  let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have hChar : CharP (B ⧸ Q) q := by
    refine (charP_iff (B ⧸ Q) q).mpr fun n => ?_
    change Ideal.Quotient.mk Q (n : B) = 0 ↔ q ∣ n
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hcom : Q.comap (algebraMap ℤ B) = P := (Ideal.over_def Q P).symm
    have hmem : (n : B) ∈ Q ↔ (n : ℤ) ∈ P := by
      rw [← hcom, Ideal.mem_comap, map_natCast]
    rw [hmem, Ideal.mem_span_singleton]
    exact Int.natCast_dvd_natCast
  have : Module.Finite ℤ B := IsIntegralClosure.finite ℤ ℚ L B
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L B
  have : Module.Finite (ℤ ⧸ P) (B ⧸ Q) := by
    have : Module.Finite ℤ (B ⧸ Q) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℤ Q).toLinearMap Ideal.Quotient.mk_surjective
    exact Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ P) (B ⧸ Q)
  have : Finite (ℤ ⧸ P) := Finite.of_equiv (ZMod q) (Int.quotientSpanNatEquivZMod q).symm.toEquiv
  have : Finite (B ⧸ Q) := Module.finite_of_finite (ℤ ⧸ P)
  let frobHom : (B ⧸ Q) →ₐ[ℤ ⧸ P] (B ⧸ Q) :=
    { toRingHom := frobenius (B ⧸ Q) q
      commutes' := fun r => by
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective r
        change (Ideal.Quotient.mk Q (n : B)) ^ q = Ideal.Quotient.mk Q (n : B)
        simpa only [map_intCast] using zmod_pow_prime_eq (q := q) (κ := B ⧸ Q) n }
  have hfrobBij : Function.Bijective frobHom :=
    (Finite.injective_iff_bijective).mp frobHom.toRingHom.injective
  let frobEquiv : (B ⧸ Q) ≃ₐ[ℤ ⧸ P] (B ⧸ Q) := AlgEquiv.ofBijective frobHom hfrobBij
  let _ : MulSemiringAction Gal(L/ℚ) B := IsIntegralClosure.MulSemiringAction ℤ ℚ L B
  have : Algebra.IsInvariant ℤ B Gal(L/ℚ) := Algebra.isInvariant_of_isGalois ℤ ℚ L B
  obtain ⟨⟨σ, hσstab⟩, hσeq⟩ := Ideal.Quotient.stabilizerHom_surjective (G := Gal(L/ℚ)) P Q frobEquiv
  refine ⟨Q, hQmax, hQover, hChar, σ, fun b => ?_⟩
  exact congrArg (fun e => e (Ideal.Quotient.mk Q b)) hσeq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L379-L387 (via LTS Wiki)
lemma eval_derivative_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ}
    (r : Fin n → R) (i : Fin n) :
    (∏ j : Fin n, (X - C (r j))).derivative.eval (r i) =
      ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), derivative_mul,
    derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, zero_mul, add_zero, eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L389-L395 (via LTS Wiki)
lemma prod_pow_const {α R : Type*} [CommMonoid R] [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (a : R) :
    ∏ x ∈ s, a ^ f x = a ^ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, pow_add]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L397-L432 (via LTS Wiki)
lemma sum_card_Ioi_fin (n : ℕ) :
    (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (k + 1))).card = k := by
      have : Finset.Ioi (0 : Fin (k + 1)) = Finset.univ.erase 0 := by
        ext x; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hsucc (i : Fin k) : (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
      refine Finset.card_bij (fun x hx => x.pred (by
        intro h; subst h; exact absurd (Finset.mem_Ioi.mp hx) (by simp))) ?_ ?_ ?_
      · intro x hx
        have hlt : i.succ < x := Finset.mem_Ioi.mp hx
        exact Finset.mem_Ioi.mpr (by rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]; exact hlt)
      · intro x1 _ x2 _ h
        have := congrArg Fin.succ h
        simpa [Fin.succ_pred] using this
      · intro y hy
        refine ⟨y.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hy)), ?_⟩
        simp
    simp only [h0, hsucc, ih]
    cases k with
    | zero => simp
    | succ m =>
      have hm : 2 ∣ (m + 1) * m := by
        rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
      obtain ⟨t, ht⟩ := hm
      have ht2 : (m + 2) * (m + 1) = 2 * (t + m + 1) := by
        have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [this, ht]; ring
      simp only [Nat.succ_sub_one]
      rw [ht, ht2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L434-L490 (via LTS Wiki)
lemma vandermonde_sq_eq_prod_deriv {R : Type*} [CommRing R] {n : ℕ} (r : Fin n → R) :
    (Matrix.det (Matrix.vandermonde r)) ^ 2 =
      (-1 : R) ^ (n * (n - 1) / 2) *
        ∏ i : Fin n, (∏ j : Fin n, (X - C (r j))).derivative.eval (r i) := by
  have hprod : ∏ i : Fin n, (∏ j : Fin n, (X - C (r j))).derivative.eval (r i) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (r i - r j) :=
    Finset.prod_congr rfl fun i _ => eval_derivative_prod_X_sub_C r i
  rw [hprod]
  have hsplit (i : Fin n) :
      ∏ j ∈ Finset.univ.erase i, (r i - r j) =
        (∏ j ∈ Finset.Iio i, (r i - r j)) * (∏ j ∈ Finset.Ioi i, (r i - r j)) := by
    rw [← Finset.prod_union]
    · congr 1
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hleft : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (r i - r j)) =
      Matrix.det (Matrix.vandermonde r) := by
    rw [Matrix.det_vandermonde]
    rw [← Finset.prod_sigma (s := (Finset.univ : Finset (Fin n))) (t := fun i => Finset.Iio i)
      (f := fun p : (i : Fin n) × Fin n => r p.1 - r p.2)]
    rw [← Finset.prod_sigma (s := (Finset.univ : Finset (Fin n))) (t := fun i => Finset.Ioi i)
      (f := fun p : (i : Fin n) × Fin n => r p.2 - r p.1)]
    refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio, Finset.mem_Ioi] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      cases p1; cases p2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · intro q hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio, Finset.mem_Ioi] at hq ⊢
      exact hq
    · intro _ _; rfl
  have hright : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
      (-1 : R) ^ (n * (n - 1) / 2) * Matrix.det (Matrix.vandermonde r) := by
    rw [Matrix.det_vandermonde, ← sum_card_Ioi_fin n, ← prod_pow_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [hleft, hright]
  have hsign : (-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  calc (Matrix.det (Matrix.vandermonde r)) ^ 2
      = 1 * (Matrix.det (Matrix.vandermonde r) * Matrix.det (Matrix.vandermonde r)) := by ring
    _ = ((-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2)) *
          (Matrix.det (Matrix.vandermonde r) * Matrix.det (Matrix.vandermonde r)) := by rw [hsign]
    _ = (-1 : R) ^ (n * (n - 1) / 2) *
          (Matrix.det (Matrix.vandermonde r) *
            ((-1 : R) ^ (n * (n - 1) / 2) * Matrix.det (Matrix.vandermonde r))) := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L492-L502 (via LTS Wiki)
lemma vandermonde_gal_action {L : Type*} [Field L] [Algebra ℚ L] {n : ℕ}
    (r : Fin n → L) (σ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin n)) (hπ : ∀ i, σ (r i) = r (π i)) :
    σ (Matrix.det (Matrix.vandermonde r)) =
      (Equiv.Perm.sign π : L) * Matrix.det (Matrix.vandermonde r) := by
  have hmap : σ.toRingHom.mapMatrix (Matrix.vandermonde r) =
      (Matrix.vandermonde r).submatrix π id := by
    ext i j
    simp [Matrix.vandermonde_apply, hπ]
  change σ.toRingHom (Matrix.det (Matrix.vandermonde r)) = _
  rw [RingHom.map_det σ.toRingHom, hmap]
  rw [Matrix.det_permute]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L504-L507 (via LTS Wiki)
lemma root_mem_integralClosure {L : Type*} [Field L] [Algebra ℚ L]
    {F : ℤ[X]} (hmonic : F.Monic) {α : L} (hα : aeval α F = 0) :
    α ∈ integralClosure ℤ L :=
  ⟨F, hmonic, hα⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L509-L593 (via LTS Wiki)
lemma frobenius_derangement_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (Q : Ideal (integralClosure ℤ L)) [Q.IsMaximal] [CharP (integralClosure ℤ L ⧸ Q) q]
    (σ : L ≃ₐ[ℚ] L)
    (hfrob : ∀ b : integralClosure ℤ L,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ L (integralClosure ℤ L) σ b) =
        (Ideal.Quotient.mk Q b) ^ q)
    (α : L) (hα : α ∈ (OMA.S_mo_514611.f p).rootSet L) :
    σ α ≠ α := by
  intro hfix
  let B := integralClosure ℤ L
  let F : ℤ[X] := (∏ i ∈ Finset.range p, (X - C (i : ℤ))) + 1
  have hFmonic : F.Monic := by
    have hm : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    apply hm.add_of_left
    rw [degree_one, degree_eq_natDegree hm.ne_zero, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_range]
    exact_mod_cast hp.pos
  have hFmap : F.map (algebraMap ℤ ℚ) = OMA.S_mo_514611.f p := by
    dsimp [F, OMA.S_mo_514611.f]
    simp [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_sub]
  have hα0 : aeval α F = 0 := by
    have h1 := (mem_rootSet.mp hα).2
    rw [← hFmap, aeval_map_algebraMap] at h1
    exact h1
  have hαB : α ∈ B := root_mem_integralClosure hFmonic hα0
  let b : B := ⟨α, hαB⟩
  have hgb : galRestrict ℤ ℚ L B σ b = b := by
    apply Subtype.ext
    change (algebraMap B L (galRestrict ℤ ℚ L B σ b)) = α
    rw [algebraMap_galRestrict_apply]
    exact hfix
  let κ := B ⧸ Q
  let _ : Field κ := Ideal.Quotient.field Q
  have : Fact q.Prime := ⟨hq⟩
  let β : κ := Ideal.Quotient.mk Q b
  have hβq : β ^ q = β := by
    have := hfrob b
    rw [hgb] at this
    exact this.symm
  have hXqx : (X ^ q - X : κ[X]) = ∏ c ∈ Finset.range q, (X - C (c : κ)) := by
    have hz : (∏ c ∈ Finset.range q, (X - C (c : ZMod q))) = X ^ q - X := by
      have roots_eq : (X ^ q - X : (ZMod q)[X]).roots = (Finset.univ : Finset (ZMod q)).val := by
        simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod q)
      have hsplit : (X ^ q - X : (ZMod q)[X]).Splits := by
        rw [splits_iff_card_roots, roots_eq, FiniteField.X_pow_card_sub_X_natDegree_eq _ hq.one_lt,
          ← Finset.card_def, Finset.card_univ, ZMod.card]
      have hmonic : (X ^ q - X : (ZMod q)[X]).Monic := (monic_X.pow q).sub_of_left (by
        rw [degree_X, degree_X_pow]; exact_mod_cast hq.one_lt)
      calc (∏ c ∈ Finset.range q, (X - C (c : ZMod q)))
          = ∏ x : ZMod q, (X - C x) := by
            refine Finset.prod_bij (fun (i : ℕ) _ => (i : ZMod q))
              (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
            · intro i hi j hj hij
              have he := congrArg ZMod.val hij
              simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
                Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using he
            · intro x _
              exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
        _ = X ^ q - X := by
            change ((Finset.univ : Finset (ZMod q)).val.map (fun x => X - C x)).prod = X ^ q - X
            simpa only [roots_eq] using (hsplit.eq_prod_roots_of_monic hmonic).symm
    have hmap := congrArg (Polynomial.map (ZMod.castHom (dvd_refl q) κ)) hz
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_natCast, Polynomial.C_eq_natCast] at hmap ⊢
    exact hmap.symm
  have hrootq : (∏ c ∈ Finset.range q, (β - (c : κ))) = 0 := by
    have hev := congrArg (Polynomial.eval β) hXqx
    simp only [eval_sub, eval_pow, eval_X, eval_prod, eval_C, hβq, sub_self] at hev
    exact hev.symm
  obtain ⟨c, hc_lt, hc_eq⟩ := Finset.prod_eq_zero_iff.mp hrootq
  have hβc : β = (c : κ) := sub_eq_zero.mp hc_eq
  have hFb : (∏ i ∈ Finset.range p, (b - (i : B))) + 1 = 0 := by
    apply Subtype.ext
    simp only [F, map_add, map_prod, map_sub, aeval_X, map_one, map_natCast] at hα0
    simpa [b] using hα0
  have hFκ : (∏ i ∈ Finset.range p, (β - (i : κ))) + 1 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) hFb
    simpa only [map_zero, map_add, map_one, map_prod, map_sub, map_natCast] using this
  have hcp : c ∈ Finset.range p := Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hc_lt) hqp)
  have hprod0 : ∏ i ∈ Finset.range p, (β - (i : κ)) = 0 :=
    Finset.prod_eq_zero hcp (by rw [hβc, sub_self])
  rw [hprod0, zero_add] at hFκ
  exact one_ne_zero hFκ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L938-L958 (via LTS Wiki)
lemma prod_roots_mod_Q {p : ℕ}
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (Q : Ideal (integralClosure ℤ L))
    (FZ : ℤ[X]) (rB : Fin p → integralClosure ℤ L)
    (hr : ∏ i : Fin p, (X - C (rB i : L)) = FZ.map (Int.castRingHom L)) :
    ∏ i : Fin p, (X - C (Ideal.Quotient.mk Q (rB i))) =
      FZ.map (Int.castRingHom (integralClosure ℤ L ⧸ Q)) := by
  have hB : (∏ i : Fin p, (X - C (rB i))) = FZ.map (Int.castRingHom (integralClosure ℤ L)) := by
    apply Polynomial.map_injective (algebraMap (integralClosure ℤ L) L)
      (FaithfulSMul.algebraMap_injective (integralClosure ℤ L) L)
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_map]
    have hcomp : (algebraMap (integralClosure ℤ L) L).comp
        (Int.castRingHom (integralClosure ℤ L)) = Int.castRingHom L := RingHom.ext_int _ _
    rw [hcomp]
    exact hr
  have hmk_int : (Ideal.Quotient.mk Q).comp (Int.castRingHom (integralClosure ℤ L)) =
      Int.castRingHom (integralClosure ℤ L ⧸ Q) := RingHom.ext_int _ _
  have h1 := congrArg (Polynomial.map (Ideal.Quotient.mk Q)) hB
  simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_map, hmk_int] using h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L1242-L1293 (via LTS Wiki)
lemma sign_neg_one_of_field_disc {p q : ℕ} [Fact q.Prime]
    {κ : Type} [Field κ] [CharP κ q]
    (hq2 : 2 < q) (d : ZMod q) (hns : ¬ IsSquare d)
    (rFκ : Fin p → κ) (s : ℤˣ) (Δκ : κ)
    (hΔκ_eq : Δκ = Matrix.det (Matrix.vandermonde rFκ))
    (hΔκ_q : Δκ ^ q = ((s : ℤ) : κ) * Δκ)
    (hFκ_prod : ∏ i : Fin p, (X - C (rFκ i)) =
      (∏ i ∈ Finset.range p, (X - C (i : κ))) + 1)
    (hdisc : ∀ {κ' : Type} [Field κ'] [CharP κ' q] (r : Fin p → κ') (F : κ'[X]),
      F = (∏ i ∈ Finset.range p, (X - C (i : κ'))) + 1 →
      (∏ i : Fin p, (X - C (r i))) = F →
      (-1 : κ') ^ (p * (p - 1) / 2) * (∏ i : Fin p, F.derivative.eval (r i)) =
        ZMod.castHom (dvd_refl q) κ' d) :
    s = -1 := by
  have hq : q.Prime := Fact.out
  have hΔκ_sq : Δκ ^ 2 = ZMod.castHom (dvd_refl q) κ d := by
    rw [hΔκ_eq, vandermonde_sq_eq_prod_deriv rFκ, hFκ_prod]
    exact hdisc rFκ _ rfl hFκ_prod
  have hd_ne0 : d ≠ 0 := by
    intro h0; apply hns; rw [h0]; exact ⟨0, by simp⟩
  have hΔκ_ne0 : Δκ ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hΔκ_sq
    exact hd_ne0 ((ZMod.castHom (dvd_refl q) κ).injective (by simpa using hΔκ_sq.symm))
  obtain ⟨k_q, hk_q⟩ := hq.odd_of_ne_two (by omega)
  have hd_euler : d ^ (q / 2) = -1 := by
    have h1 : d ^ (q / 2) ≠ 1 := fun h => hns ((ZMod.euler_criterion q hd_ne0).mpr h)
    have hsq : (d ^ (q / 2)) ^ 2 = 1 := by
      rw [← pow_mul]
      have h2 : q / 2 * 2 = q - 1 := by omega
      rw [h2]
      exact ZMod.pow_card_sub_one_eq_one hd_ne0
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact absurd h h1
    · exact h
  have hΔκ_qm1 : Δκ ^ (q - 1) = -1 := by
    have hqeq : q - 1 = 2 * (q / 2) := by omega
    rw [hqeq, pow_mul, hΔκ_sq, ← map_pow, hd_euler, map_neg, map_one]
  have hsign_κ : ((s : ℤ) : κ) = -1 := by
    have hq_succ : q = (q - 1) + 1 := by omega
    rw [hq_succ, pow_succ, hΔκ_qm1] at hΔκ_q
    exact mul_right_cancel₀ hΔκ_ne0 (by linear_combination -hΔκ_q)
  rcases Int.units_eq_one_or s with h1 | hm1
  · exfalso
    rw [h1] at hsign_κ
    simp only [Units.val_one, Int.cast_one] at hsign_κ
    have h20 : ((2 : ℕ) : κ) = 0 := by
      norm_num
      linear_combination hsign_κ
    have hdvd : q ∣ 2 := (CharP.cast_eq_zero_iff κ q 2).mp h20
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  · exact hm1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L1295-L1343 (via LTS Wiki)
lemma sign_neg_one_of_frob_disc {p q : ℕ} [Fact q.Prime]
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (hq2 : 2 < q) (d : ZMod q) (hns : ¬ IsSquare d)
    (Q : Ideal (integralClosure ℤ L)) [Q.IsMaximal] [CharP (integralClosure ℤ L ⧸ Q) q]
    (σ : L ≃ₐ[ℚ] L)
    (hfrob : ∀ b : integralClosure ℤ L,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ L (integralClosure ℤ L) σ b) =
        (Ideal.Quotient.mk Q b) ^ q)
    (rFB : Fin p → integralClosure ℤ L)
    (π : Equiv.Perm (Fin p))
    (hπ : ∀ i, σ (rFB i : L) = (rFB (π i) : L))
    (hFκ_prod : ∏ i : Fin p, (X - C (Ideal.Quotient.mk Q (rFB i))) =
      (∏ i ∈ Finset.range p, (X - C (i : integralClosure ℤ L ⧸ Q))) + 1)
    (hdisc : ∀ {κ : Type} [Field κ] [CharP κ q] (r : Fin p → κ) (F : κ[X]),
      F = (∏ i ∈ Finset.range p, (X - C (i : κ))) + 1 →
      (∏ i : Fin p, (X - C (r i))) = F →
      (-1 : κ) ^ (p * (p - 1) / 2) * (∏ i : Fin p, F.derivative.eval (r i)) =
        ZMod.castHom (dvd_refl q) κ d) :
    Equiv.Perm.sign π = -1 := by
  let ΔB : integralClosure ℤ L := Matrix.det (Matrix.vandermonde rFB)
  have hΔκ_eq : Ideal.Quotient.mk Q ΔB =
      Matrix.det (Matrix.vandermonde (fun i => Ideal.Quotient.mk Q (rFB i))) := by
    have hmat : (Ideal.Quotient.mk Q).mapMatrix (Matrix.vandermonde rFB) =
        Matrix.vandermonde (fun i => Ideal.Quotient.mk Q (rFB i)) := by
      ext i j; simp [Matrix.vandermonde_apply]
    change Ideal.Quotient.mk Q (Matrix.det (Matrix.vandermonde rFB)) = _
    rw [RingHom.map_det, hmat]
  have hσΔB : galRestrict ℤ ℚ L (integralClosure ℤ L) σ ΔB =
      ((Equiv.Perm.sign π : ℤ) : integralClosure ℤ L) * ΔB := by
    apply Subtype.ext
    have hdetL : algebraMap (integralClosure ℤ L) L ΔB =
        Matrix.det (Matrix.vandermonde (fun i => (rFB i : L))) := by
      have hmat : (algebraMap (integralClosure ℤ L) L).mapMatrix (Matrix.vandermonde rFB) =
          Matrix.vandermonde (fun i => (rFB i : L)) := by
        ext i j; simp [Matrix.vandermonde_apply]
      change algebraMap (integralClosure ℤ L) L (Matrix.det (Matrix.vandermonde rFB)) = _
      rw [RingHom.map_det, hmat]
    change algebraMap (integralClosure ℤ L) L (galRestrict ℤ ℚ L (integralClosure ℤ L) σ ΔB) =
      algebraMap (integralClosure ℤ L) L (((Equiv.Perm.sign π : ℤ) : integralClosure ℤ L) * ΔB)
    rw [algebraMap_galRestrict_apply, map_mul, map_intCast, hdetL]
    exact vandermonde_gal_action (fun i => (rFB i : L)) σ π hπ
  have hΔκ_q : (Ideal.Quotient.mk Q ΔB) ^ q =
      ((Equiv.Perm.sign π : ℤ) : integralClosure ℤ L ⧸ Q) * Ideal.Quotient.mk Q ΔB := by
    have := congrArg (Ideal.Quotient.mk Q) hσΔB
    rw [hfrob ΔB, map_mul, map_intCast] at this
    exact this
  let _ : Field (integralClosure ℤ L ⧸ Q) := Ideal.Quotient.field Q
  exact sign_neg_one_of_field_disc hq2 d hns (fun i => Ideal.Quotient.mk Q (rFB i))
    (Equiv.Perm.sign π) (Ideal.Quotient.mk Q ΔB) hΔκ_eq hΔκ_q hFκ_prod hdisc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/reductions/mo-514611.R1.H2.R1.H2.R1.lean#L1345-L1448 (via LTS Wiki)
open Classical in
lemma odd_derangement_of_odd_disc {p q : ℕ} [Fact q.Prime]
    (hp : p.Prime) (hq2 : 2 < q) (hqp : q < p) (d : ZMod q) (hns : ¬ IsSquare d)
    (hdisc : ∀ {κ : Type} [Field κ] [CharP κ q] (r : Fin p → κ) (F : κ[X]),
      F = (∏ i ∈ Finset.range p, (X - C (i : κ))) + 1 →
      (∏ i : Fin p, (X - C (r i))) = F →
      (-1 : κ) ^ (p * (p - 1) / 2) * (∏ i : Fin p, F.derivative.eval (r i)) =
        ZMod.castHom (dvd_refl q) κ d) :
    letI : Fact (((OMA.S_mo_514611.f p).map
        (algebraMap ℚ (OMA.S_mo_514611.f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (OMA.S_mo_514611.f p)⟩
    ∃ σ : (OMA.S_mo_514611.f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (OMA.S_mo_514611.f p)
        (OMA.S_mo_514611.f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (OMA.S_mo_514611.f p)
        (OMA.S_mo_514611.f p).SplittingField σ x ≠ x := by
  classical
  have hq : q.Prime := Fact.out
  let FQ : ℚ[X] := OMA.S_mo_514611.f p
  have : Normal ℚ FQ.SplittingField := Polynomial.SplittingField.instNormal FQ
  have : IsGalois ℚ FQ.SplittingField := ⟨⟩
  have hFQ_sep : FQ.Separable := (OMA.R_mo_514611_R1.f_irreducible p hp).separable
  have hFQ_ne : FQ ≠ 0 := (OMA.R_mo_514611_R1.f_irreducible p hp).ne_zero
  have hFQ_deg : FQ.natDegree = p := OMA.R_mo_514611_R1.f_degree hp.pos
  have hcardF : Fintype.card (FQ.rootSet FQ.SplittingField) = p :=
    (card_rootSet_eq_natDegree hFQ_sep (SplittingField.splits FQ)).trans hFQ_deg
  let eF : Fin p ≃ FQ.rootSet FQ.SplittingField := (Fintype.equivFinOfCardEq hcardF).symm
  let FZ : ℤ[X] := (∏ i ∈ Finset.range p, (X - C (i : ℤ))) + 1
  have hFZ_monic : FZ.Monic := by
    have hm : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    apply hm.add_of_left
    rw [degree_one, degree_eq_natDegree hm.ne_zero, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_range]
    exact_mod_cast hp.pos
  have hFZ_map : FZ.map (algebraMap ℤ ℚ) = FQ := by
    dsimp [FZ, FQ, OMA.S_mo_514611.f]
    simp [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_sub]
  obtain ⟨Q, hQmax, hQover, hCharq, σ, hfrob⟩ := exists_frobenius_lift FQ.SplittingField q hq
  have hrF_mem : ∀ i : Fin p, (eF i : FQ.SplittingField) ∈ integralClosure ℤ FQ.SplittingField := by
    intro i
    refine root_mem_integralClosure hFZ_monic ?_
    rw [← aeval_map_algebraMap ℚ, hFZ_map]
    exact (mem_rootSet.mp (eF i).2).2
  let rFB : Fin p → integralClosure ℤ FQ.SplittingField := fun i => ⟨(eF i : FQ.SplittingField), hrF_mem i⟩
  have hrF_prod : ∏ i : Fin p, (X - C (rFB i : FQ.SplittingField)) =
      FZ.map (Int.castRingHom FQ.SplittingField) := by
    have hFQ_monic : FQ.Monic := hFZ_map ▸ hFZ_monic.map (algebraMap ℤ ℚ)
    have h1 := (SplittingField.splits FQ).eq_prod_roots_of_monic
      (hFQ_monic.map (algebraMap ℚ FQ.SplittingField))
    have h2 : FQ.map (algebraMap ℚ FQ.SplittingField) = FZ.map (Int.castRingHom FQ.SplittingField) := by
      calc FQ.map (algebraMap ℚ FQ.SplittingField)
          = (FZ.map (algebraMap ℤ ℚ)).map (algebraMap ℚ FQ.SplittingField) :=
              congrArg (Polynomial.map (algebraMap ℚ FQ.SplittingField)) hFZ_map.symm
        _ = FZ.map ((algebraMap ℚ FQ.SplittingField).comp (algebraMap ℤ ℚ)) := Polynomial.map_map _ _ _
        _ = FZ.map (Int.castRingHom FQ.SplittingField) := by congr 1
    have hnd : (FQ.map (algebraMap ℚ FQ.SplittingField)).roots.Nodup :=
      Polynomial.nodup_roots hFQ_sep.map
    have htoFinset : ((FQ.map (algebraMap ℚ FQ.SplittingField)).roots.toFinset.val) =
        (FQ.map (algebraMap ℚ FQ.SplittingField)).roots :=
      Multiset.dedup_eq_self.mpr hnd
    have hprod_eq : ∏ i : Fin p, (X - C (rFB i : FQ.SplittingField)) =
        ((FQ.map (algebraMap ℚ FQ.SplittingField)).roots.map (fun a => X - C a)).prod := by
      rw [← htoFinset]
      change ∏ i : Fin p, (X - C (eF i : FQ.SplittingField)) =
        ∏ a ∈ (FQ.map (algebraMap ℚ FQ.SplittingField)).roots.toFinset, (X - C a)
      refine Finset.prod_bij (fun i _ => (eF i : FQ.SplittingField)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _
        exact Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hFQ_ne)).mpr
          (by simpa [Polynomial.eval_map, ← aeval_def] using (mem_rootSet.mp (eF i).2).2))
      · intro i _ j _ hij
        exact eF.injective (Subtype.ext hij)
      · intro a ha
        have ha' : a ∈ FQ.rootSet FQ.SplittingField := mem_rootSet.mpr ⟨hFQ_ne, by
          simpa [Polynomial.eval_map, ← aeval_def] using
            (mem_roots (Polynomial.map_ne_zero hFQ_ne)).mp (Multiset.mem_toFinset.mp ha)⟩
        exact ⟨eF.symm ⟨a, ha'⟩, Finset.mem_univ _, by simp⟩
    exact hprod_eq.trans (h1.symm.trans h2)
  have hFκ_prod : ∏ i : Fin p, (X - C (Ideal.Quotient.mk Q (rFB i))) =
      (∏ i ∈ Finset.range p, (X - C (i : integralClosure ℤ FQ.SplittingField ⧸ Q))) + 1 := by
    rw [prod_roots_mod_Q Q FZ rFB hrF_prod]
    dsimp [FZ]
    simp only [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Polynomial.C_eq_natCast, Polynomial.map_natCast]
  -- Now introduce Splits Fact for Gal.restrict and Gal.galActionHom
  have : Fact ((FQ.map (algebraMap ℚ FQ.SplittingField)).Splits) := ⟨SplittingField.splits FQ⟩
  let σ0 : FQ.Gal := Gal.restrict FQ FQ.SplittingField σ
  let act : Equiv.Perm (FQ.rootSet FQ.SplittingField) := Gal.galActionHom FQ FQ.SplittingField σ0
  let π : Equiv.Perm (Fin p) := eF.symm.permCongr act
  have hπ : ∀ i, σ (rFB i : FQ.SplittingField) = (rFB (π i) : FQ.SplittingField) := by
    intro i
    have h1 : (act (eF i) : FQ.SplittingField) = σ (eF i : FQ.SplittingField) :=
      Gal.galActionHom_restrict FQ FQ.SplittingField σ (eF i)
    have h2 : (eF (π i) : FQ.SplittingField) = (act (eF i) : FQ.SplittingField) := by simp [π]
    exact h1.symm.trans h2.symm
  have hsign_π : Equiv.Perm.sign π = -1 :=
    sign_neg_one_of_frob_disc hq2 d hns Q σ hfrob rFB π hπ hFκ_prod hdisc
  refine ⟨σ0, ?_, ?_⟩
  · have h1 : Equiv.Perm.sign π = Equiv.Perm.sign act := Equiv.Perm.sign_permCongr eF.symm act
    rwa [← h1]
  · intro x hx
    have hfixσ : σ (x : FQ.SplittingField) = (x : FQ.SplittingField) :=
      (Gal.galActionHom_restrict FQ FQ.SplittingField σ x).symm.trans (congrArg Subtype.val hx)
    exact frobenius_derangement_of_lt hp hq hqp Q σ hfrob x.1 x.2 hfixσ

end FrobeniusFive

theorem OMA.solution : OMA.R_mo_514611_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p hle hp hlo hmod hsub hadd
  have he := FrobeniusFive.survivor p hle hp hlo hmod hsub hadd
  subst p
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact FrobeniusFive.odd_derangement_of_odd_disc (q := 5) hp (by decide)
    (by decide) 3 (by decide +kernel) (fun r F hf hr => FrobeniusFive.disc r F hf hr)
