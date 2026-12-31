import OMAStatements.S_mo_72924
import Mathlib
-- Credit: @pankajarm
open Polynomial LaurentPolynomial

theorem tl_nat {K : Type} [Field K] (p : K[X]) (n : ℕ) :
    (toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [coeff_toLaurent]
  have := Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective p.toFinsupp.coeff n
  exact this.trans rfl

theorem tl_neg {K : Type} [Field K] (p : K[X]) (n : ℕ) (hn : 0 < n) :
    (toLaurent p).coeff (-(n : ℤ)) = 0 := by
  rw [coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  simp at hm
  omega

theorem endRing_const {K : Type} [Field K] (p q : K[X])
    (h : toLaurent p = LaurentPolynomial.invert (toLaurent q)) :
    p = Polynomial.C (p.coeff 0) ∧ q = Polynomial.C (p.coeff 0) := by
  have key : ∀ n : ℕ, p.coeff n = q.coeff 0 * (if n = 0 then 1 else 0) ∧
      q.coeff n = p.coeff 0 * (if n = 0 then 1 else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := congrArg (fun f => f.coeff (0:ℤ)) h
      simp only [invert_apply, neg_zero] at this
      have a := tl_nat p 0
      have b := tl_nat q 0
      push_cast at a b
      refine ⟨?_, ?_⟩ <;> simp <;> [rw [← a, this, b]; rw [← b, ← this, a]]
    · have h1 := congrArg (fun f => f.coeff (n:ℤ)) h
      have h2 := congrArg (fun f => f.coeff (-(n:ℤ))) h
      simp only [invert_apply, neg_neg] at h1 h2
      rw [tl_nat, tl_neg q n hn] at h1
      rw [tl_nat, tl_neg p n hn] at h2
      simp [hn.ne', h1, ← h2]
  have e0 : q.coeff 0 = p.coeff 0 := by simpa using (key 0).1.symm
  refine ⟨?_, ?_⟩ <;> ext n <;> rw [Polynomial.coeff_C] <;>
    rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne', (key n).1]
  · simp [(key 0).2]
  · simp [hn.ne', (key n).2]

theorem OMA.solution : type_of% @OMA.S_mo_72924.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, q⟩, hpq⟩ hne
    have h : toLaurent p = LaurentPolynomial.invert (toLaurent q) := hpq
    obtain ⟨hp, hq⟩ := endRing_const p q h
    set a := p.coeff 0
    have ha : a ≠ 0 := by
      intro ha0
      apply hne
      apply Subtype.ext
      simp [hp, hq, ha0]
    have mem : ∀ b : K, (Polynomial.C b, Polynomial.C b) ∈ OMA.S_mo_72924.endRing K := by
      intro b
      change toLaurent (Polynomial.C b) = LaurentPolynomial.invert (toLaurent (Polynomial.C b))
      simp [Polynomial.toLaurent_C]
    refine IsUnit.of_mul_eq_one ⟨(Polynomial.C a⁻¹, Polynomial.C a⁻¹), mem _⟩ ?_
    apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_one]
    rw [hp, hq] at *
    ext1 <;> simp [← Polynomial.C_mul, ha]
  · refine ⟨Ideal.span {Polynomial.X}, ⊤, ⟨{Polynomial.X}, by simp⟩, ⟨{1}, by simp⟩, ?_, ?_, ?_⟩
    · rw [Ideal.map_top, Ideal.map_span]
      simp only [Set.image_singleton]
      rw [Ideal.span_singleton_eq_top]
      change IsUnit (toLaurent (Polynomial.X : K[X]))
      simp [Polynomial.toLaurent_X, isUnit_T]
    · left
      simp [Polynomial.X_ne_zero]
    · left
      rw [Ne, Ideal.span_singleton_eq_top]
      exact Polynomial.not_isUnit_X
