import OMAStatements.S_mo_45318
import Mathlib

namespace OMA_mo_45318_aux

open Classical Finset Polynomial

/-! ### Part 1: Sylvester's theorem on the numerical semigroup ⟨p, q⟩ -/

def isRep (p q n : ℕ) : Prop :=
  ∃ a b : ℕ, a * p + b * q = n

noncomputable def gaps (p q : ℕ) : Finset ℕ :=
  (range ((p - 1) * (q - 1))).filter (fun n => ¬ isRep p q n)

lemma rep_iff_not_rep_symm {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (hn : n < (p - 1) * (q - 1)) :
    isRep p q n ↔ ¬ isRep p q ((p - 1) * (q - 1) - 1 - n) := by
  have hN : (p - 1) * (q - 1) + p + q = p * q + 1 := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    ring
  refine ⟨fun ⟨a, b, h⟩ ⟨c, d, h'⟩ => (frobeniusNumber_pair hcop hp hq).1
    ((AddSubmonoid.mem_closure_pair _ _ _).2 ⟨a + c, b + d, by simp [add_mul]; omega⟩), fun hnot => ?_⟩
  obtain ⟨b, hb, hm⟩ := Nat.exists_mul_mod_eq_of_coprime n hcop.symm (by omega : p ≠ 0)
  rcases le_or_gt (q * b) n with hle | hlt
  · obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' hle).1 hm
    exact ⟨a, b, by rw [mul_comm a, mul_comm b]; omega⟩
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hlt.le).1 hm.symm
    obtain ⟨c, hc⟩ : ∃ c, p = b + 1 + c := Nat.exists_eq_add_of_le hb
    obtain _ | k := k
    · omega
    refine (hnot ⟨k, c, ?_⟩).elim
    have : p * q = q * b + q + c * q := by rw [hc]; ring
    rw [mul_add_one, mul_comm p] at hk
    omega

lemma two_mul_card_gaps {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    2 * (gaps p q).card = (p - 1) * (q - 1) := by
  unfold gaps
  conv_rhs => rw [← card_range ((p - 1) * (q - 1)), ← card_filter_add_card_filter_not (isRep p q)]
  rw [two_mul]
  congr 1
  rw [card_filter, card_filter, ← sum_range_reflect]
  exact sum_congr rfl fun n hn => by simp [rep_iff_not_rep_symm hp hq hcop (mem_range.1 hn)]

/-! ### Part 2: Milnor number μ = (p - 1) * (q - 1) -/

lemma finrank_milnor (p q : ℕ) :
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span ({MvPolynomial.X 0 ^ (p - 1), MvPolynomial.X 1 ^ (q - 1)} :
        Set (MvPolynomial (Fin 2) ℂ))) = (p - 1) * (q - 1) := by
  let c (x : Fin (p - 1) × Fin (q - 1)) : Fin 2 →₀ ℕ := .single 0 x.1.val + .single 1 x.2.val
  have hc : Function.Injective c := fun x y h => by
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp [c] at h0 h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  let F : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] (Fin (p - 1) × Fin (q - 1) → ℂ) :=
    LinearMap.pi fun x => MvPolynomial.lcoeff ℂ (c x)
  have hF : Function.Surjective F := fun f => ⟨∑ x, MvPolynomial.monomial (c x) (f x), by
    ext y
    simp [F, hc.eq_iff]⟩
  have hI : (Ideal.span ({MvPolynomial.X 0 ^ (p - 1), MvPolynomial.X 1 ^ (q - 1)} :
      Set (MvPolynomial (Fin 2) ℂ))).restrictScalars ℂ = LinearMap.ker F := by
    ext P
    have := MvPolynomial.mem_ideal_span_monomial_image (x := P)
      (s := {.single 0 (p - 1), .single 1 (q - 1)})
    simp [Set.image_pair, ← MvPolynomial.X_pow_eq_monomial, -Finsupp.single_tsub] at this
    rw [Submodule.restrictScalars_mem, this, LinearMap.mem_ker]
    constructor
    · intro h
      ext x
      by_contra hx
      have := h _ hx
      simp [c] at this
      omega
    · intro h d hd
      by_contra! hc
      have hd' : c (⟨d 0, by omega⟩, ⟨d 1, by omega⟩) = d := by ext k; fin_cases k <;> simp [c]
      exact hd (hd' ▸ congrFun h _)
  exact ((Submodule.quotEquivOfEq _ _ hI).trans (F.quotKerEquivOfSurjective hF)).finrank_eq.trans (by simp)

/-! ### Part 3: δ-invariant = (gaps p q).card -/

lemma finrank_delta {p q : ℕ} (hcop : Nat.Coprime p q) :
    Module.finrank ℂ (ℂ[X] ⧸
      Subalgebra.toSubmodule (Algebra.adjoin ℂ ({X ^ p, X ^ q} : Set ℂ[X]))) = (gaps p q).card := by
  let F : ℂ[X] →ₗ[ℂ] (gaps p q → ℂ) := LinearMap.pi fun n => lcoeff ℂ n.1
  have hF : Function.Surjective F := fun f => ⟨∑ n, monomial n.1 (f n), by
    ext m
    simp [F, coeff_monomial]⟩
  have hS : Subalgebra.toSubmodule (Algebra.adjoin ℂ ({X ^ p, X ^ q} : Set ℂ[X])) =
      LinearMap.ker F := by
    apply le_antisymm
    · rw [Algebra.adjoin_eq_span, Submodule.span_le]
      intro P hP
      obtain ⟨a, b, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 hP
      ext ⟨n, hn⟩
      simp [F, ← pow_mul, ← pow_add, coeff_X_pow]
      rintro rfl
      exact (mem_filter.1 hn).2 ⟨a, b, by ring⟩
    · intro P hP
      rw [P.as_sum_support_C_mul_X_pow]
      refine sum_mem fun n hn => ?_
      have : isRep p q n := by
        by_contra h
        refine mem_support_iff.1 hn (congrFun hP ⟨n, mem_filter.2 ⟨mem_range.2 ?_, h⟩⟩)
        exact not_le.1 fun hle => h <|
          Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le p q n (by simp [hcop.gcd_eq_one]) hle
      obtain ⟨a, b, rfl⟩ := this
      rw [← smul_eq_C_mul, pow_add, pow_mul', pow_mul']
      exact Subalgebra.smul_mem _ (mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
        (pow_mem (Algebra.subset_adjoin (by simp)) _)) _
  exact ((Submodule.quotEquivOfEq _ _ hS).trans (F.quotKerEquivOfSurjective hF)).finrank_eq.trans (by simp)

end OMA_mo_45318_aux

open OMA_mo_45318_aux in
theorem OMA.solution : type_of% @OMA.S_mo_45318.main := by
  intro p q hp hq hcop
  rw [finrank_milnor p q, finrank_delta hcop, two_mul_card_gaps hp hq hcop]
