import OMAReductions.R_Transcendental_exp_mul_pi_transcendental_R1_H1_R1
import Mathlib

/-!
Lindemann's theorem: `Real.pi` is transcendental over `ℚ`.

Proof outline:
Assume `Real.pi` is algebraic over `ℚ`. Then `α = i * π : ℂ` is algebraic over `ℚ`, so it is a
root of some nonzero `f : ℤ[X]` with leading coefficient `a ≠ 0` and degree `d ≥ 1`.
Scaling the complex roots `r_1, ..., r_d` of `f` by `a` gives roots `s_i = a * r_i` of a monic
polynomial `g : ℤ[X]` of degree `d`.

The monic polynomial `F_C(X) = ∏_{S ⊆ Fin d} (X - ∑_{i ∈ S} s_i)` has coefficients given by
symmetric integer polynomials in `s_1, ..., s_d`; by the Fundamental Theorem of Symmetric
Polynomials (`MvPolynomial.esymmAlgHom_surjective`) and Vieta's formulas for `g`, `F_C` lifts to a
monic polynomial `F : ℤ[X]`. Factoring out `X ^ m` (where `m ≥ 1` counts subsets `S` with
`∑_{i ∈ S} r_i = 0`, including `∅`) gives a monic `G : ℤ[X]` of degree `M` with `G(0) ≠ 0` whose
roots (with multiplicity) are the nonzero sums `a * ∑_{i ∈ S} r_i`.

Since `exp(i * π) + 1 = 0`, expanding `∏_i (exp(r_i) + 1) = 0` yields
`m + ∑_{β ∈ H.aroots ℂ} exp(β) = 0`, where `H(X) = G(a * X) : ℤ[X]` has `H(0) = G(0) ≠ 0` and
degree `M`. Applying `LindemannWeierstrass.exp_polynomial_approx` to `H` for a sufficiently large
prime `p > max (|H(0)|, m, |a|)` produces `n : ℤ` (`p ∤ n`) and `gp : ℤ[X]` (`deg gp ≤ p * M - 1`)
with `‖n * exp(β) - p * gp(β)‖ ≤ c ^ p / (p - 1)!` for every `β ∈ H.aroots ℂ`.
Summing over `β` and multiplying by `a ^ (p * M)` yields an integer
`K = n * m * a ^ (p * M) + p * W` (since power sums of roots of monic `G : ℤ[X]` are integers)
which is not divisible by `p` (hence `1 ≤ |K|`), yet satisfies
`|K| ≤ M * (|a| ^ M * |c|) ^ p / (p - 1)! < 1` for large `p`, a contradiction.
-/

open scoped Nat
open Polynomial Filter

section Lindemann

private lemma finset_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ i ∈ s, (X - C (f i))) = ((s.val.map f).map fun t => X - C t).prod := by
  rw [Multiset.map_map]
  rfl

private lemma esymm_eval_mem_int {d : ℕ} {g : ℤ[X]}
    {s : Fin d → ℂ} (hs : g.map (algebraMap ℤ ℂ) = ∏ i : Fin d, (X - C (s i))) (k : ℕ) :
    ∃ z : ℤ, MvPolynomial.aeval s (MvPolynomial.esymm (Fin d) ℤ k) = (z : ℂ) := by
  by_cases hkd : k ≤ d
  · refine ⟨(-1) ^ k * g.coeff (d - k), ?_⟩
    have hcoeff : (g.map (algebraMap ℤ ℂ)).coeff (d - k) =
        (-1) ^ k * ((Finset.univ : Finset (Fin d)).val.map s).esymm k := by
      rw [hs, finset_prod_X_sub_C]
      have hcard : ((Finset.univ : Finset (Fin d)).val.map s).card = d := by simp
      have hsub : d - k ≤ ((Finset.univ : Finset (Fin d)).val.map s).card := by omega
      have h1 := Multiset.prod_X_sub_C_coeff ((Finset.univ : Finset (Fin d)).val.map s) hsub
      rw [hcard] at h1
      have hsub2 : d - (d - k) = k := by omega
      rwa [hsub2] at h1
    have hlhs : (g.map (algebraMap ℤ ℂ)).coeff (d - k) = (g.coeff (d - k) : ℂ) := by
      simp [Polynomial.coeff_map]
    have haeval : MvPolynomial.aeval s (MvPolynomial.esymm (Fin d) ℤ k) =
        ((Finset.univ : Finset (Fin d)).val.map s).esymm k := by
      rw [Finset.esymm_map_val]
      simp [MvPolynomial.esymm, map_sum, map_prod]
    rw [haeval]
    have heq : (g.coeff (d - k) : ℂ) =
        (-1 : ℂ) ^ k * ((Finset.univ : Finset (Fin d)).val.map s).esymm k := by
      rw [← hlhs, hcoeff]
    push_cast
    calc ((Finset.univ : Finset (Fin d)).val.map s).esymm k
        = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * ((Finset.univ : Finset (Fin d)).val.map s).esymm k) := by
          rw [← mul_assoc, ← mul_pow]
          simp
      _ = (-1 : ℂ) ^ k * (g.coeff (d - k) : ℂ) := by rw [← heq]
  · refine ⟨0, ?_⟩
    push Not at hkd
    have hemp : (Finset.univ : Finset (Fin d)).powersetCard k = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simp [hkd]
    simp [MvPolynomial.esymm, hemp]

private lemma aeval_symmetric_mem_int {d : ℕ} {g : ℤ[X]}
    {s : Fin d → ℂ} (hs : g.map (algebraMap ℤ ℂ) = ∏ i : Fin d, (X - C (s i)))
    {P : MvPolynomial (Fin d) ℤ} (hP : P.IsSymmetric) :
    ∃ z : ℤ, MvPolynomial.aeval s P = (z : ℂ) := by
  have hsurj := MvPolynomial.esymmAlgHom_surjective (σ := Fin d) ℤ (n := d) (by simp)
  obtain ⟨Q, hQ⟩ := hsurj ⟨P, hP⟩
  have hPeq : P = MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i.val + 1)) Q := by
    have := congrArg Subtype.val hQ
    rw [MvPolynomial.esymmAlgHom_apply] at this
    exact this.symm
  have he_ex : ∀ i : Fin d, ∃ z : ℤ,
      MvPolynomial.aeval s (MvPolynomial.esymm (Fin d) ℤ (i.val + 1)) = (z : ℂ) :=
    fun i => esymm_eval_mem_int hs (i.val + 1)
  choose e he using he_ex
  refine ⟨MvPolynomial.aeval e Q, ?_⟩
  rw [hPeq]
  have hcomp : MvPolynomial.aeval s
      (MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i.val + 1)) Q) =
      MvPolynomial.aeval (fun i : Fin d =>
        MvPolynomial.aeval s (MvPolynomial.esymm (Fin d) ℤ (i.val + 1))) Q := by
    rw [← AlgHom.comp_apply]
    congr 1
    ext i
    simp
  rw [hcomp, funext he]
  clear hQ hPeq hcomp
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma exists_roots_tuple_of_monic {g : ℤ[X]} (hg : g.Monic) :
    ∃ s : Fin g.natDegree → ℂ,
      g.map (algebraMap ℤ ℂ) = ∏ i : Fin g.natDegree, (X - C (s i)) ∧
      g.aroots ℂ = (Finset.univ : Finset (Fin g.natDegree)).val.map s := by
  have hg_c_monic : (g.map (algebraMap ℤ ℂ)).Monic := hg.map (algebraMap ℤ ℂ)
  have hg_c_deg : (g.map (algebraMap ℤ ℂ)).natDegree = g.natDegree := hg.natDegree_map _
  have hsplit : (g.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hcard : (g.aroots ℂ).card = g.natDegree := by
    rw [aroots_def, ← hg_c_deg]
    exact Polynomial.splits_iff_card_roots.mp hsplit
  have hlen : (g.aroots ℂ).toList.length = g.natDegree := by
    rw [Multiset.length_toList, hcard]
  let s : Fin g.natDegree → ℂ := fun i => (g.aroots ℂ).toList.get (i.cast hlen.symm)
  have hms : (Finset.univ : Finset (Fin g.natDegree)).val.map s = g.aroots ℂ := by
    have hlist : (List.finRange g.natDegree).map s = (g.aroots ℂ).toList := by
      apply List.ext_getElem
      · simp [hlen]
      · intro n h1 h2
        simp [s]
    change Multiset.map s (Multiset.ofList (List.finRange g.natDegree)) = g.aroots ℂ
    rw [Multiset.map_coe, hlist, Multiset.coe_toList]
  refine ⟨s, ?_, hms.symm⟩
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := g.map (algebraMap ℤ ℂ)) (by rw [← aroots_def, hcard, hg_c_deg])
  rw [hg_c_monic.leadingCoeff, map_one, one_mul, ← aroots_def, ← hms] at hfac
  rw [← hfac, finset_prod_X_sub_C]

private lemma sum_pow_roots_mem_int {G : ℤ[X]} (hG : G.Monic) (k : ℕ) :
    ∃ z : ℤ, ((G.aroots ℂ).map (· ^ k)).sum = (z : ℂ) := by
  obtain ⟨s, hs, hroots⟩ := exists_roots_tuple_of_monic hG
  let P : MvPolynomial (Fin G.natDegree) ℤ := ∑ i : Fin G.natDegree, (MvPolynomial.X i) ^ k
  have hsym : P.IsSymmetric := by
    intro σ
    simp only [P, map_sum, map_pow, MvPolynomial.rename_X]
    exact Equiv.sum_comp σ (fun i => (MvPolynomial.X i : MvPolynomial (Fin G.natDegree) ℤ) ^ k)
  obtain ⟨z, hz⟩ := aeval_symmetric_mem_int hs hsym
  refine ⟨z, ?_⟩
  rw [hroots, Multiset.map_map]
  have hsum : ((Finset.univ : Finset (Fin G.natDegree)).val.map ((· ^ k) ∘ s)).sum =
      ∑ i : Fin G.natDegree, s i ^ k := rfl
  rw [hsum]
  have hP : MvPolynomial.aeval s P = ∑ i : Fin G.natDegree, s i ^ k := by
    simp only [P, map_sum, map_pow, MvPolynomial.aeval_X]
  rw [← hP, hz]

private lemma degree_sum_monomial_lt {d : ℕ} (c : ℕ → ℤ) :
    ∀ n ≤ d, (∑ k ∈ Finset.range n, monomial k (c k)).degree < (d : WithBot ℕ) := by
  intro n hn
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (degree_add_le _ _).trans_lt ?_
    rw [max_lt_iff]
    refine ⟨ih (by omega), ?_⟩
    exact (degree_monomial_le n (c n)).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_le hn))

private lemma exists_monic_scaled_poly {f : ℤ[X]} (hf : f ≠ 0) (hd_pos : 1 ≤ f.natDegree) :
    ∃ (g : ℤ[X]) (r : Fin f.natDegree → ℂ),
      g.Monic ∧
      g.natDegree = f.natDegree ∧
      f.map (algebraMap ℤ ℂ) = C (f.leadingCoeff : ℂ) * ∏ i : Fin f.natDegree, (X - C (r i)) ∧
      g.map (algebraMap ℤ ℂ) = ∏ i : Fin f.natDegree, (X - C ((f.leadingCoeff : ℂ) * r i)) ∧
      f.aroots ℂ = (Finset.univ : Finset (Fin f.natDegree)).val.map r := by
  set d : ℕ := f.natDegree
  set a : ℤ := f.leadingCoeff
  have ha_ne : a ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have ha_c_ne : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
  have hf_c_deg : (f.map (algebraMap ℤ ℂ)).natDegree = d :=
    natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) f
  have hf_c_lc : (f.map (algebraMap ℤ ℂ)).leadingCoeff = (a : ℂ) := by
    rw [leadingCoeff, hf_c_deg, Polynomial.coeff_map]
    rfl
  have hsplit : (f.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hcard : (f.aroots ℂ).card = d := by
    rw [aroots_def, ← hf_c_deg]
    exact Polynomial.splits_iff_card_roots.mp hsplit
  have hlen : (f.aroots ℂ).toList.length = d := by
    rw [Multiset.length_toList, hcard]
  let r : Fin d → ℂ := fun i => (f.aroots ℂ).toList.get (i.cast hlen.symm)
  have hms : (Finset.univ : Finset (Fin d)).val.map r = f.aroots ℂ := by
    have hlist : (List.finRange d).map r = (f.aroots ℂ).toList := by
      apply List.ext_getElem
      · simp [hlen]
      · intro n h1 h2
        simp [r]
    change Multiset.map r (Multiset.ofList (List.finRange d)) = f.aroots ℂ
    rw [Multiset.map_coe, hlist, Multiset.coe_toList]
  have hf_fac : f.map (algebraMap ℤ ℂ) = C (a : ℂ) * ∏ i : Fin d, (X - C (r i)) := by
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := f.map (algebraMap ℤ ℂ)) (by rw [← aroots_def, hcard, hf_c_deg])
    rw [hf_c_lc, ← aroots_def, ← hms] at hfac
    rw [← hfac, finset_prod_X_sub_C]
  let g : ℤ[X] := X ^ d + ∑ k ∈ Finset.range d, monomial k (f.coeff k * a ^ (d - 1 - k))
  have hdeg_sum_lt : (∑ k ∈ Finset.range d, monomial k (f.coeff k * a ^ (d - 1 - k))).degree <
      (X ^ d : ℤ[X]).degree := by
    rw [degree_X_pow]
    exact degree_sum_monomial_lt (fun k => f.coeff k * a ^ (d - 1 - k)) d le_rfl
  have hg_monic : g.Monic := (monic_X_pow d).add_of_left hdeg_sum_lt
  have hg_deg : g.natDegree = d := by
    have hdeg_eq : g.degree = (d : WithBot ℕ) := by
      have := degree_add_eq_left_of_degree_lt hdeg_sum_lt
      rwa [degree_X_pow] at this
    exact natDegree_eq_of_degree_eq_some hdeg_eq
  have hg_comp : g.map (algebraMap ℤ ℂ) = ∏ i : Fin d, (X - C ((a : ℂ) * r i)) := by
    have hcomp_eq : (g.map (algebraMap ℤ ℂ)).comp (C (a : ℂ) * X) =
        (∏ i : Fin d, (X - C ((a : ℂ) * r i))).comp (C (a : ℂ) * X) := by
      have hLHS : (g.map (algebraMap ℤ ℂ)).comp (C (a : ℂ) * X) =
          C ((a : ℂ) ^ (d - 1)) * f.map (algebraMap ℤ ℂ) := by
        have hf_sum : f.map (algebraMap ℤ ℂ) =
            monomial d (a : ℂ) + ∑ k ∈ Finset.range d, monomial k (f.coeff k : ℂ) := by
          ext k
          simp only [coeff_add, coeff_monomial, finsetSum_coeff, Polynomial.coeff_map, eq_intCast]
          by_cases hkd : k < d
          · rw [if_neg (by omega), zero_add, Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; exact if_neg hjk
            · intro hk'; exact absurd (Finset.mem_range.mpr hkd) hk'
          · by_cases heq : k = d
            · subst heq
              rw [if_pos rfl, Finset.sum_eq_zero, add_zero]
              · rfl
              · intro j hj
                rw [Finset.mem_range] at hj
                exact if_neg (by omega)
            · rw [if_neg (by omega), zero_add, Finset.sum_eq_zero]
              · have := coeff_eq_zero_of_natDegree_lt (p := f) (show f.natDegree < k by omega)
                simp [this]
              · intro j hj
                rw [Finset.mem_range] at hj
                exact if_neg (by omega)
        have hg_map_eq : g.map (algebraMap ℤ ℂ) =
            X ^ d + ∑ k ∈ Finset.range d,
              monomial k ((f.coeff k : ℂ) * (a : ℂ) ^ (d - 1 - k)) := by
          simp only [g, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
            Polynomial.map_monomial, eq_intCast, Int.cast_mul, Int.cast_pow]
        rw [hg_map_eq, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.sum_comp, hf_sum, mul_add, Finset.mul_sum]
        congr 1
        · rw [mul_pow, ← map_pow, ← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul]
          congr 2
          have : d - 1 + 1 = d := by omega
          rw [← pow_succ, this]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
            ← C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul]
          congr 2
          have hpow : d - 1 - k + k = d - 1 := by omega
          calc (f.coeff k : ℂ) * (a : ℂ) ^ (d - 1 - k) * (a : ℂ) ^ k
              = (f.coeff k : ℂ) * ((a : ℂ) ^ (d - 1 - k) * (a : ℂ) ^ k) := by ring
            _ = (f.coeff k : ℂ) * (a : ℂ) ^ (d - 1) := by rw [← pow_add, hpow]
            _ = (a : ℂ) ^ (d - 1) * (f.coeff k : ℂ) := by ring
      have hRHS : (∏ i : Fin d, (X - C ((a : ℂ) * r i))).comp (C (a : ℂ) * X) =
          C ((a : ℂ) ^ (d - 1)) * f.map (algebraMap ℤ ℂ) := by
        rw [hf_fac, ← mul_assoc, ← map_mul]
        have hpow : (a : ℂ) ^ (d - 1) * (a : ℂ) = (a : ℂ) ^ d := by
          have : d - 1 + 1 = d := by omega
          rw [← pow_succ, this]
        rw [hpow, Polynomial.prod_comp]
        have hCprod : (C ((a : ℂ) ^ d) : ℂ[X]) = ∏ _i : Fin d, C (a : ℂ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
        rw [hCprod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [mul_sub, map_mul]
      rw [hLHS, hRHS]
    ext k
    have hk := congrArg (fun p : ℂ[X] => p.coeff k) hcomp_eq
    have hcoeff_comp : ∀ p : ℂ[X], (p.comp (C (a : ℂ) * X)).coeff k = p.coeff k * (a : ℂ) ^ k := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.add_comp, coeff_add, hp, hq, coeff_add, add_mul]
      | monomial n c =>
        rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
          C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
        by_cases hnk : n = k
        · subst hnk; simp
        · simp [hnk]
    rw [hcoeff_comp, hcoeff_comp] at hk
    exact mul_right_cancel₀ (pow_ne_zero k ha_c_ne) hk
  exact ⟨g, r, hg_monic, hg_deg, hf_fac, hg_comp, hms.symm⟩

private lemma exists_monic_subset_sum_poly {d : ℕ} {g : ℤ[X]}
    {s : Fin d → ℂ} (hs : g.map (algebraMap ℤ ℂ) = ∏ i : Fin d, (X - C (s i))) :
    ∃ F : ℤ[X], F.Monic ∧
      F.map (algebraMap ℤ ℂ) = ∏ S : Finset (Fin d), (X - C (∑ i ∈ S, s i)) := by
  let FC : ℂ[X] := ∏ S : Finset (Fin d), (X - C (∑ i ∈ S, s i))
  let FM : (MvPolynomial (Fin d) ℤ)[X] :=
    ∏ S : Finset (Fin d), (X - C (∑ i ∈ S, MvPolynomial.X i))
  have hFM_map : FM.map (MvPolynomial.aeval s).toRingHom = FC := by
    simp only [FM, FC, Polynomial.map_prod, Polynomial.map_sub, map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl fun S _ => ?_
    simp [map_sum]
  have hsym : ∀ k : ℕ, (FM.coeff k).IsSymmetric := by
    intro k σ
    have hren : FM.map ((MvPolynomial.rename σ :
        MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin d) ℤ).toRingHom) = FM := by
      simp only [FM, Polynomial.map_prod, Polynomial.map_sub, map_X, Polynomial.map_C]
      refine Fintype.prod_equiv (Equiv.finsetCongr σ) _ _ fun S => ?_
      congr 2
      change (MvPolynomial.rename σ) (∑ i ∈ S, MvPolynomial.X i) =
        ∑ j ∈ S.map σ.toEmbedding, MvPolynomial.X j
      rw [map_sum, Finset.sum_map]
      simp
    have := congrArg (fun p : (MvPolynomial (Fin d) ℤ)[X] => p.coeff k) hren
    simpa [Polynomial.coeff_map] using this
  have hcoeff_int : ∀ k : ℕ, ∃ z : ℤ, FC.coeff k = (z : ℂ) := by
    intro k
    obtain ⟨z, hz⟩ := aeval_symmetric_mem_int hs (hsym k)
    refine ⟨z, ?_⟩
    rw [← hFM_map, Polynomial.coeff_map]
    exact hz
  choose c hc using hcoeff_int
  let F : ℤ[X] := ∑ k ∈ Finset.range (FC.natDegree + 1), monomial k (c k)
  have hF_map : F.map (algebraMap ℤ ℂ) = FC := by
    ext k
    simp only [F, Polynomial.map_sum, Polynomial.map_monomial, finsetSum_coeff, coeff_monomial,
      eq_intCast]
    by_cases hle : k ≤ FC.natDegree
    · rw [Finset.sum_eq_single k]
      · simp [hc k]
      · intro j _ hjk; exact if_neg hjk
      · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk
    · rw [Finset.sum_eq_zero]
      · symm; exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro j hj
        rw [Finset.mem_range] at hj
        exact if_neg (by omega)
  have hFC_monic : FC.Monic := Polynomial.monic_prod_of_monic _ _ fun S _ => monic_X_sub_C _
  have hF_monic : F.Monic := by
    have hlc : (F.leadingCoeff : ℂ) = 1 := by
      have h1 : (F.map (algebraMap ℤ ℂ)).leadingCoeff = 1 := by
        rw [hF_map]; exact hFC_monic.leadingCoeff
      rw [leadingCoeff,
        natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) F,
        Polynomial.coeff_map] at h1
      exact h1
    exact_mod_cast hlc
  exact ⟨F, hF_monic, hF_map⟩

private lemma lindemann_final_bound {M p : ℕ} {a : ℤ} {c B : ℝ}
    (hM_pos : 1 ≤ M) (hp_pos : 1 ≤ p) (hB_eq : B = |(a : ℝ)| ^ M * |c|)
    (hsmall : B ^ (p - 1) / ((p - 1)! : ℝ) < 1 / ((M : ℝ) * (B + 1))) :
    |(a : ℝ)| ^ (p * M) * ((M : ℝ) * (c ^ p / ((p - 1)! : ℝ))) < 1 := by
  have hB_nonneg : 0 ≤ B := by rw [hB_eq]; positivity
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hfac_pos : (0 : ℝ) < ((p - 1)! : ℝ) := by positivity
  have hpow_le : c ^ p ≤ |c| ^ p := (le_abs_self (c ^ p)).trans_eq (abs_pow c p)
  have h1 : |(a : ℝ)| ^ (p * M) * ((M : ℝ) * (c ^ p / ((p - 1)! : ℝ))) ≤
      |(a : ℝ)| ^ (p * M) * ((M : ℝ) * (|c| ^ p / ((p - 1)! : ℝ))) := by
    gcongr
  have h2 : |(a : ℝ)| ^ (p * M) * ((M : ℝ) * (|c| ^ p / ((p - 1)! : ℝ))) =
      (M : ℝ) * (B * (B ^ (p - 1) / ((p - 1)! : ℝ))) := by
    have hBp : B ^ p = |(a : ℝ)| ^ (p * M) * |c| ^ p := by
      rw [hB_eq, mul_pow, ← pow_mul, mul_comm M p]
    have hpow : B ^ p = B * B ^ (p - 1) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1, pow_succ']
    calc |(a : ℝ)| ^ (p * M) * ((M : ℝ) * (|c| ^ p / ((p - 1)! : ℝ)))
        = (M : ℝ) * ((|(a : ℝ)| ^ (p * M) * |c| ^ p) / ((p - 1)! : ℝ)) := by ring
      _ = (M : ℝ) * (B ^ p / ((p - 1)! : ℝ)) := by rw [hBp]
      _ = (M : ℝ) * (B * (B ^ (p - 1) / ((p - 1)! : ℝ))) := by rw [hpow]; ring
  have h3 : (M : ℝ) * (B * (B ^ (p - 1) / ((p - 1)! : ℝ))) ≤
      (M : ℝ) * (B * (1 / ((M : ℝ) * (B + 1)))) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsmall.le hB_nonneg) hM_pos_r.le
  have h4 : (M : ℝ) * (B * (1 / ((M : ℝ) * (B + 1)))) < 1 := by
    have hdenom : 0 < (M : ℝ) * (B + 1) := by positivity
    rw [show (M : ℝ) * (B * (1 / ((M : ℝ) * (B + 1)))) =
        ((M : ℝ) * B) / ((M : ℝ) * (B + 1)) by ring]
    rw [div_lt_one hdenom]
    nlinarith
  linarith

private theorem transcendental_pi : Transcendental ℚ Real.pi := by
  intro hpi
  -- `i * π` is algebraic over `ℚ`.
  have hI_int : IsIntegral ℚ (Complex.I : ℂ) :=
    ⟨X ^ 2 + 1, by monicity!, by simp [Complex.I_sq]⟩
  have hpi_c_alg : IsAlgebraic ℚ (Real.pi : ℂ) := by
    obtain ⟨q, hq_ne, hq_eval⟩ := hpi
    refine ⟨q, hq_ne, ?_⟩
    have hmap : aeval (Real.pi : ℂ) q = ((aeval Real.pi q : ℝ) : ℂ) := by
      clear hq_ne hq_eval
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial k c => simp
    rw [hmap, hq_eval, Complex.ofReal_zero]
  have hapi_alg : IsAlgebraic ℚ (Complex.I * Real.pi : ℂ) :=
    isAlgebraic_iff_isIntegral.mpr (hI_int.mul (isAlgebraic_iff_isIntegral.mp hpi_c_alg))
  obtain ⟨q, hq_ne, hq_eval⟩ := hapi_alg
  -- Clear denominators of `q : ℚ[X]` to obtain nonzero `f : ℤ[X]` vanishing at `i * π`.
  let D : ℕ := ∏ k ∈ q.support, (q.coeff k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => (q.coeff k).pos
  let f : ℤ[X] := ∑ k ∈ q.support,
    monomial k ((q.coeff k).num * ((D / (q.coeff k).den : ℕ) : ℤ))
  have hf_map_Q : f.map (algebraMap ℤ ℚ) = C (D : ℚ) * q := by
    ext k
    simp only [f, Polynomial.map_sum, Polynomial.map_monomial, finsetSum_coeff, coeff_monomial,
      coeff_C_mul, eq_intCast]
    by_cases hk : k ∈ q.support
    · rw [Finset.sum_eq_single k]
      · simp only [ite_true]
        have hdvd : (q.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
        have hden_ne : ((q.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff k).pos.ne'
        have hmul : (D : ℚ) = ((D / (q.coeff k).den : ℕ) : ℚ) * ((q.coeff k).den : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel hdvd).symm
        rw [Int.cast_mul, Int.cast_natCast]
        calc ((q.coeff k).num : ℚ) * ((D / (q.coeff k).den : ℕ) : ℚ)
            = (((q.coeff k).num : ℚ) / ((q.coeff k).den : ℚ)) *
                (((D / (q.coeff k).den : ℕ) : ℚ) * ((q.coeff k).den : ℚ)) := by
                field_simp
          _ = q.coeff k * (D : ℚ) := by rw [← Rat.cast_def, ← hmul]; simp
          _ = (D : ℚ) * q.coeff k := mul_comm _ _
      · intro j _ hjk; exact if_neg hjk
      · intro hk'; exact absurd hk hk'
    · rw [Finset.sum_eq_zero]
      · rw [notMem_support_iff.mp hk, mul_zero]
      · intro j hj
        exact if_neg (fun h => hk (by subst h; exact hj))
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h0 : C (D : ℚ) * q = 0 := by rw [← hf_map_Q, hf0, Polynomial.map_zero]
    rcases mul_eq_zero.mp h0 with hD0 | hq0
    · have : (D : ℚ) = 0 := by simpa using congrArg (fun p : ℚ[X] => p.eval 0) hD0
      have hD0' : D = 0 := by exact_mod_cast this
      exact hD_pos.ne' hD0'
    · exact hq_ne hq0
  have hf_eval : aeval (Complex.I * Real.pi : ℂ) f = 0 := by
    have h1 : aeval (Complex.I * Real.pi : ℂ) (f.map (algebraMap ℤ ℚ)) =
        aeval (Complex.I * Real.pi : ℂ) f := by
      simp only [aeval_def, eval₂_map]
      congr 1
    rw [← h1, hf_map_Q, map_mul, hq_eval, mul_zero]
  have hf_deg_pos : 1 ≤ f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hd0] at hf_eval hf_ne
    have hc0 : f.coeff 0 = 0 := by
      rw [aeval_def, eval₂_C] at hf_eval
      exact Int.cast_eq_zero.mp hf_eval
    exact hf_ne (by simp [hc0])
  -- Scale roots of `f` by `a = f.leadingCoeff` to obtain monic `g : ℤ[X]`.
  set d : ℕ := f.natDegree
  set a : ℤ := f.leadingCoeff
  have ha_ne : a ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  have ha_c_ne : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
  obtain ⟨g, r, -, -, -, hg_fac, hf_roots⟩ := exists_monic_scaled_poly hf_ne hf_deg_pos
  -- Build monic `F : ℤ[X]` whose roots are all subset sums `a * ∑_{i ∈ S} r i`.
  obtain ⟨F, -, hF_fac⟩ := exists_monic_subset_sum_poly hg_fac
  have hF_fac' : F.map (algebraMap ℤ ℂ) =
      ∏ S : Finset (Fin d), (X - C ((a : ℂ) * ∑ i ∈ S, r i)) := by
    rw [hF_fac]
    refine Finset.prod_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
  -- Partition subsets into zero-sum `Z` (cardinality `m ≥ 1`) and nonzero-sum `N` (cardinality `M`).
  let Z : Finset (Finset (Fin d)) := Finset.univ.filter fun S => ∑ i ∈ S, r i = 0
  let N : Finset (Finset (Fin d)) := Finset.univ.filter fun S => ∑ i ∈ S, r i ≠ 0
  set m : ℕ := Z.card
  set M : ℕ := N.card
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr ⟨∅, by simp [Z]⟩
  have hunion : (Finset.univ : Finset (Finset (Fin d))) = Z ∪ N := by
    ext S; simp [Z, N, em]
  have hdisj : Disjoint Z N := by
    rw [Finset.disjoint_left]
    intro S hZ hN
    simp [Z] at hZ; simp [N] at hN; exact hN hZ
  have hF_split : F.map (algebraMap ℤ ℂ) =
      X ^ m * ∏ S ∈ N, (X - C ((a : ℂ) * ∑ i ∈ S, r i)) := by
    rw [hF_fac', hunion, Finset.prod_union hdisj]
    congr 1
    have : ∏ S ∈ Z, (X - C ((a : ℂ) * ∑ i ∈ S, r i)) = ∏ _S ∈ Z, (X : ℂ[X]) := by
      refine Finset.prod_congr rfl fun S hS => ?_
      simp [Z] at hS; simp [hS]
    rw [this, Finset.prod_const]
  -- Factor `F = X ^ m * G` in `ℤ[X]`.
  have hF_coeff_zero : ∀ k < m, F.coeff k = 0 := by
    intro k hk
    have h1 : (F.map (algebraMap ℤ ℂ)).coeff k = 0 := by
      rw [hF_split, Polynomial.coeff_X_pow_mul']
      simp [not_le.mpr hk]
    rw [Polynomial.coeff_map, eq_intCast, Int.cast_eq_zero] at h1
    exact h1
  let G : ℤ[X] := ∑ k ∈ Finset.range (F.natDegree + 1 - m), monomial k (F.coeff (k + m))
  have hm_le_deg : m ≤ F.natDegree := by
    have h1 : (F.map (algebraMap ℤ ℂ)).natDegree = F.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) F
    rw [hF_split] at h1
    have hprod_ne : (∏ S ∈ N, (X - C ((a : ℂ) * ∑ i ∈ S, r i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun S _ => X_sub_C_ne_zero _
    rw [natDegree_mul (pow_ne_zero m X_ne_zero) hprod_ne, natDegree_X_pow] at h1
    omega
  have hXG_eq_F : X ^ m * G = F := by
    ext k
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hk : m ≤ k
    · rw [if_pos hk]
      simp only [G, finsetSum_coeff, coeff_monomial]
      by_cases hkle : k ≤ F.natDegree
      · rw [Finset.sum_eq_single (k - m)]
        · simp [Nat.sub_add_cancel hk]
        · intro j _ hjk; exact if_neg hjk
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [Finset.sum_eq_zero]
        · symm; exact coeff_eq_zero_of_natDegree_lt (by omega)
        · intro j hj
          rw [Finset.mem_range] at hj
          exact if_neg (by omega)
    · rw [if_neg hk]
      symm; exact hF_coeff_zero k (by omega)
  have hG_fac : G.map (algebraMap ℤ ℂ) = ∏ S ∈ N, (X - C ((a : ℂ) * ∑ i ∈ S, r i)) := by
    have h1 : (X : ℂ[X]) ^ m * G.map (algebraMap ℤ ℂ) =
        X ^ m * ∏ S ∈ N, (X - C ((a : ℂ) * ∑ i ∈ S, r i)) := by
      rw [← hF_split, ← hXG_eq_F, Polynomial.map_mul, Polynomial.map_pow, map_X]
    exact mul_left_cancel₀ (pow_ne_zero m X_ne_zero) h1
  have hG_monic : G.Monic := by
    have hprod_monic : (G.map (algebraMap ℤ ℂ)).Monic := by
      rw [hG_fac]
      exact Polynomial.monic_prod_of_monic _ _ fun S _ => monic_X_sub_C _
    have hlc : (G.leadingCoeff : ℂ) = 1 := by
      have h1 := hprod_monic.leadingCoeff
      rw [leadingCoeff,
        natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) G,
        Polynomial.coeff_map] at h1
      exact h1
    exact_mod_cast hlc
  have hG_deg : G.natDegree = M := by
    have h1 : (G.map (algebraMap ℤ ℂ)).natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) G
    rw [hG_fac, natDegree_prod_of_monic _ _ fun S _ => monic_X_sub_C _] at h1
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hG_eval0_ne : G.eval 0 ≠ 0 := by
    intro h0
    have h1 : (G.map (algebraMap ℤ ℂ)).eval 0 = 0 := by
      rw [eval_map, ← aeval_def, show (0 : ℂ) = algebraMap ℤ ℂ 0 by simp,
        aeval_algebraMap_apply_eq_algebraMap_eval, h0, map_zero]
    rw [hG_fac, eval_prod] at h1
    simp only [eval_sub, eval_X, eval_C, zero_sub, Finset.prod_eq_zero_iff, neg_eq_zero,
      mul_eq_zero] at h1
    obtain ⟨S, hSN, ha0 | hsum0⟩ := h1
    · exact ha_c_ne ha0
    · simp [N] at hSN; exact hSN hsum0
  have hG_roots : G.aroots ℂ = N.val.map (fun S => (a : ℂ) * ∑ i ∈ S, r i) := by
    rw [aroots_def, hG_fac, finset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C]
  -- Define `H(X) = G(a * X)` whose roots are the nonzero sums `∑_{i ∈ S} r i`.
  let H : ℤ[X] := G.comp (C a * X)
  have hH_eval0_ne : H.eval 0 ≠ 0 := by
    dsimp only [H]
    simp [eval_comp, hG_eval0_ne]
  have hH_deg : H.natDegree = M := by
    dsimp only [H]
    rw [natDegree_comp, hG_deg, natDegree_C_mul_X _ ha_ne, mul_one]
  have hH_fac : H.map (algebraMap ℤ ℂ) =
      C ((a : ℂ) ^ M) * ∏ S ∈ N, (X - C (∑ i ∈ S, r i)) := by
    dsimp only [H]
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, map_X, eq_intCast,
      hG_fac, Polynomial.prod_comp]
    have hCprod : (C ((a : ℂ) ^ M) : ℂ[X]) = ∏ _S ∈ N, C (a : ℂ) := by
      rw [Finset.prod_const, map_pow]
    rw [hCprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun S _ => ?_
    simp [mul_sub, map_mul]
  have hH_roots : H.aroots ℂ = N.val.map (fun S => ∑ i ∈ S, r i) := by
    rw [aroots_def, hH_fac, Polynomial.roots_C_mul _ (pow_ne_zero M ha_c_ne),
      finset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C]
  -- Euler's identity gives `m + ∑_{S ∈ N} exp(∑_{i ∈ S} r i) = 0`.
  have hi_mem : (Complex.I * Real.pi : ℂ) ∈ f.aroots ℂ := by
    rw [mem_aroots]; exact ⟨hf_ne, hf_eval⟩
  rw [hf_roots, Multiset.mem_map] at hi_mem
  obtain ⟨i₀, -, hi₀⟩ := hi_mem
  have hprod_zero : ∏ i : Fin d, (Complex.exp (r i) + 1) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [hi₀, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  have hsum_exp : (m : ℂ) + ∑ S ∈ N, Complex.exp (∑ i ∈ S, r i) = 0 := by
    have hexpand : ∏ i : Fin d, (Complex.exp (r i) + 1) =
        ∑ S : Finset (Fin d), Complex.exp (∑ i ∈ S, r i) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [Complex.exp_sum]
    rw [hexpand, hunion, Finset.sum_union hdisj] at hprod_zero
    have hZ_sum : ∑ S ∈ Z, Complex.exp (∑ i ∈ S, r i) = (m : ℂ) := by
      have : ∑ S ∈ Z, Complex.exp (∑ i ∈ S, r i) = ∑ _S ∈ Z, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        simp [Z] at hS; simp [hS]
      rw [this]; simp [m]
    rw [hZ_sum] at hprod_zero
    exact hprod_zero
  have hM_pos : 1 ≤ M := by
    by_contra h0
    have hN_empty : N = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hN_empty, Finset.sum_empty, add_zero] at hsum_exp
    have : m = 0 := by exact_mod_cast hsum_exp
    omega
  -- Apply `LindemannWeierstrass.exp_polynomial_approx` to `H`.
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx H hH_eval0_ne
  set B : ℝ := |(a : ℝ)| ^ M * |c|
  have hB_nonneg : 0 ≤ B := mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hdenom_pos : 0 < (M : ℝ) * (B + 1) := mul_pos hM_pos_r (add_pos_of_nonneg_of_pos hB_nonneg one_pos)
  have htend : Tendsto (fun k : ℕ => B ^ k / (k ! : ℝ)) atTop (nhds 0) :=
    (Real.summable_pow_div_factorial B).tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop, B ^ k / (k ! : ℝ) < 1 / ((M : ℝ) * (B + 1)) :=
    htend.eventually (gt_mem_nhds (div_pos one_pos hdenom_pos))
  rw [eventually_atTop] at hev
  obtain ⟨L, hL⟩ := hev
  let bound : ℕ := max (L + 1) (max ((H.eval 0).natAbs + 1) (max (m + 1) (a.natAbs + 1)))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes bound
  have hp_sub_ge : L ≤ p - 1 := by omega
  have hp_gt_H0 : p > (H.eval 0).natAbs := by omega
  have hp_gt_m : m < p := by omega
  have hp_gt_a : a.natAbs < p := by omega
  obtain ⟨n, hpn, gp, hgp_deg, happrox⟩ := hc p hp_gt_H0 hp_prime
  rw [hH_deg] at hgp_deg
  -- Express `a ^ (p * M) * ∑_{S ∈ N} gp(β_S)` as an integer `W`.
  have hpow_int : ∀ k : ℕ, ∃ z : ℤ,
      ∑ S ∈ N, ((a : ℂ) * ∑ i ∈ S, r i) ^ k = (z : ℂ) := by
    intro k
    obtain ⟨z, hz⟩ := sum_pow_roots_mem_int hG_monic k
    refine ⟨z, ?_⟩
    rw [hG_roots, Multiset.map_map] at hz
    exact hz
  choose powSum hpowSum using hpow_int
  let W : ℤ := ∑ k ∈ Finset.range (p * M), gp.coeff k * a ^ (p * M - k) * powSum k
  have hW_eq : (a : ℂ) ^ (p * M) * ∑ S ∈ N, aeval (∑ i ∈ S, r i) gp = (W : ℂ) := by
    have hgp_lt : gp.natDegree < p * M := by
      have hpM_pos : 1 ≤ p * M := Nat.mul_pos hp_prime.one_le hM_pos
      omega
    have hsum_gp : ∀ S : Finset (Fin d),
        aeval (∑ i ∈ S, r i) gp =
          ∑ k ∈ Finset.range (p * M), (gp.coeff k : ℂ) * (∑ i ∈ S, r i) ^ k := by
      intro S
      rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℤ ℂ) hgp_lt]
      simp [eq_intCast]
    simp_rw [hsum_gp]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [W, Int.cast_sum, Int.cast_mul, Int.cast_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [← hpowSum k]
    calc (a : ℂ) ^ (p * M) * ∑ S ∈ N, (gp.coeff k : ℂ) * (∑ i ∈ S, r i) ^ k
        = ∑ S ∈ N, (a : ℂ) ^ (p * M) * ((gp.coeff k : ℂ) * (∑ i ∈ S, r i) ^ k) :=
          Finset.mul_sum ..
      _ = ∑ S ∈ N, (gp.coeff k : ℂ) * (a : ℂ) ^ (p * M - k) * ((a : ℂ) * ∑ i ∈ S, r i) ^ k := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [mul_pow]
          have hpow : (a : ℂ) ^ (p * M) = (a : ℂ) ^ (p * M - k) * (a : ℂ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
          rw [hpow]; ring
      _ = (gp.coeff k : ℂ) * (a : ℂ) ^ (p * M - k) * ∑ S ∈ N, ((a : ℂ) * ∑ i ∈ S, r i) ^ k :=
          (Finset.mul_sum ..).symm
  -- Define the nonzero integer `K = n * m * a ^ (p * M) + p * W`.
  let K : ℤ := n * (m : ℤ) * a ^ (p * M) + (p : ℤ) * W
  have hK_eq : (K : ℂ) =
      -(a : ℂ) ^ (p * M) *
        ∑ S ∈ N, (n • Complex.exp (∑ i ∈ S, r i) - p • aeval (∑ i ∈ S, r i) gp) := by
    have hsum_split :
        ∑ S ∈ N, (n • Complex.exp (∑ i ∈ S, r i) - p • aeval (∑ i ∈ S, r i) gp) =
          (n : ℂ) * (∑ S ∈ N, Complex.exp (∑ i ∈ S, r i)) -
            (p : ℂ) * (∑ S ∈ N, aeval (∑ i ∈ S, r i) gp) := by
      simp [zsmul_eq_mul, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_split, eq_neg_of_add_eq_zero_right hsum_exp]
    calc (K : ℂ)
        = (n : ℂ) * (m : ℂ) * (a : ℂ) ^ (p * M) + (p : ℂ) * (W : ℂ) := by simp [K]
      _ = (n : ℂ) * (m : ℂ) * (a : ℂ) ^ (p * M) +
            (p : ℂ) * ((a : ℂ) ^ (p * M) * ∑ S ∈ N, aeval (∑ i ∈ S, r i) gp) := by rw [hW_eq]
      _ = -(a : ℂ) ^ (p * M) *
            ((n : ℂ) * -(m : ℂ) - (p : ℂ) * ∑ S ∈ N, aeval (∑ i ∈ S, r i) gp) := by ring
  have hK_ne : K ≠ 0 := by
    intro hK0
    have hdvd : (p : ℤ) ∣ n * (m : ℤ) * a ^ (p * M) := ⟨-W, by linarith [hK0]⟩
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_int_prime.dvd_or_dvd hdvd with hnm | hap
    · rcases hp_int_prime.dvd_or_dvd hnm with hn | hm
      · exact hpn hn
      · have hle : p ≤ m := by
          exact_mod_cast Int.le_of_dvd (Int.natCast_pos.mpr hm_pos) hm
        omega
    · have ha_dvd : (p : ℤ) ∣ a := hp_int_prime.dvd_of_dvd_pow hap
      have hle : p ≤ a.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr ha_ne) (Int.natCast_dvd.mp ha_dvd)
      omega
  have hK_ge_one : (1 : ℝ) ≤ ‖(K : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hK_ne
  have hK_lt_one : ‖(K : ℂ)‖ < 1 := by
    rw [hK_eq, norm_mul, norm_neg, norm_pow, Complex.norm_intCast]
    have hsum_le :
        ‖∑ S ∈ N, (n • Complex.exp (∑ i ∈ S, r i) - p • aeval (∑ i ∈ S, r i) gp)‖ ≤
          (M : ℝ) * (c ^ p / ((p - 1)! : ℝ)) := by
      calc ‖∑ S ∈ N, (n • Complex.exp (∑ i ∈ S, r i) - p • aeval (∑ i ∈ S, r i) gp)‖
          ≤ ∑ S ∈ N, ‖n • Complex.exp (∑ i ∈ S, r i) - p • aeval (∑ i ∈ S, r i) gp‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _S ∈ N, (c ^ p / ((p - 1)! : ℝ)) := by
            refine Finset.sum_le_sum fun S hS => happrox ?_
            rw [hH_roots, Multiset.mem_map]
            exact ⟨S, hS, rfl⟩
        _ = (M : ℝ) * (c ^ p / ((p - 1)! : ℝ)) := by simp [M]
    have hmul_le :
        |(a : ℝ)| ^ (p * M) *
          ‖∑ S ∈ N, (n • Complex.exp (∑ i ∈ S, r i) - p • aeval (∑ i ∈ S, r i) gp)‖ ≤
          |(a : ℝ)| ^ (p * M) * ((M : ℝ) * (c ^ p / ((p - 1)! : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    exact hmul_le.trans_lt (lindemann_final_bound hM_pos hp_prime.one_le rfl (hL (p - 1) hp_sub_ge))
  linarith

end Lindemann

theorem OMA.solution : OMA.R_Transcendental_exp_mul_pi_transcendental_R1_H1_R1.H1 :=
  transcendental_pi
