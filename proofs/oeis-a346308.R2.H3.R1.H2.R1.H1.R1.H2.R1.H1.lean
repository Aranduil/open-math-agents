import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H2_R1

/-!
A sixth-power estimate for the common Beatty count

For n > 0 take s = B + floor(log base 4096 of n). Simultaneous approximation
at precision 1/(16 n) gives a rational grid of size m with n < m ≤ (16 n)^2.
As 4096 = 4^6, for s ≥ 5 we still have 2m ≤ 2^(32s). The finite Fourier
estimate on the grid costs at most a cubic in s times 2^s. For a fixed
large enough B this is absorbed by 4^s, and raising to the sixth power
now costs only a constant times n. The two edge errors are bounded by
the telescoping formula centered_count.

The multiplicative spacing estimate is proved here. The auxiliary
polynomial argument puts exceptional triples on finitely many rational
planes. On each plane the two-variable bound follows from rational
approximation with exponent 9/4. Both arguments use the polynomial
nonvanishing lemma of Roth. In the Taylor estimate the weight loss is
at most 1/64 and the surviving terms have weight at least 30m/64.
After clearing denominators the exponential rate is bounded by
1 + 1/40 - 270/257 < 0.

Adapted from the LTS proofs and reductions for A346308 by @MonMothma1ABY,
@sashaMSU and the Roth formalization used in mo-67057.R1.H2.
Source references below mark the reused declarations and adaptations.
The plane argument follows Schmidt's subspace theorem as in J.-H. Evertse,
Notes on Diophantine Approximation, Theorem 10.1.2. For the discrepancy
background see Dick, Goda, Larcher, Pillichshammer and Suzuki, arXiv:2502.06202,
pp. 29–30. The proof uses only the indicated import.
-/

namespace RothPart2
open Finset MvPolynomial

noncomputable def divDeriv {R : Type*} [CommRing R] {m : ℕ}
    (α : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R :=
  ∑ β ∈ P.support, if α ≤ β then
    monomial (β-α) ((∏ j, (Nat.choose (β j) (α j) : R)) * coeff β P) else 0

def DegLe {R : Type*} [CommRing R] {m : ℕ} (P : MvPolynomial (Fin m) R)
    (d : Fin m → ℕ) := ∀ β ∈ P.support, ∀ j, β j ≤ d j

def VanishesBelow {R : Type*} [CommRing R] {m : ℕ} (P : MvPolynomial (Fin m) R)
    (ξ : Fin m → R) (d : Fin m → ℕ) (θ : ℝ) : Prop :=
  ∀ α : Fin m →₀ ℕ, (∑ j, (α j : ℝ) / d j) < θ → eval ξ (divDeriv α P) = 0

section
variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

lemma coeff_divDeriv (α β : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    coeff β (divDeriv α P) =
    (∏ j, (Nat.choose ((β+α) j) (α j) : R)) * coeff (β+α) P := by
  rw [divDeriv, coeff_sum, Finset.sum_eq_single (β+α)]
  · rw [if_pos (le_add_self : α ≤ β+α), add_tsub_cancel_right, coeff_monomial, if_pos rfl]
  · intro c hc ne
    split
    next h =>
      have hn : c-α ≠ β := fun e => ne (by rw [← e, tsub_add_cancel_of_le h])
      simp [coeff_monomial, hn]
    · simp
  · intro h
    simp [notMem_support_iff.mp h]

lemma divDeriv_monomial (α β : Fin m →₀ ℕ) (c : R) :
    divDeriv α (monomial β c) = if α ≤ β then
      monomial (β-α) ((∏ j, (Nat.choose (β j) (α j) : R)) * c) else 0 := by
  by_cases hc : c = 0
  · subst c; simp [divDeriv]
  classical
  rw [divDeriv, support_monomial, if_neg hc]
  simp [coeff_monomial]

lemma divDeriv_add (α : Fin m →₀ ℕ) (P Q : MvPolynomial (Fin m) R) :
    divDeriv α (P+Q) = divDeriv α P + divDeriv α Q := by
  ext
  simp [coeff_divDeriv, mul_add]

lemma divDeriv_zero (P : MvPolynomial (Fin m) R) : divDeriv 0 P = P := by
  ext
  simp [coeff_divDeriv]

lemma divDeriv_sum {ι : Type*} (α : Fin m →₀ ℕ) (s : Finset ι)
    (P : ι → MvPolynomial (Fin m) R) :
    divDeriv α (∑ i ∈ s, P i) = ∑ i ∈ s, divDeriv α (P i) := by
  ext
  simp [coeff_divDeriv, coeff_sum, Finset.mul_sum]

lemma divDeriv_map (f : R →+* S) (α : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (divDeriv α P) = divDeriv α (MvPolynomial.map f P) := by
  ext
  simp [coeff_divDeriv, coeff_map]

lemma degLe_map (f : R →+* S) {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ}
    (h : DegLe P d) : DegLe (MvPolynomial.map f P) d := by
  intro b hb
  apply h
  contrapose! hb
  simp [coeff_map, notMem_support_iff.mp hb]

lemma degLe_divDeriv {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ}
    (h : DegLe P d) (α : Fin m →₀ ℕ) : DegLe (divDeriv α P) d := by
  intro b hb j
  have hmem : b+α ∈ P.support := by
    rw [mem_support_iff, coeff_divDeriv] at hb
    exact mem_support_iff.mpr (right_ne_zero_of_mul hb)
  exact (Nat.le_add_right (b j) (α j)).trans (h _ hmem j)

end

end RothPart2

namespace RothPart2
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L350-L495 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma divDeriv_mul {R : Type*} [CommRing R] {m : ℕ} (γ : Fin m →₀ ℕ)
    (P Q : MvPolynomial (Fin m) R) :
    divDeriv γ (P * Q) =
      ∑ ab ∈ HasAntidiagonal.antidiagonal γ, divDeriv ab.1 P * divDeriv ab.2 Q := by
  classical
  -- Prove by bilinearity on monomials!
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial v d =>
      rw [MvPolynomial.monomial_mul, divDeriv_monomial]
      have hterm : ∀ ab : (Fin m →₀ ℕ) × (Fin m →₀ ℕ),
          divDeriv ab.1 (MvPolynomial.monomial u c) * divDeriv ab.2 (MvPolynomial.monomial v d) =
          if ab.1 ≤ u ∧ ab.2 ≤ v then
            MvPolynomial.monomial ((u - ab.1) + (v - ab.2))
              (((∏ j : Fin m, (Nat.choose (u j) (ab.1 j) : R)) *
                (∏ j : Fin m, (Nat.choose (v j) (ab.2 j) : R))) * (c * d))
          else 0 := by
        intro ab
        rw [divDeriv_monomial, divDeriv_monomial]
        by_cases h1 : ab.1 ≤ u <;> by_cases h2 : ab.2 ≤ v
        · simp only [h1, h2, and_self, ↓reduceIte, MvPolynomial.monomial_mul]
          congr 1; ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [hterm]
      ext w
      rw [MvPolynomial.coeff_sum]
      by_cases hle : γ ≤ u + v
      · rw [if_pos hle, MvPolynomial.coeff_monomial]
        by_cases hw : u + v - γ = w
        · rw [if_pos hw]
          have hchoose : (∏ j : Fin m, (Nat.choose ((u + v) j) (γ j) : R)) =
              ∑ ab ∈ HasAntidiagonal.antidiagonal γ,
                (∏ j : Fin m, (Nat.choose (u j) (ab.1 j) : R)) *
                (∏ j : Fin m, (Nat.choose (v j) (ab.2 j) : R)) := by
            have h1 : (∏ j : Fin m, (Nat.choose ((u + v) j) (γ j) : R)) =
                ∏ j : Fin m, ∑ k ∈ HasAntidiagonal.antidiagonal (γ j),
                  (Nat.choose (u j) k.1 : R) * (Nat.choose (v j) k.2 : R) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              simp only [Finsupp.add_apply]
              rw [Nat.add_choose_eq]
              push_cast
              rfl
            rw [h1, Finset.prod_univ_sum]
            -- Biject `Fintype.piFinset (fun j => antidiagonal (γ j))` with `antidiagonal γ`!
            refine Finset.sum_bij
              (fun f _ => (Finsupp.equivFunOnFinite.symm (fun j => (f j).1),
                           Finsupp.equivFunOnFinite.symm (fun j => (f j).2)))
              ?_ ?_ ?_ ?_
            · intro f hf
              rw [HasAntidiagonal.mem_antidiagonal]
              ext j
              have hj := HasAntidiagonal.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hf j)
              simpa [Finsupp.equivFunOnFinite] using hj
            · intro f₁ _ f₂ _ hfeq
              funext j
              have h1' : (f₁ j).1 = (f₂ j).1 := by
                have := congrArg (fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => p.1 j) hfeq
                simpa [Finsupp.equivFunOnFinite] using this
              have h2' : (f₁ j).2 = (f₂ j).2 := by
                have := congrArg (fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => p.2 j) hfeq
                simpa [Finsupp.equivFunOnFinite] using this
              exact Prod.ext h1' h2'
            · intro ab hab
              have hab' := HasAntidiagonal.mem_antidiagonal.mp hab
              refine ⟨fun j => (ab.1 j, ab.2 j), ?_, ?_⟩
              · refine Fintype.mem_piFinset.mpr fun j => HasAntidiagonal.mem_antidiagonal.mpr ?_
                have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
                simpa using this
              · ext j <;> simp [Finsupp.equivFunOnFinite]
            · intro f _
              simp [Finset.prod_mul_distrib]
          rw [hchoose, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hab' := mem_antidiagonal.mp hab
          by_cases h12 : ab.1 ≤ u ∧ ab.2 ≤ v
          · rw [if_pos h12, MvPolynomial.coeff_monomial]
            have hsub : u - ab.1 + (v - ab.2) = w := by
              rw [← hw]
              ext j
              have h1 := h12.1 j
              have h2 := h12.2 j
              have h3 : ab.1 j + ab.2 j = γ j := by
                have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
                simpa using this
              simp only [Finsupp.add_apply, Finsupp.tsub_apply]
              omega
            rw [if_pos hsub]
          · rw [if_neg h12, MvPolynomial.coeff_zero]
            have hzero : (∏ j : Fin m, (Nat.choose (u j) (ab.1 j) : R)) *
                (∏ j : Fin m, (Nat.choose (v j) (ab.2 j) : R)) = 0 := by
              push Not at h12
              by_cases h1 : ab.1 ≤ u
              · have h2 := h12 h1
                obtain ⟨j, hj⟩ : ∃ j, v j < ab.2 j := by
                  by_contra hall
                  push Not at hall
                  exact h2 fun j => hall j
                have hprod : (∏ i : Fin m, (Nat.choose (v i) (ab.2 i) : R)) = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                  simp [Nat.choose_eq_zero_of_lt hj]
                rw [hprod, mul_zero]
              · obtain ⟨j, hj⟩ : ∃ j, u j < ab.1 j := by
                  by_contra hall
                  push Not at hall
                  exact h1 fun j => hall j
                have hprod : (∏ i : Fin m, (Nat.choose (u i) (ab.1 i) : R)) = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                  simp [Nat.choose_eq_zero_of_lt hj]
                rw [hprod, zero_mul]
            rw [hzero, zero_mul]
        · rw [if_neg hw]
          symm
          refine Finset.sum_eq_zero fun ab hab => ?_
          split_ifs with h12
          · rw [MvPolynomial.coeff_monomial, if_neg]
            intro heq
            apply hw
            rw [← heq]
            have hab' := mem_antidiagonal.mp hab
            ext j
            have h1 := h12.1 j
            have h2 := h12.2 j
            have h3 : ab.1 j + ab.2 j = γ j := by
              have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
              simpa using this
            simp only [Finsupp.add_apply, Finsupp.tsub_apply]
            omega
          · simp
      · rw [if_neg hle, MvPolynomial.coeff_zero]
        symm
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hnot : ¬ (ab.1 ≤ u ∧ ab.2 ≤ v) := by
          rintro ⟨h1, h2⟩
          apply hle
          have hab' := mem_antidiagonal.mp hab
          rw [← hab']
          exact add_le_add h1 h2
        rw [if_neg hnot, MvPolynomial.coeff_zero]
    | add Q₁ Q₂ ih₁ ih₂ =>
      simp only [mul_add, divDeriv_add, ih₁, ih₂, Finset.sum_add_distrib]
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [add_mul, divDeriv_add, ih₁, ih₂, Finset.sum_add_distrib]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L498-L527 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma divDeriv_single_one_eq_pderiv {R : Type*} [CommRing R] {m : ℕ} (j : Fin m)
    (P : MvPolynomial (Fin m) R) :
    divDeriv (Finsupp.single j 1) P = MvPolynomial.pderiv j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [divDeriv_monomial, MvPolynomial.pderiv_monomial]
    by_cases h : Finsupp.single j 1 ≤ u
    · have huj : 1 ≤ u j := by simpa using h j
      rw [if_pos h]
      have hprod : (∏ i : Fin m, (Nat.choose (u i) (Finsupp.single j 1 i) : R)) = (u j : R) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have herase : ∏ i ∈ Finset.univ.erase j,
            (Nat.choose (u i) (Finsupp.single j 1 i) : R) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [Finsupp.single_eq_of_ne hij]
        simp [herase]
      rw [hprod, mul_comm]
    · have huj : u j = 0 := by
        by_contra hne
        apply h
        intro i
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [Finsupp.single_eq_of_ne hij]
      rw [if_neg h, huj]
      simp
  | add P₁ P₂ ih₁ ih₂ =>
    rw [divDeriv_add, map_add, ih₁, ih₂]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L530-L610 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma eval_eq_taylor_divDeriv {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (d : Fin m → ℕ) (hP : DegLe P d) (x ξ : Fin m → R) :
    let Box := Fintype.piFinset fun j : Fin m => Finset.range (d j + 1)
    MvPolynomial.eval x P =
      ∑ α ∈ Box,
        MvPolynomial.eval ξ (divDeriv (Finsupp.equivFunOnFinite.symm α) P) *
          ∏ j : Fin m, (x j - ξ j) ^ (α j) := by
  classical
  intro Box
  -- Reduce by linearity to `P = ∑ β ∈ P.support, monomial β (coeff β P)`.
  have hPeq : P = ∑ β ∈ P.support, MvPolynomial.monomial β (MvPolynomial.coeff β P) :=
    P.as_sum
  conv_lhs => rw [hPeq]
  rw [map_sum]
  have hterm : ∀ β ∈ P.support,
      MvPolynomial.eval x (MvPolynomial.monomial β (MvPolynomial.coeff β P)) =
      ∑ α ∈ Box,
        MvPolynomial.eval ξ (divDeriv (Finsupp.equivFunOnFinite.symm α)
          (MvPolynomial.monomial β (MvPolynomial.coeff β P))) *
          ∏ j : Fin m, (x j - ξ j) ^ (α j) := by
    intro β hβ
    rw [MvPolynomial.eval_monomial]
    have hexp : (∏ j : Fin m, x j ^ β j) =
        ∏ j : Fin m, ∑ k ∈ Finset.range (d j + 1),
          if k ≤ β j then (Nat.choose (β j) k : R) * (x j - ξ j) ^ k * (ξ j) ^ (β j - k) else 0 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hbd : β j ≤ d j := hP β hβ j
      have h1 : x j = (x j - ξ j) + ξ j := by ring
      conv_lhs => rw [h1, add_pow]
      have hsub : Finset.range (β j + 1) ⊆ Finset.range (d j + 1) :=
        Finset.range_mono (Nat.succ_le_succ hbd)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkle : k ≤ β j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_pos hkle]; ring
      · intro k _ hk
        have hgt : ¬ k ≤ β j := by
          intro hle; exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        rw [if_neg hgt]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hexp,
      Finset.prod_univ_sum (t := fun j => Finset.range (d j + 1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [divDeriv_monomial]
    let αf : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    by_cases hle : αf ≤ β
    · have hle' : ∀ j, α j ≤ β j := fun j => by simpa [αf] using hle j
      rw [if_pos hle, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hite : (∏ j : Fin m,
          if α j ≤ β j then (Nat.choose (β j) (α j) : R) * (x j - ξ j) ^ α j * ξ j ^ (β j - α j) else 0) =
          (∏ j : Fin m, (Nat.choose (β j) (α j) : R)) *
          (∏ j : Fin m, (x j - ξ j) ^ α j) *
          (∏ j : Fin m, ξ j ^ (β j - α j)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [if_pos (hle' j)]
      rw [hite]
      have hsub_eq : (∏ j : Fin m, ξ j ^ (β - αf) j) = ∏ j : Fin m, ξ j ^ (β j - α j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [αf]
      have hch_eq : (∏ j : Fin m, (Nat.choose (β j) (αf j) : R)) =
          ∏ j : Fin m, (Nat.choose (β j) (α j) : R) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [αf]
      rw [hsub_eq, hch_eq]
      ring
    · rw [if_neg hle, map_zero, zero_mul]
      obtain ⟨j, hj⟩ : ∃ j, ¬ α j ≤ β j := by
        by_contra hall
        push Not at hall
        exact hle fun j => by simpa [αf] using hall j
      have hz : (∏ i : Fin m,
          if α i ≤ β i then (Nat.choose (β i) (α i) : R) * (x i - ξ i) ^ α i * ξ i ^ (β i - α i) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hz, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [hPeq]
  rw [divDeriv_sum, map_sum]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L619-L655 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma exists_eval_divDeriv_ne_zero {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} (hP : P ≠ 0) (ξ : Fin m → R) :
    ∃ α : Fin m →₀ ℕ, MvPolynomial.eval ξ (divDeriv α P) ≠ 0 := by
  classical
  -- Use `d j = sup of β j over support P`, then apply Taylor at `X`? Even simpler:
  -- Work by induction on total degree or use `P(X + ξ) ≠ 0` directly via `MvPolynomial.aeval`!
  -- Actually `eval_eq_taylor_divDeriv` over `MvPolynomial (Fin m) R` itself, with `x j = X j` and `ξ' j = C (ξ j)`!
  let d : Fin m → ℕ := fun j => P.support.sup fun β => β j
  have hdeg : DegLe P d := fun β hβ j => Finset.le_sup (f := fun γ : Fin m →₀ ℕ => γ j) hβ
  have hdegC : DegLe (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R)) P) d :=
    degLe_map (MvPolynomial.C (σ := Fin m) (R := R)) hdeg
  by_contra hall
  push Not at hall
  have hzero : MvPolynomial.eval MvPolynomial.X
      (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R)) P) = 0 := by
    rw [eval_eq_taylor_divDeriv _ d hdegC MvPolynomial.X (fun j => MvPolynomial.C (ξ j))]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [← divDeriv_map]
    have hev : MvPolynomial.eval (fun j => MvPolynomial.C (ξ j))
        (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R))
          (divDeriv (Finsupp.equivFunOnFinite.symm α) P)) =
        MvPolynomial.C (MvPolynomial.eval ξ (divDeriv (Finsupp.equivFunOnFinite.symm α) P)) := by
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
    rw [hev, hall, map_zero, zero_mul]
  have hid : MvPolynomial.eval MvPolynomial.X
      (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R)) P) = P := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact hP (hid.symm.trans hzero)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L686-L779 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma poly_derivative_ratio_const {K : Type*} [Field K] [CharZero K]
    (g Δ : Polynomial K) (hΔ : Δ ≠ 0)
    (h : Δ * g.derivative = g * Δ.derivative) :
    ∃ q : K, g = Polynomial.C q * Δ := by
  let q := g / Δ
  let r := g % Δ
  have hdiv : g = Δ * q + r := by
    have := EuclideanDomain.div_add_mod g Δ
    simpa [q, r] using this.symm
  have hr_deg : r.degree < Δ.degree := Polynomial.degree_mod_lt g hΔ
  have hdiff : Δ * (Δ * q.derivative + r.derivative) = r * Δ.derivative := by
    have h1 : g.derivative = Δ.derivative * q + Δ * q.derivative + r.derivative := by
      conv_lhs => rw [hdiv]
      rw [Polynomial.derivative_add, Polynomial.derivative_mul]
    rw [h1] at h
    conv_rhs at h => rw [hdiv]
    linear_combination h
  have hqd : q.derivative = 0 := by
    by_contra hqne
    have h1 : r.derivative.degree < (Δ * q.derivative).degree := by
      have hrl : r.derivative.degree ≤ r.degree := Polynomial.degree_derivative_le
      have hlt : r.derivative.degree < Δ.degree := lt_of_le_of_lt hrl hr_deg
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ q.derivative.degree :=
        Polynomial.zero_le_degree_iff.mpr hqne
      calc r.derivative.degree < Δ.degree := hlt
        _ = Δ.degree + 0 := (add_zero _).symm
        _ ≤ Δ.degree + q.derivative.degree := add_le_add_right h0 _
    have hdeg_lhs : (Δ * (Δ * q.derivative + r.derivative)).degree =
        Δ.degree + Δ.degree + q.derivative.degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_add_eq_left_of_degree_lt h1,
        Polynomial.degree_mul, add_assoc]
    have hdeg_rhs : (r * Δ.derivative).degree < Δ.degree + Δ.degree := by
      rcases eq_or_ne r 0 with hr0 | hrne
      · rw [hr0, zero_mul, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hΔ]
        exact WithBot.bot_lt_coe _
      · rcases eq_or_ne Δ.derivative 0 with hd0 | hdne
        · rw [hd0, mul_zero, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hΔ]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hrne,
            Polynomial.degree_eq_natDegree hdne, Polynomial.degree_eq_natDegree hΔ]
          have hrn : r.natDegree < Δ.natDegree := by
            rw [Polynomial.degree_eq_natDegree hrne, Polynomial.degree_eq_natDegree hΔ] at hr_deg
            exact WithBot.coe_lt_coe.mp hr_deg
          have hdn : Δ.derivative.natDegree ≤ Δ.natDegree :=
            (Polynomial.natDegree_derivative_le Δ).trans (Nat.sub_le _ _)
          have hlt : r.natDegree + Δ.derivative.natDegree < Δ.natDegree + Δ.natDegree := by omega
          exact_mod_cast hlt
    rw [hdiff] at hdeg_lhs
    have h0 : (0 : WithBot ℕ) ≤ q.derivative.degree :=
      Polynomial.zero_le_degree_iff.mpr hqne
    have hge : Δ.degree + Δ.degree ≤ (r * Δ.derivative).degree := by
      rw [hdeg_lhs]
      simpa [add_zero] using add_le_add_right h0 (Δ.degree + Δ.degree)
    exact not_lt_of_ge hge hdeg_rhs
  rw [hqd, mul_zero, zero_add] at hdiff
  have hr0 : r = 0 := by
    by_contra hrne
    have hnat : r.natDegree < Δ.natDegree := by
      rw [Polynomial.degree_eq_natDegree hrne, Polynomial.degree_eq_natDegree hΔ] at hr_deg
      exact WithBot.coe_lt_coe.mp hr_deg
    have hΔpos : 0 < Δ.natDegree := by omega
    by_cases hrpos : r.natDegree = 0
    · have hrd : r.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hrpos, Polynomial.derivative_C]
      rw [hrd, mul_zero] at hdiff
      have hΔd : Δ.derivative ≠ 0 := by
        intro h0
        have := Polynomial.derivative_eq_zero.mp h0
        omega
      exact (mul_ne_zero hrne hΔd) hdiff.symm
    · have hrpos' : 0 < r.natDegree := by omega
      have hlc1 : (Δ * r.derivative).leadingCoeff =
          Δ.leadingCoeff * ((r.natDegree : K) * r.leadingCoeff) := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_derivative]; ring
      have hlc2 : (r * Δ.derivative).leadingCoeff =
          r.leadingCoeff * ((Δ.natDegree : K) * Δ.leadingCoeff) := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_derivative]; ring
      have hlceq := congrArg Polynomial.leadingCoeff hdiff
      rw [hlc1, hlc2] at hlceq
      have hne1 : Δ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hΔ
      have hne2 : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hrne
      have hdeg_eq : (r.natDegree : K) = (Δ.natDegree : K) := by
        have hsub : ((r.natDegree : K) - (Δ.natDegree : K)) * (Δ.leadingCoeff * r.leadingCoeff) = 0 := by
          linear_combination hlceq
        have h0 := (mul_eq_zero.mp hsub).resolve_right (mul_ne_zero hne1 hne2)
        exact sub_eq_zero.mp h0
      have hnat_eq : r.natDegree = Δ.natDegree := Nat.cast_injective hdeg_eq
      omega
  have hq_const : q = Polynomial.C (q.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hqd)
  refine ⟨q.coeff 0, ?_⟩
  conv_lhs => rw [hdiv, hr0, add_zero, hq_const, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L782-L907 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem pderiv_ratio_const : ∀ (m : ℕ) (g Δ : MvPolynomial (Fin m) ℚ),
    Δ ≠ 0 →
    (∀ j : Fin m, Δ * MvPolynomial.pderiv j g = g * MvPolynomial.pderiv j Δ) →
    ∃ q : ℚ, g = MvPolynomial.C q * Δ := by
  intro m
  induction m with
  | zero =>
    intro g Δ hΔ _
    have hg : g = MvPolynomial.C (MvPolynomial.coeff 0 g) := by
      ext β; have hβ : β = 0 := Subsingleton.elim β 0; subst hβ; simp
    have hΔc : Δ = MvPolynomial.C (MvPolynomial.coeff 0 Δ) := by
      ext β; have hβ : β = 0 := Subsingleton.elim β 0; subst hβ; simp
    have hcne : MvPolynomial.coeff 0 Δ ≠ 0 := by
      intro h0; apply hΔ; rw [hΔc, h0, map_zero]
    refine ⟨MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ, ?_⟩
    calc g = MvPolynomial.C (MvPolynomial.coeff 0 g) := hg
      _ = MvPolynomial.C (MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ * MvPolynomial.coeff 0 Δ) := by
          rw [div_mul_cancel₀ _ hcne]
      _ = MvPolynomial.C (MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ) *
            MvPolynomial.C (MvPolynomial.coeff 0 Δ) := map_mul MvPolynomial.C _ _
      _ = MvPolynomial.C (MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ) * Δ := by rw [← hΔc]
  | succ m ih =>
    intro g Δ hΔ hpderiv
    let e := MvPolynomial.finSuccEquiv ℚ m
    let K := FractionRing (MvPolynomial (Fin m) ℚ)
    let ι : MvPolynomial (Fin m) ℚ →+* K := algebraMap _ K
    have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
    let g₁ : Polynomial (MvPolynomial (Fin m) ℚ) := e g
    let Δ₁ : Polynomial (MvPolynomial (Fin m) ℚ) := e Δ
    have hΔ₁ : Δ₁ ≠ 0 := fun h => hΔ (e.injective (by simpa [Δ₁] using h))
    have hderiv0 : ∀ P : MvPolynomial (Fin (m + 1)) ℚ,
        (e P).derivative = e (MvPolynomial.pderiv 0 P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        simp [e, MvPolynomial.finSuccEquiv_apply]
      | add P₁ P₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.derivative_add, ih₁, ih₂, map_add, map_add]
      | mul_X P i ihP =>
        rw [map_mul, Polynomial.derivative_mul, ihP, Derivation.leibniz]
        simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.pderiv_X]
        refine Fin.cases ?_ ?_ i
        · simp [e, MvPolynomial.finSuccEquiv_X_zero]; ring
        · intro j
          have h0 : e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
            MvPolynomial.finSuccEquiv_X_succ
          rw [h0, Polynomial.derivative_C]
          simp [Fin.succ_ne_zero]; ring
    have h1 : Δ₁ * g₁.derivative = g₁ * Δ₁.derivative := by
      rw [hderiv0 g, hderiv0 Δ, ← map_mul, ← map_mul]
      exact congrArg e (hpderiv 0)
    have h1K : Δ₁.map ι * (g₁.map ι).derivative = g₁.map ι * (Δ₁.map ι).derivative := by
      rw [Polynomial.derivative_map, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, h1]
    have hΔK : Δ₁.map ι ≠ 0 := by
      intro h0
      apply hΔ₁
      exact Polynomial.map_injective ι hι_inj (by simpa using h0)
    obtain ⟨qK, hqK⟩ := poly_derivative_ratio_const (g₁.map ι) (Δ₁.map ι) hΔK h1K
    obtain ⟨⟨a, ⟨b, hbmem⟩⟩, hqab⟩ :=
      IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) qK
    have hb : b ≠ 0 := nonZeroDivisors.ne_zero hbmem
    have hbg_K : (Polynomial.C b * g₁).map ι = (Polynomial.C a * Δ₁).map ι := by
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hqK,
        ← mul_assoc, ← Polynomial.C_mul]
      have hcomm : ι b * qK = ι a := by simpa [ι, mul_comm] using hqab
      rw [hcomm]
    have hbg1 : Polynomial.C b * g₁ = Polynomial.C a * Δ₁ :=
      Polynomial.map_injective ι hι_inj hbg_K
    let a' : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename Fin.succ a
    let b' : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename Fin.succ b
    have heC : ∀ u : MvPolynomial (Fin m) ℚ, e (MvPolynomial.rename Fin.succ u) = Polynomial.C u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C c =>
        simp [e, MvPolynomial.finSuccEquiv_apply]
      | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
      | mul_X u j ihu =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, ihu]
        have hX : e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
          MvPolynomial.finSuccEquiv_X_succ
        rw [hX, ← Polynomial.C_mul]
    have hbg : b' * g = a' * Δ := by
      apply e.injective
      rw [map_mul, map_mul, heC b, heC a]
      exact hbg1
    have hba_pderiv : ∀ j : Fin m, b * MvPolynomial.pderiv j a = a * MvPolynomial.pderiv j b := by
      intro j
      have hp_ren : ∀ u : MvPolynomial (Fin m) ℚ,
          MvPolynomial.pderiv j.succ (MvPolynomial.rename Fin.succ u) =
            MvPolynomial.rename Fin.succ (MvPolynomial.pderiv j u) := by
        intro u
        induction u using MvPolynomial.induction_on with
        | C c => simp
        | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X u i ihu =>
          rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, Derivation.leibniz]
          simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_X, ihu]
          by_cases hij : i = j
          · subst hij; simp
          · have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective m h)
            simp [hij, hij']
      have hd := congrArg (MvPolynomial.pderiv j.succ) hbg
      rw [Derivation.leibniz, Derivation.leibniz] at hd
      simp only [smul_eq_mul] at hd
      have hmul : (b' * MvPolynomial.pderiv j.succ a' - a' * MvPolynomial.pderiv j.succ b') * (Δ * Δ) = 0 := by
        have hstep := hpderiv j.succ
        linear_combination b' * Δ * (-hd) + b' * b' * hstep +
          (b' * MvPolynomial.pderiv j.succ Δ + Δ * MvPolynomial.pderiv j.succ b') * hbg
      have hΔ2 : Δ * Δ ≠ 0 := mul_ne_zero hΔ hΔ
      have h0' : b' * MvPolynomial.pderiv j.succ a' = a' * MvPolynomial.pderiv j.succ b' :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hΔ2)
      rw [hp_ren a, hp_ren b, ← map_mul, ← map_mul] at h0'
      exact MvPolynomial.rename_injective _ (Fin.succ_injective m) h0'
    obtain ⟨q, hq⟩ := ih a b hb hba_pderiv
    refine ⟨q, ?_⟩
    have ha' : a' = MvPolynomial.C q * b' := by
      dsimp only [a', b']
      rw [hq, map_mul, MvPolynomial.rename_C]
    have hb' : b' ≠ 0 := by
      intro h0
      exact hb (MvPolynomial.rename_injective _ (Fin.succ_injective m) (by simpa [b'] using h0))
    rw [ha'] at hbg
    have hmul' : b' * (g - MvPolynomial.C q * Δ) = 0 := by linear_combination hbg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left hb')

open MvPolynomial

lemma divDeriv_divDeriv {R : Type*} [CommRing R] {m : ℕ} (α β : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) :
    divDeriv α (divDeriv β P) = (∏ j, (Nat.choose ((α + β) j) (α j) : R)) •
      divDeriv (α + β) P := by
  ext γ
  rw [coeff_divDeriv, coeff_divDeriv, coeff_smul, coeff_divDeriv, smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib, ← add_assoc]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [Finsupp.add_apply]
  norm_cast
  have h := Nat.choose_mul (n:=γ j+α j+β j) (k:=α j+β j) (s:=β j) (by omega)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← Nat.choose_symm_add] at h
  exact congrArg (Nat.cast : ℕ → R) ((mul_comm _ _).trans (h.symm.trans (mul_comm _ _)))

lemma pderiv_divDeriv_eq {m : ℕ} (k : Fin m) (α : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) ℚ) :
    MvPolynomial.pderiv k (divDeriv α P) =
      ((α k + 1 : ℕ) : ℚ) • divDeriv (α + Finsupp.single k 1) P := by
  rw [← divDeriv_single_one_eq_pderiv, divDeriv_divDeriv, add_comm (Finsupp.single k 1) α,
    prod_eq_single k]
  · simp
  · intro i _ ne
    simp [Finsupp.single_eq_of_ne ne]
  · simp

section
variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
variable {P Q : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ τ : ℝ}

lemma vanishesBelow_of_le (h : VanishesBelow P ξ d θ) (ht : τ ≤ θ) :
    VanishesBelow P ξ d τ := fun α ha => h α (ha.trans_le ht)

lemma vanishesBelow_nonpos (P : MvPolynomial (Fin m) R) (ξ : Fin m → R)
    (d : Fin m → ℕ) (h : θ ≤ 0) : VanishesBelow P ξ d θ := by
  intro α hα
  exact (not_lt_of_ge (sum_nonneg fun _ _ => by positivity) (hα.trans_le h)).elim

lemma vanishesBelow_neg (hp : VanishesBelow P ξ d θ) : VanishesBelow (-P) ξ d θ := by
  intro α hα
  have e : divDeriv α (-P) = -divDeriv α P := by ext; simp [coeff_divDeriv, coeff_neg]
  rw [e, map_neg, hp α hα, neg_zero]

lemma vanishesBelow_sum (s : Finset ι) (f : ι → MvPolynomial (Fin m) R)
    (ξ : Fin m → R) (d : Fin m → ℕ) (θ : ℝ)
    (h : ∀ i ∈ s, VanishesBelow (f i) ξ d θ) :
    VanishesBelow (∑ i ∈ s, f i) ξ d θ := by
  intro α hα
  rw [divDeriv_sum, map_sum]
  exact sum_eq_zero fun i hi => h i hi α hα

lemma vanishesBelow_divDeriv (hp : VanishesBelow P ξ d θ) (α : Fin m →₀ ℕ) :
    VanishesBelow (divDeriv α P) ξ d (θ - ∑ j, (α j : ℝ) / d j) := by
  intro β hβ
  have hz := hp (β+α) (by
    simpa only [Finsupp.add_apply, Nat.cast_add, add_div, sum_add_distrib] using
      (lt_sub_iff_add_lt.mp hβ))
  rw [divDeriv_divDeriv, smul_eq_C_mul, map_mul, hz, mul_zero]

lemma vanishesBelow_scale_weights {r : ℕ} (hr : 0 < r) :
    VanishesBelow P ξ (fun j => r * d j) (θ / r) ↔ VanishesBelow P ξ d θ := by
  have he (α : Fin m →₀ ℕ) :
      (∑ j, (α j:ℝ)/↑(r*d j)) = (∑ j, (α j:ℝ)/d j)/r := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun j _ => by rw [Nat.cast_mul]; ring
  simp only [VanishesBelow, he, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hr : (0:ℝ)<r)]

lemma vanishesBelow_mul (hp : VanishesBelow P ξ d θ) (hq : VanishesBelow Q ξ d τ) :
    VanishesBelow (P*Q) ξ d (θ+τ) := by
  intro γ hγ
  rw [divDeriv_mul, map_sum]
  refine sum_eq_zero fun ⟨α,β⟩ hab => ?_
  have eq : α+β=γ := HasAntidiagonal.mem_antidiagonal.mp hab
  rw [← eq] at hγ
  simp only [Finsupp.add_apply, Nat.cast_add, add_div, sum_add_distrib] at hγ
  rw [map_mul]
  by_cases h : ∑ j, (α j:ℝ)/d j < θ
  · exact mul_eq_zero_of_left (hp α h) _
  exact mul_eq_zero_of_right _ (hq β (by linarith))

lemma vanishesBelow_prod (s : Finset ι) (f : ι → MvPolynomial (Fin m) R)
    (ξ : Fin m → R) (d : Fin m → ℕ) (t : ι → ℝ)
    (h : ∀ i ∈ s, VanishesBelow (f i) ξ d (t i)) :
    VanishesBelow (∏ i ∈ s, f i) ξ d (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact vanishesBelow_nonpos _ _ _ le_rfl
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact vanishesBelow_mul (h _ (mem_insert_self _ _)) (ih fun j hj => h _ (mem_insert_of_mem hj))

lemma degLe_neg (h : DegLe P d) : DegLe (-P) d := by
  intro b hb; rw [support_neg] at hb; exact h b hb

lemma degLe_sum (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) (d : Fin m → ℕ)
    (h : ∀ i ∈ s, DegLe (f i) d) : DegLe (∑ i ∈ s, f i) d := by
  intro b hb
  obtain ⟨i,hi,hb⟩ := mem_biUnion.mp (support_sum hb)
  exact h _ hi _ hb

lemma degLe_prod (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) (d : Fin m → ℕ)
    (h : ∀ i ∈ s, DegLe (f i) d) : DegLe (∏ i ∈ s, f i) (fun j => s.card * d j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro b hb j
    rw [prod_empty, mem_support_iff, coeff_one] at hb
    by_cases h : b = 0
    · simp [h]
    · simp [Ne.symm h] at hb
  | @insert i s hi ih =>
    intro b hb j
    rw [prod_insert hi] at hb
    obtain ⟨a,ha,c,hc,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hb)
    change _ ≤ (insert i s).card * d j
    rw [card_insert_of_notMem hi, add_mul, one_mul, add_comm (s.card * d j)]
    exact Nat.add_le_add (h _ (mem_insert_self _ _) a ha j)
      (ih (fun k hk => h _ (mem_insert_of_mem hk)) c hc j)
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L910-L1078 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem exists_generalized_wronskian_ne_zero {m : ℕ} :
    ∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin m) ℚ),
      LinearIndependent ℚ f →
      ∃ α : Fin r → (Fin m →₀ ℕ),
        (∀ s : Fin r, (∑ j : Fin m, α s j) ≤ s.val) ∧
        (Matrix.of fun s t : Fin r => divDeriv (α s) (f t)).det ≠ 0 := by
  intro r
  induction r with
  | zero =>
    intro f _
    refine ⟨Fin.elim0, fun s => Fin.elim0 s, ?_⟩
    simp
  | succ r ih =>
    intro f hf
    let f' : Fin r → MvPolynomial (Fin m) ℚ := fun t => f t.castSucc
    have hf' : LinearIndependent ℚ f' := hf.comp Fin.castSucc (Fin.castSucc_injective r)
    obtain ⟨α', hα'ord, hΔ⟩ := ih f' hf'
    let B : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) ℚ) :=
      Matrix.of fun s t => divDeriv (α' s) (f' t)
    let Δ : MvPolynomial (Fin m) ℚ := B.det
    have hΔne : Δ ≠ 0 := hΔ
    let M : (Fin m →₀ ℕ) → Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin m) ℚ) :=
      fun β => Matrix.of fun s t =>
        Fin.lastCases (divDeriv β (f t)) (fun s' => divDeriv (α' s') (f t)) s
    let minor : Fin (r + 1) → MvPolynomial (Fin m) ℚ := fun j =>
      (-1 : MvPolynomial (Fin m) ℚ) ^ (r + j.val) *
        (Matrix.of fun s t : Fin r => divDeriv (α' s) (f (j.succAbove t))).det
    have hdet_exp : ∀ β : Fin m →₀ ℕ,
        (M β).det = ∑ j : Fin (r + 1), minor j * divDeriv β (f j) := by
      intro β
      rw [Matrix.det_succ_row (M β) (Fin.last r)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrow : M β (Fin.last r) j = divDeriv β (f j) := by simp [M]
      have hsub : (M β).submatrix (Fin.last r).succAbove j.succAbove =
          Matrix.of fun s t : Fin r => divDeriv (α' s) (f (j.succAbove t)) := by
        ext s t
        simp [M, Fin.succAbove_last]
      rw [hrow, hsub]
      simp only [minor, Fin.val_last]
      ring
    have hminor_last : minor (Fin.last r) = Δ := by
      simp only [minor, Fin.val_last]
      have hsign : (-1 : MvPolynomial (Fin m) ℚ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      have hmat : (Matrix.of fun s t : Fin r => divDeriv (α' s) (f ((Fin.last r).succAbove t))) = B := by
        ext s t
        simp [B, f', Fin.succAbove_last]
      rw [hsign, one_mul, hmat]
    by_contra hall
    push Not at hall
    have hzero_le : ∀ β : Fin m →₀ ℕ, (∑ j : Fin m, β j) ≤ r → (M β).det = 0 := by
      intro β hβ
      let α : Fin (r + 1) → (Fin m →₀ ℕ) := Fin.lastCases β α'
      have hord : ∀ s : Fin (r + 1), (∑ j : Fin m, α s j) ≤ s.val := by
        intro s
        refine Fin.lastCases ?_ ?_ s
        · simpa [α] using hβ
        · intro s'
          simpa [α] using hα'ord s'
      have hM : (Matrix.of fun s t : Fin (r + 1) => divDeriv (α s) (f t)) = M β := by
        ext s t
        refine Fin.lastCases ?_ ?_ s <;> simp [M, α]
      rw [← hM]
      exact hall α hord
    have hrow_zero : ∀ s : Fin r, ∑ j : Fin (r + 1), minor j * divDeriv (α' s) (f j) = 0 := by
      intro s
      rw [← hdet_exp (α' s)]
      refine Matrix.det_zero_of_row_eq (i := Fin.last r) (j := s.castSucc) (Fin.castSucc_ne_last s).symm ?_
      ext t
      simp [M]
    have hratio : ∀ (t : Fin r) (k : Fin m),
        Δ * MvPolynomial.pderiv k (minor t.castSucc) = minor t.castSucc * MvPolynomial.pderiv k Δ := by
      intro t k
      have hderiv_row : ∀ s : Fin r,
          ∑ j : Fin (r + 1), MvPolynomial.pderiv k (minor j) * divDeriv (α' s) (f j) = 0 := by
        intro s
        have h0 := congrArg (MvPolynomial.pderiv k) (hrow_zero s)
        rw [map_zero, map_sum] at h0
        have hleib : ∑ j : Fin (r + 1), MvPolynomial.pderiv k (minor j * divDeriv (α' s) (f j)) =
            (∑ j : Fin (r + 1), MvPolynomial.pderiv k (minor j) * divDeriv (α' s) (f j)) +
            (∑ j : Fin (r + 1), minor j * MvPolynomial.pderiv k (divDeriv (α' s) (f j))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Derivation.leibniz]
          simp only [smul_eq_mul]
          ring
        rw [hleib] at h0
        have hsec : ∑ j : Fin (r + 1), minor j * MvPolynomial.pderiv k (divDeriv (α' s) (f j)) = 0 := by
          have hfac : ∑ j : Fin (r + 1), minor j * MvPolynomial.pderiv k (divDeriv (α' s) (f j)) =
              MvPolynomial.C ((α' s k + 1 : ℕ) : ℚ) *
                ∑ j : Fin (r + 1), minor j * divDeriv (α' s + Finsupp.single k 1) (f j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pderiv_divDeriv_eq, MvPolynomial.smul_eq_C_mul]
            ring
          rw [hfac, ← hdet_exp (α' s + Finsupp.single k 1)]
          let ek : Fin m →₀ ℕ := Finsupp.single k 1
          have hord1 : (∑ j : Fin m, (α' s + ek) j) ≤ r := by
            have hsum_add : (∑ j : Fin m, (α' s + ek) j) = (∑ j : Fin m, α' s j) + 1 := by
              have h1 : (∑ j : Fin m, ek j) = 1 := by
                rw [Finset.sum_eq_single k (fun j _ hjk => by simp [ek, Ne.symm hjk])
                  (fun h => absurd (Finset.mem_univ k) h)]
                simp [ek]
              rw [← h1, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => rfl
            have hs := hα'ord s
            have hsr : s.val < r := s.isLt
            omega
          rw [hzero_le _ hord1, mul_zero]
        rw [hsec, add_zero] at h0
        exact h0
      let v : Fin r → MvPolynomial (Fin m) ℚ := fun i =>
        Δ * MvPolynomial.pderiv k (minor i.castSucc) - minor i.castSucc * MvPolynomial.pderiv k Δ
      have hBv : B.mulVec v = 0 := by
        ext s
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B, Matrix.of_apply, f', v]
        have h1 := hrow_zero s
        have h2 := hderiv_row s
        rw [Fin.sum_univ_castSucc, hminor_last] at h1
        rw [Fin.sum_univ_castSucc, hminor_last] at h2
        have hlhs : ∑ i : Fin r, divDeriv (α' s) (f i.castSucc) *
              (Δ * MvPolynomial.pderiv k (minor i.castSucc) -
                minor i.castSucc * MvPolynomial.pderiv k Δ) =
            Δ * (∑ i : Fin r, MvPolynomial.pderiv k (minor i.castSucc) * divDeriv (α' s) (f i.castSucc)) -
            (MvPolynomial.pderiv k Δ) *
              (∑ i : Fin r, minor i.castSucc * divDeriv (α' s) (f i.castSucc)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hlhs]
        have h1' : ∑ i : Fin r, minor i.castSucc * divDeriv (α' s) (f i.castSucc) =
            -(Δ * divDeriv (α' s) (f (Fin.last r))) := eq_neg_of_add_eq_zero_left h1
        have h2' : ∑ i : Fin r, MvPolynomial.pderiv k (minor i.castSucc) * divDeriv (α' s) (f i.castSucc) =
            -(MvPolynomial.pderiv k Δ * divDeriv (α' s) (f (Fin.last r))) :=
          eq_neg_of_add_eq_zero_left h2
        rw [h1', h2']
        ring
      have hΔv : Δ • v = 0 := by
        have h1 := congrArg B.adjugate.mulVec hBv
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        exact h1
      have hvt : Δ * v t = 0 := by
        have := congrFun hΔv t
        simpa [smul_eq_mul] using this
      exact sub_eq_zero.mp ((mul_eq_zero.mp hvt).resolve_left hΔne)
    have hconst : ∀ t : Fin r, ∃ q : ℚ, minor t.castSucc = MvPolynomial.C q * Δ :=
      fun t => pderiv_ratio_const m (minor t.castSucc) Δ hΔne (hratio t)
    choose q hq using hconst
    have h0det : (M 0).det = 0 := hzero_le 0 (by simp)
    rw [hdet_exp 0, Fin.sum_univ_castSucc, hminor_last] at h0det
    let cvec : Fin (r + 1) → ℚ := Fin.lastCases (1 : ℚ) q
    have hsum_zero : ∑ j : Fin (r + 1), cvec j • f j = 0 := by
      have hΔmul : Δ * (∑ j : Fin (r + 1), cvec j • f j) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [cvec, Fin.lastCases_castSucc, Fin.lastCases_last, one_smul]
        rw [mul_add, Finset.mul_sum]
        have hterm : ∑ i : Fin r, Δ * (q i • f i.castSucc) =
            ∑ i : Fin r, minor i.castSucc * divDeriv 0 (f i.castSucc) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hq i, divDeriv_zero, MvPolynomial.smul_eq_C_mul]
          ring
        rw [hterm, ← divDeriv_zero (f (Fin.last r))]
        exact h0det
      exact (mul_eq_zero.mp hΔmul).resolve_left hΔne
    have h1eq0 : cvec (Fin.last r) = 0 :=
      Fintype.linearIndependent_iff.mp hf cvec hsum_zero (Fin.last r)
    simp [cvec] at h1eq0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L1081-L1116 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem wronskian_one_ne_zero {r : ℕ} (g : Fin r → MvPolynomial (Fin 1) ℚ)
    (hg : LinearIndependent ℚ g) :
    (Matrix.of fun s t : Fin r => divDeriv (Finsupp.single 0 s.val) (g t)).det ≠ 0 := by
  obtain ⟨α, hαord, hdet⟩ := exists_generalized_wronskian_ne_zero r g hg
  have hlt : ∀ s : Fin r, α s 0 < r := by
    intro s
    have h1 := hαord s
    simp only [Fin.sum_univ_one] at h1
    omega
  let φ : Fin r → Fin r := fun s => ⟨α s 0, hlt s⟩
  have hα_eq : ∀ s : Fin r, α s = Finsupp.single 0 (φ s).val := by
    intro s
    refine Finsupp.ext fun j => ?_
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp [φ]
  have hinj : Function.Injective φ := by
    intro s₁ s₂ hφ
    by_contra hne
    apply hdet
    refine Matrix.det_zero_of_row_eq hne ?_
    ext t
    simp only [Matrix.of_apply]
    rw [hα_eq s₁, hα_eq s₂, hφ]
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)
  have hsub : (Matrix.of fun s t : Fin r => divDeriv (α s) (g t)) =
      (Matrix.of fun s t : Fin r => divDeriv (Finsupp.single 0 s.val) (g t)).submatrix σ id := by
    ext s t
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    rw [hα_eq s]
    rfl
  rw [hsub, Matrix.det_permute] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact hdet rfl

section
variable {m : ℕ} {ι : Type*}
noncomputable def polyHeight (P : MvPolynomial (Fin m) ℤ) : ℕ :=
  P.support.sup (fun b => (coeff b P).natAbs)

lemma coeff_natAbs_le_polyHeight (P : MvPolynomial (Fin m) ℤ) (γ : Fin m →₀ ℕ) :
    (coeff γ P).natAbs ≤ polyHeight P := by
  by_cases h : γ ∈ P.support
  · exact le_sup (f := fun b => (coeff b P).natAbs) h
  simp [notMem_support_iff.mp h]

lemma polyHeight_le_iff {P : MvPolynomial (Fin m) ℤ} {a : ℕ} :
    polyHeight P ≤ a ↔ ∀ γ, (coeff γ P).natAbs ≤ a :=
  ⟨fun h γ => (coeff_natAbs_le_polyHeight P γ).trans h, fun h => Finset.sup_le (f := fun b => (coeff b P).natAbs) fun i _ => h i⟩

lemma polyHeight_pos_of_ne_zero {P : MvPolynomial (Fin m) ℤ} (hp : P ≠ 0) :
    0 < polyHeight P := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hp
  exact (Int.natAbs_pos.mpr (mem_support_iff.mp ha)).trans_le (coeff_natAbs_le_polyHeight _ _)

lemma polyHeight_units_smul (u : ℤˣ) (P : MvPolynomial (Fin m) ℤ) :
    polyHeight (u • P) = polyHeight P := by
  rcases Int.units_eq_one_or u with h|h
  · simp [h]
  · simp [h, polyHeight, support_neg, coeff_neg]

lemma polyHeight_sum_le (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) :
    polyHeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyHeight (f i) := by
  refine polyHeight_le_iff.mpr fun γ => ?_
  rw [coeff_sum]
  exact (Int.natAbs_sum_le _ _).trans (sum_le_sum fun i _ => coeff_natAbs_le_polyHeight _ _)

lemma polyHeight_mul_le (P Q : MvPolynomial (Fin m) ℤ) :
    polyHeight (P * Q) ≤ P.support.card * polyHeight P * polyHeight Q := by
  refine polyHeight_le_iff.mpr fun γ => ?_
  conv_lhs => rw [P.as_sum, sum_mul, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [mul_assoc, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun b _ => ?_
  by_cases hb : b ≤ γ
  · rw [← add_tsub_cancel_of_le hb, coeff_monomial_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul (coeff_natAbs_le_polyHeight _ _) (coeff_natAbs_le_polyHeight _ _)
  · have hz : coeff γ (monomial b (coeff b P) * Q) = 0 := by
      rw [coeff_mul]
      apply sum_eq_zero
      intro x hx
      have ne : b ≠ x.1 := by
        intro e
        apply hb
        rw [e, ← HasAntidiagonal.mem_antidiagonal.mp hx]
        exact le_self_add
      rw [coeff_monomial, if_neg ne, zero_mul]
    simp [hz]

lemma polyHeight_prod_le (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ)
    (d : Fin m → ℕ) (H : ℕ) (h : ∀ i ∈ s, DegLe (f i) d)
    (hb : ∀ i ∈ s, polyHeight (f i) ≤ H) :
    polyHeight (∏ i ∈ s, f i) ≤ ((∏ j, 2 ^ d j) * H) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty, pow_zero, polyHeight_le_iff]
    intro b
    rw [coeff_one]; split <;> simp
  | @insert i s hi ih =>
    have ci : (f i).support.card ≤ ∏ j, 2^d j := by
      have hs : (f i).support.card ≤ (Fintype.piFinset fun j => range (d j+1)).card :=
        card_le_card_of_injOn (fun b j => b j) (fun b hmem =>
          Fintype.mem_piFinset.mpr fun j => mem_range.mpr
            (Nat.lt_succ_of_le (h i (mem_insert_self _ _) b hmem j)))
          (fun _ _ _ _ eq => Finsupp.ext (congrFun eq))
      refine hs.trans ?_
      rw [Fintype.card_piFinset]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => by rw [card_range]; exact Nat.lt_two_pow_self)
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact (polyHeight_mul_le _ _).trans (Nat.mul_le_mul
      (Nat.mul_le_mul ci (hb _ (mem_insert_self _ _)))
      (ih (fun k hk => h _ (mem_insert_of_mem hk)) (fun k hk => hb _ (mem_insert_of_mem hk))))

lemma polyHeight_divDeriv_le {P : MvPolynomial (Fin m) ℤ} {d : Fin m → ℕ}
    (h : DegLe P d) (α : Fin m →₀ ℕ) :
    polyHeight (divDeriv α P) ≤ (∏ j, 2 ^ d j) * polyHeight P := by
  refine polyHeight_le_iff.mpr fun b => ?_
  rw [coeff_divDeriv, Int.natAbs_mul]
  by_cases hb : b+α ∈ P.support
  · refine Nat.mul_le_mul ?_ (coeff_natAbs_le_polyHeight _ _)
    rw [← Nat.cast_prod, Int.natAbs_natCast]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (h _ hb j)))
  simp [notMem_support_iff.mp hb]
end

section
variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
noncomputable def embLeft : MvPolynomial (Fin m) R →+* MvPolynomial (Fin (m+1)) R :=
  (rename Fin.castSucc).toRingHom

noncomputable def embRight : MvPolynomial (Fin 1) R →+* MvPolynomial (Fin (m+1)) R :=
  (rename (fun _ => Fin.last m)).toRingHom

noncomputable def joinIdx (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) : Fin (m+1) →₀ ℕ :=
  α.mapDomain Fin.castSucc + β.mapDomain (fun _ => Fin.last m)

noncomputable def splitLeft (γ : Fin (m+1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => γ j.castSucc)

noncomputable def splitRight (γ : Fin (m+1) →₀ ℕ) : Fin 1 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => γ (Fin.last m))

lemma joinIdx_castSucc (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) (i : Fin m) :
    joinIdx α β i.castSucc = α i := by
  rw [joinIdx, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective _),
    Finsupp.mapDomain_of_notMem_range β _ (by rintro ⟨j,h⟩; exact Fin.castSucc_ne_last i h.symm), add_zero]

lemma joinIdx_last (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    joinIdx α β (Fin.last m) = β 0 := by
  have inj : Function.Injective (fun _ : Fin 1 => Fin.last m) := fun i j _ => Subsingleton.elim i j
  rw [joinIdx, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range α _
    (by rintro ⟨j,h⟩; exact Fin.castSucc_ne_last j h), zero_add]
  exact Finsupp.mapDomain_apply inj β 0

lemma splitLeft_joinIdx (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    splitLeft (joinIdx α β) = α := Finsupp.ext fun i => joinIdx_castSucc α β i

lemma splitRight_joinIdx (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    splitRight (joinIdx α β) = β := by
  apply Finsupp.ext; intro i; rw [Fin.eq_zero i]; exact joinIdx_last _ _

lemma joinIdx_split (γ : Fin (m+1) →₀ ℕ) : joinIdx (splitLeft γ) (splitRight γ) = γ := by
  ext i
  cases i using Fin.lastCases with
  | last => exact joinIdx_last _ _
  | cast j => exact joinIdx_castSucc _ _ _

lemma embLeft_monomial (α : Fin m →₀ ℕ) (x : R) :
    embLeft (monomial α x) = monomial (α.mapDomain Fin.castSucc) x :=
  rename_monomial _ _ _

lemma embRight_monomial (β : Fin 1 →₀ ℕ) (x : R) :
    embRight (m:=m) (monomial β x) = monomial (β.mapDomain (fun _ => Fin.last m)) x :=
  rename_monomial _ _ _

lemma eval_embLeft (f : Fin (m+1) → R) (U : MvPolynomial (Fin m) R) :
    eval f (embLeft U) = eval (fun j => f j.castSucc) U := eval_rename _ _ _

lemma eval_embRight (f : Fin (m+1) → R) (V : MvPolynomial (Fin 1) R) :
    eval f (embRight V) = eval (fun _ => f (Fin.last m)) V := eval_rename _ _ _

lemma embLeft_map (f : R →+* S) (U : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (embLeft U) = embLeft (MvPolynomial.map f U) := map_rename _ _ _

lemma embRight_map (f : R →+* S) (V : MvPolynomial (Fin 1) R) :
    MvPolynomial.map f (embRight (m:=m) V) = embRight (MvPolynomial.map f V) := map_rename _ _ _
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L1216-L1246 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma coeff_joinIdx_embLeft_mul_embRight {R : Type*} [CommRing R] {m : ℕ}
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R)
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    MvPolynomial.coeff (joinIdx α β) (embLeft U * embRight V) =
      MvPolynomial.coeff α U * MvPolynomial.coeff β V := by
  induction U using MvPolynomial.induction_on' with
  | monomial u c₁ =>
    induction V using MvPolynomial.induction_on' with
    | monomial v c₂ =>
      rw [embLeft_monomial, embRight_monomial, MvPolynomial.monomial_mul]
      change MvPolynomial.coeff (joinIdx α β) (MvPolynomial.monomial (joinIdx u v) (c₁ * c₂)) =
        MvPolynomial.coeff α (MvPolynomial.monomial u c₁) *
          MvPolynomial.coeff β (MvPolynomial.monomial v c₂)
      simp only [MvPolynomial.coeff_monomial]
      by_cases h1 : u = α
      · subst h1
        by_cases h2 : v = β
        · subst h2; simp
        · have hne : joinIdx u v ≠ joinIdx u β := fun h => h2 (by
            have := congrArg splitRight h
            simpa [splitRight_joinIdx] using this)
          simp [h2, hne]
      · have hne : joinIdx u v ≠ joinIdx α β := fun h => h1 (by
          have := congrArg splitLeft h
          simpa [splitLeft_joinIdx] using this)
        simp [h1, hne]
    | add V₁ V₂ ih₁ ih₂ =>
      rw [map_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, mul_add, ih₁, ih₂]
  | add U₁ U₂ ih₁ ih₂ =>
    rw [map_add, add_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_add, add_mul, ih₁, ih₂]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L1249-L1271 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma polyHeight_embLeft_mul_embRight {m : ℕ}
    (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ) :
    polyHeight (embLeft U * embRight V) = polyHeight U * polyHeight V := by
  apply le_antisymm
  · rw [polyHeight_le_iff]
    intro γ
    rw [← joinIdx_split γ, coeff_joinIdx_embLeft_mul_embRight, Int.natAbs_mul]
    exact Nat.mul_le_mul (coeff_natAbs_le_polyHeight U _) (coeff_natAbs_le_polyHeight V _)
  · by_cases hU : U = 0
    · simp [hU, polyHeight]
    by_cases hV : V = 0
    · simp [hV, polyHeight]
    obtain ⟨α, _, hαmax⟩ := Finset.exists_mem_eq_sup U.support
      (MvPolynomial.support_nonempty.mpr hU) (fun γ => (MvPolynomial.coeff γ U).natAbs)
    obtain ⟨β, _, hβmax⟩ := Finset.exists_mem_eq_sup V.support
      (MvPolynomial.support_nonempty.mpr hV) (fun γ => (MvPolynomial.coeff γ V).natAbs)
    have h1 : polyHeight U * polyHeight V =
        (MvPolynomial.coeff (joinIdx α β) (embLeft U * embRight V)).natAbs := by
      rw [coeff_joinIdx_embLeft_mul_embRight, Int.natAbs_mul, ← hαmax, ← hβmax]
      rfl
    rw [h1]
    exact coeff_natAbs_le_polyHeight _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L1352-L1527 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma factor_int_split {m : ℕ} {W : MvPolynomial (Fin (m + 1)) ℤ}
    {U : MvPolynomial (Fin m) ℚ} {V : MvPolynomial (Fin 1) ℚ}
    (hW : W ≠ 0)
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) W = embLeft U * embRight V) :
    ∃ (U₀ : MvPolynomial (Fin m) ℤ) (V₀ : MvPolynomial (Fin 1) ℤ),
      W = embLeft U₀ * embRight V₀ ∧ U₀ ≠ 0 ∧ V₀ ≠ 0 := by
  classical
  -- Step 1: Clear denominators of U
  let D : ℕ := ∏ α ∈ U.support, (MvPolynomial.coeff α U).den
  have hDpos : 0 < D := Finset.prod_pos fun α _ => (MvPolynomial.coeff α U).pos
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let U' : MvPolynomial (Fin m) ℤ :=
    ∑ α ∈ U.support, MvPolynomial.monomial α
      ((MvPolynomial.coeff α U).num * ((D / (MvPolynomial.coeff α U).den : ℕ) : ℤ))
  have hU'map : MvPolynomial.map (Int.castRingHom ℚ) U' = ((D : ℚ)) • U := by
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [U', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
    by_cases hmem : α ∈ U.support
    · rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα]) (fun h => absurd hmem h)]
      simp only [ite_true, map_mul, eq_intCast, Int.cast_natCast]
      set q := MvPolynomial.coeff α U
      have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem (fun β => (MvPolynomial.coeff β U).den) hmem
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hmul : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      calc (q.num : ℚ) * ((D / q.den : ℕ) : ℚ)
          = (q.num : ℚ) / (q.den : ℚ) * ((q.den : ℚ) * ((D / q.den : ℕ) : ℚ)) := by
            field_simp [hden_ne]
        _ = q * (D : ℚ) := by rw [hmul, Rat.num_div_den]
        _ = (D : ℚ) * q := mul_comm _ _
    · rw [Finset.sum_eq_zero (fun β hβ => by simp [show β ≠ α from fun h => hmem (h ▸ hβ)])]
      have h0 : MvPolynomial.coeff α U = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
  have hU'ne : U' ≠ 0 := by
    intro h0
    have hU0 : U = 0 := by
      have h1 : ((D : ℚ)) • U = 0 := by rw [← hU'map, h0, map_zero]
      exact (smul_eq_zero.mp h1).resolve_left hDQ
    have hW0 : MvPolynomial.map (Int.castRingHom ℚ) W = 0 := by rw [hfac, hU0, map_zero, zero_mul]
    exact hW (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hW0))
  -- Step 2: Divide U' by the gcd of its coefficients to obtain primitive U₀
  let g : ℕ := U'.support.gcd (fun α => (MvPolynomial.coeff α U').natAbs)
  have hgpos : 0 < g := by
    by_contra hg0
    have hg0' : g = 0 := by omega
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hU'ne
    have hdvd : g ∣ (MvPolynomial.coeff α U').natAbs := Finset.gcd_dvd hα
    rw [hg0', zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact MvPolynomial.mem_support_iff.mp hα hdvd
  let U₀ : MvPolynomial (Fin m) ℤ :=
    ∑ α ∈ U'.support, MvPolynomial.monomial α (MvPolynomial.coeff α U' / (g : ℤ))
  have hU'eq : U' = MvPolynomial.C (g : ℤ) * U₀ := by
    ext α
    rw [MvPolynomial.coeff_C_mul]
    simp only [U₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hmem : α ∈ U'.support
    · rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα]) (fun h => absurd hmem h)]
      simp only [ite_true]
      have hdvdN : g ∣ (MvPolynomial.coeff α U').natAbs := Finset.gcd_dvd hmem
      have hdvdZ : (g : ℤ) ∣ MvPolynomial.coeff α U' := Int.natCast_dvd.mpr hdvdN
      exact (Int.mul_ediv_cancel' hdvdZ).symm
    · rw [Finset.sum_eq_zero (fun β hβ => by simp [show β ≠ α from fun h => hmem (h ▸ hβ)])]
      have h0 : MvPolynomial.coeff α U' = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
  have hU₀gcd : U₀.support.gcd (fun α => (MvPolynomial.coeff α U₀).natAbs) = 1 := by
    set g₀ := U₀.support.gcd (fun α => (MvPolynomial.coeff α U₀).natAbs)
    have hdvd : g * g₀ ∣ g := by
      refine Finset.dvd_gcd fun α hα => ?_
      have hcoeff : MvPolynomial.coeff α U' = (g : ℤ) * MvPolynomial.coeff α U₀ := by
        rw [hU'eq, MvPolynomial.coeff_C_mul]
      rw [hcoeff, Int.natAbs_mul, Int.natAbs_natCast]
      have hmem0 : α ∈ U₀.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        rw [h0, mul_zero] at hcoeff
        exact MvPolynomial.mem_support_iff.mp hα hcoeff
      exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd hmem0)
    have hle : g * g₀ ≤ g := Nat.le_of_dvd hgpos hdvd
    have hg₀pos : 0 < g₀ := by
      by_contra h0
      have h0' : g₀ = 0 := by omega
      have hU₀ne : U₀ ≠ 0 := fun h => hU'ne (by rw [hU'eq, h, mul_zero])
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hU₀ne
      have hd : g₀ ∣ (MvPolynomial.coeff α U₀).natAbs := Finset.gcd_dvd hα
      rw [h0', zero_dvd_iff, Int.natAbs_eq_zero] at hd
      exact MvPolynomial.mem_support_iff.mp hα hd
    nlinarith
  -- Step 3: Set V'' = (g / D) • V so W.map ℚ = embLeft (U₀.map ℚ) * embRight V''
  let V'' : MvPolynomial (Fin 1) ℚ := ((g : ℚ) / (D : ℚ)) • V
  have hfac2 : MvPolynomial.map (Int.castRingHom ℚ) W =
      embLeft (MvPolynomial.map (Int.castRingHom ℚ) U₀) * embRight V'' := by
    have hU₀map : MvPolynomial.map (Int.castRingHom ℚ) U₀ = ((D : ℚ) / (g : ℚ)) • U := by
      have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
      have h1 : ((g : ℚ)) • MvPolynomial.map (Int.castRingHom ℚ) U₀ = ((D : ℚ)) • U := by
        rw [← hU'map, hU'eq, map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul]
        simp
      have h2 := congrArg (fun x => ((g : ℚ)⁻¹) • x) h1
      simp only [smul_smul, inv_mul_cancel₀ hgQ, one_smul] at h2
      simpa [div_eq_inv_mul] using h2
    rw [hU₀map, hfac]
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
    have hL : embLeft (((D : ℚ) / (g : ℚ)) • U) =
        MvPolynomial.C ((D : ℚ) / (g : ℚ)) * embLeft U := by
      rw [MvPolynomial.smul_eq_C_mul, map_mul]
      simp [embLeft, AlgHom.toRingHom_eq_coe]
    have hR : embRight (m := m) V'' =
        MvPolynomial.C ((g : ℚ) / (D : ℚ)) * embRight V := by
      dsimp only [V'']
      rw [MvPolynomial.smul_eq_C_mul, map_mul]
      simp [embRight, AlgHom.toRingHom_eq_coe]
    rw [hL, hR]
    have hmul1 : MvPolynomial.C (σ := Fin (m + 1)) ((D : ℚ) / (g : ℚ)) *
        MvPolynomial.C ((g : ℚ) / (D : ℚ)) = 1 := by
      rw [← map_mul MvPolynomial.C]
      have h1 : (D : ℚ) / (g : ℚ) * ((g : ℚ) / (D : ℚ)) = 1 := by field_simp [hDQ, hgQ]
      rw [h1, map_one]
    calc embLeft U * embRight V
        = 1 * (embLeft U * embRight V) := (one_mul _).symm
      _ = (MvPolynomial.C ((D : ℚ) / (g : ℚ)) * MvPolynomial.C ((g : ℚ) / (D : ℚ))) *
            (embLeft U * embRight V) := by rw [hmul1]
      _ = (MvPolynomial.C ((D : ℚ) / (g : ℚ)) * embLeft U) *
            (MvPolynomial.C ((g : ℚ) / (D : ℚ)) * embRight V) := by ring
  -- Step 4: Every coefficient of V'' has denominator 1
  have hden1 : ∀ β : Fin 1 →₀ ℕ, (MvPolynomial.coeff β V'').den = 1 := by
    intro β
    set q := MvPolynomial.coeff β V''
    have hdvd_all : ∀ α ∈ U₀.support, q.den ∣ (MvPolynomial.coeff α U₀).natAbs := by
      intro α _
      have heq := congrArg (MvPolynomial.coeff (joinIdx α β)) hfac2
      rw [MvPolynomial.coeff_map, coeff_joinIdx_embLeft_mul_embRight, MvPolynomial.coeff_map] at heq
      have heq' : ((MvPolynomial.coeff (joinIdx α β) W : ℤ) : ℚ) =
          ((MvPolynomial.coeff α U₀ : ℤ) : ℚ) * q := by
        simpa using heq
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hQ : ((MvPolynomial.coeff (joinIdx α β) W * (q.den : ℤ) : ℤ) : ℚ) =
          ((MvPolynomial.coeff α U₀ * q.num : ℤ) : ℚ) := by
        push_cast
        have hqmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
        calc ((MvPolynomial.coeff (joinIdx α β) W : ℤ) : ℚ) * (q.den : ℚ)
            = ((MvPolynomial.coeff α U₀ : ℤ) : ℚ) * (q * (q.den : ℚ)) := by rw [heq']; ring
          _ = ((MvPolynomial.coeff α U₀ : ℤ) : ℚ) * (q.num : ℚ) := by rw [hqmul]
      have hZ : MvPolynomial.coeff (joinIdx α β) W * (q.den : ℤ) = MvPolynomial.coeff α U₀ * q.num :=
        Int.cast_injective hQ
      have hdvd_prod : q.den ∣ (MvPolynomial.coeff α U₀).natAbs * q.num.natAbs := by
        rw [← Int.natAbs_mul, ← hZ, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_left q.den _
      exact q.reduced.symm.dvd_of_dvd_mul_right hdvd_prod
    have hdvd1 : q.den ∣ 1 := by
      rw [← hU₀gcd]
      exact Finset.dvd_gcd hdvd_all
    exact Nat.dvd_one.mp hdvd1
  let V₀ : MvPolynomial (Fin 1) ℤ :=
    ∑ β ∈ V''.support, MvPolynomial.monomial β (MvPolynomial.coeff β V'').num
  have hV₀map : MvPolynomial.map (Int.castRingHom ℚ) V₀ = V'' := by
    ext β
    rw [MvPolynomial.coeff_map]
    simp only [V₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
    by_cases hmem : β ∈ V''.support
    · rw [Finset.sum_eq_single β (fun γ _ hγβ => by simp [hγβ]) (fun h => absurd hmem h)]
      simp only [ite_true, Int.coe_castRingHom]
      have h1 := hden1 β
      have hq : ((MvPolynomial.coeff β V'').num : ℚ) / ((MvPolynomial.coeff β V'').den : ℚ) =
          MvPolynomial.coeff β V'' := Rat.num_div_den _
      rw [h1, Nat.cast_one, div_one] at hq
      exact hq
    · rw [Finset.sum_eq_zero (fun γ hγ => by simp [show γ ≠ β from fun h => hmem (h ▸ hγ)])]
      have h0 : MvPolynomial.coeff β V'' = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
  have hWeq : W = embLeft U₀ * embRight V₀ := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_mul, embLeft_map, embRight_map, hV₀map, hfac2]
  have hU₀ne : U₀ ≠ 0 := fun h => hW (by rw [hWeq, h, map_zero, zero_mul])
  have hV₀ne : V₀ ≠ 0 := fun h => hW (by rw [hWeq, h, map_zero, mul_zero])
  exact ⟨U₀, V₀, hWeq, hU₀ne, hV₀ne⟩

lemma degLe_of_embLeft_mul_embRight {m : ℕ} {U : MvPolynomial (Fin m) ℤ}
    {V : MvPolynomial (Fin 1) ℤ} {D : Fin (m+1) → ℕ} (hu : U ≠ 0) (hv : V ≠ 0)
    (h : DegLe (embLeft U * embRight V) D) :
    DegLe U (fun j => D j.castSucc) ∧ DegLe V (fun _ => D (Fin.last m)) := by
  have pair : ∀ a ∈ U.support, ∀ b ∈ V.support, joinIdx a b ∈ (embLeft U * embRight V).support := by
    intro a ha b hb
    rw [mem_support_iff, coeff_joinIdx_embLeft_mul_embRight]
    exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
  obtain ⟨a,ha⟩ := support_nonempty.mpr hu
  obtain ⟨b,hb⟩ := support_nonempty.mpr hv
  constructor
  · intro i hi j
    simpa [joinIdx_castSucc] using h _ (pair i hi b hb) j.castSucc
  · intro i hi j
    rw [Fin.eq_zero j]
    simpa [joinIdx_last] using h _ (pair a ha i hi) (Fin.last m)

lemma divDeriv_joinIdx_embLeft_mul_embRight {R : Type*} [CommRing R] {m : ℕ}
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R) :
    divDeriv (joinIdx α β) (embLeft U * embRight V) =
      embLeft (divDeriv α U) * embRight (divDeriv β V) := by
  ext γ
  have h (a : Fin m →₀ ℕ) (b : Fin 1 →₀ ℕ) :
      joinIdx a b + joinIdx α β = joinIdx (a+α) (b+β) := by
    simp only [joinIdx, Finsupp.mapDomain_add]; abel
  rw [← joinIdx_split γ, coeff_divDeriv, h, coeff_joinIdx_embLeft_mul_embRight,
    coeff_joinIdx_embLeft_mul_embRight, coeff_divDeriv, coeff_divDeriv, Fin.prod_univ_castSucc,
    Fin.prod_univ_one]
  simp only [joinIdx_castSucc, joinIdx_last]
  ring

noncomputable def mvOneToPoly {R : Type*} [CommRing R] (P : MvPolynomial (Fin 1) R) :
    Polynomial R := eval₂ Polynomial.C (fun _ => Polynomial.X) P

lemma coeff_mvOneToPoly {R : Type*} [CommRing R] (P : MvPolynomial (Fin 1) R) (n : ℕ) :
    (mvOneToPoly P).coeff n = coeff (Finsupp.single 0 n) P := by
  rw [mvOneToPoly, ← uniqueAlgEquiv_apply]
  induction P using MvPolynomial.induction_on' with
  | add _ _ ih ig => rw [map_add, Polynomial.coeff_add, coeff_add, ih, ig]
  | monomial a c =>
    rw [uniqueAlgEquiv_monomial, Polynomial.coeff_monomial, coeff_monomial]
    have eq : (a default = n) ↔ a = Finsupp.single 0 n := by
      constructor
      · intro h; apply Finsupp.ext; intro j
        rw [Fin.eq_zero j, Finsupp.single_eq_same]; exact h
      · rintro rfl; exact Finsupp.single_eq_same
    simp only [eq]

lemma mvOneToPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin 1) R) :
    mvOneToPoly (MvPolynomial.map f P) = (mvOneToPoly P).map f := by
  ext n; rw [coeff_mvOneToPoly, Polynomial.coeff_map, coeff_mvOneToPoly, coeff_map]

open Polynomial in
lemma linear_pow_dvd_int_poly {p : ℤ} {q k : ℕ} {Q : Polynomial ℤ}
    (hq : 0 < q) (hcop : IsCoprime p (q : ℤ))
    (h : (Polynomial.X - Polynomial.C ((p:ℚ)/q))^k ∣ Q.map (Int.castRingHom ℚ)) :
    (Polynomial.C (q:ℤ)*Polynomial.X - Polynomial.C p)^k ∣ Q := by
  let L := Polynomial.C (q:ℤ)*Polynomial.X - Polynomial.C p
  have hp : L.IsPrimitive := by
    apply Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    obtain ⟨R,he⟩ := hr
    have aux (n : ℕ) : r ∣ L.coeff n := ⟨R.coeff n, by rw [he, Polynomial.coeff_C_mul]⟩
    exact hcop.isUnit_of_dvd' (by simpa [L] using aux 0) (by
      have h := aux 1
      simpa only [L, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C_succ, sub_zero] using h)
  have hp' : (L^k).IsPrimitive := by
    clear h
    induction k with
    | zero => rw [pow_zero]; exact Polynomial.isPrimitive_one
    | succ n ih => rw [pow_succ]; exact ih.mul hp
  apply (hp'.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr
  have he : L.map (algebraMap ℤ ℚ) = Polynomial.C (q:ℚ) *
      (Polynomial.X - Polynomial.C ((p:ℚ)/q)) := by
    simp only [L, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast, mul_sub, ← Polynomial.C_mul,
      mul_div_cancel₀ (p:ℚ) (Nat.cast_ne_zero.mpr hq.ne')]
  rw [Polynomial.map_pow, he, mul_pow]
  have u : IsUnit (Polynomial.C (q:ℚ)) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne' : (q:ℚ) ≠ 0)).map Polynomial.C
  obtain ⟨v,hv⟩ := (show (Polynomial.C (q:ℚ))^k ∣ 1 from (u.pow k).dvd)
  obtain ⟨w,hw⟩ := h
  refine ⟨v*w,?_⟩
  change Q.map (Int.castRingHom ℚ) = _
  rw [hw]
  calc
    _ = 1 * ((Polynomial.X - Polynomial.C ((p:ℚ)/q))^k * w) := (one_mul _).symm
    _ = _ := by rw [hv]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L1290-L1349 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma vanishesBelow_mul_split {m : ℕ}
    {U : MvPolynomial (Fin m) ℚ} {V : MvPolynomial (Fin 1) ℚ}
    {ξ : Fin (m + 1) → ℚ} {d : Fin (m + 1) → ℕ} {θ : ℝ}
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hUV : VanishesBelow (embLeft U * embRight V) ξ d θ) :
    ∃ θ₁ θ₂ : ℝ, 0 ≤ θ₁ ∧ 0 ≤ θ₂ ∧ θ ≤ θ₁ + θ₂ ∧
      VanishesBelow U (fun j => ξ j.castSucc) (fun j => d j.castSucc) θ₁ ∧
      VanishesBelow V (fun _ => ξ (Fin.last m)) (fun _ => d (Fin.last m)) θ₂ := by
  classical
  have hmin : ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℚ) (hP : P ≠ 0)
      (ζ : Fin n → ℚ) (w : Fin n → ℕ),
      ∃ α₀ : Fin n →₀ ℕ,
        MvPolynomial.eval ζ (divDeriv α₀ P) ≠ 0 ∧
        VanishesBelow P ζ w (∑ j : Fin n, (α₀ j : ℝ) / (w j : ℝ)) := by
    intro n P hP ζ w
    let degP : Fin n → ℕ := fun j => P.support.sup fun γ => γ j
    let Box : Finset (Fin n →₀ ℕ) :=
      (Fintype.piFinset fun j : Fin n => Finset.range (degP j + 1)).image
        Finsupp.equivFunOnFinite.symm
    let NonZero : Finset (Fin n →₀ ℕ) := Box.filter fun α => MvPolynomial.eval ζ (divDeriv α P) ≠ 0
    have hmemBox : ∀ α : Fin n →₀ ℕ, MvPolynomial.eval ζ (divDeriv α P) ≠ 0 → α ∈ Box := by
      intro α hα
      have hne : divDeriv α P ≠ 0 := fun h0 => hα (by rw [h0, map_zero])
      obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hne
      rw [MvPolynomial.mem_support_iff, coeff_divDeriv] at hγ
      have hPne : MvPolynomial.coeff (γ + α) P ≠ 0 := fun h0 => hγ (by simp [h0])
      have hPmem : γ + α ∈ P.support := MvPolynomial.mem_support_iff.mpr hPne
      refine Finset.mem_image.mpr ⟨(α : Fin n → ℕ), ?_, by ext j; rfl⟩
      refine Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_
      have hle1 : α j ≤ (γ + α) j := by simp
      have hle2 : (γ + α) j ≤ degP j := Finset.le_sup (f := fun β : Fin n →₀ ℕ => β j) hPmem
      omega
    have hneNZ : NonZero.Nonempty := by
      obtain ⟨α, hα⟩ := exists_eval_divDeriv_ne_zero hP ζ
      exact ⟨α, Finset.mem_filter.mpr ⟨hmemBox α hα, hα⟩⟩
    obtain ⟨α₀, hα₀mem, hα₀min⟩ :=
      Finset.exists_min_image NonZero (fun α => ∑ j : Fin n, (α j : ℝ) / (w j : ℝ)) hneNZ
    refine ⟨α₀, (Finset.mem_filter.mp hα₀mem).2, ?_⟩
    intro α hαlt
    by_contra hne
    have hmem : α ∈ NonZero := Finset.mem_filter.mpr ⟨hmemBox α hne, hne⟩
    exact not_lt_of_ge (hα₀min α hmem) hαlt
  obtain ⟨α₀, hα₀ne, hUvan⟩ := hmin U hU (fun j => ξ j.castSucc) (fun j => d j.castSucc)
  obtain ⟨β₀, hβ₀ne, hVvan⟩ := hmin V hV (fun _ => ξ (Fin.last m)) (fun _ => d (Fin.last m))
  refine ⟨∑ j : Fin m, (α₀ j : ℝ) / (d j.castSucc : ℝ),
    ∑ j : Fin 1, (β₀ j : ℝ) / (d (Fin.last m) : ℝ),
    Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ?_, hUvan, hVvan⟩
  by_contra hlt
  push Not at hlt
  have hsum_eq : (∑ j : Fin (m + 1), (joinIdx α₀ β₀ j : ℝ) / (d j : ℝ)) =
      (∑ j : Fin m, (α₀ j : ℝ) / (d j.castSucc : ℝ)) +
        (∑ j : Fin 1, (β₀ j : ℝ) / (d (Fin.last m) : ℝ)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]
    simp only [joinIdx_castSucc, joinIdx_last]
  have h0 := hUV (joinIdx α₀ β₀) (by linarith)
  rw [divDeriv_joinIdx_embLeft_mul_embRight, map_mul, eval_embLeft, eval_embRight] at h0
  exact mul_ne_zero hα₀ne hβ₀ne h0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L1597-L1684 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem roth_lemma_one_bound {Q : MvPolynomial (Fin 1) ℤ} {D : ℕ} {p : ℤ} {q : ℕ} {θ : ℝ}
    (hQ : Q ≠ 0) (hdeg : DegLe Q (fun _ => D)) (hD : 1 ≤ D)
    (hq : 0 < q) (hcop : IsCoprime p (q : ℤ)) (_hθ : 0 < θ)
    (hvan : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) Q)
      (fun _ => (p : ℚ) / (q : ℚ)) (fun _ => D) θ) :
    q ^ ⌈θ * (D : ℝ)⌉₊ ≤ polyHeight Q := by
  classical
  set k := ⌈θ * (D : ℝ)⌉₊
  set r : ℚ := (p : ℚ) / (q : ℚ)
  let Q₁ : Polynomial ℤ := mvOneToPoly Q
  let Q_Q : MvPolynomial (Fin 1) ℚ := MvPolynomial.map (Int.castRingHom ℚ) Q
  have hQ₁ne : Q₁ ≠ 0 := by
    intro h0
    apply hQ
    ext α
    have hα : α = Finsupp.single 0 (α 0) := by
      refine Finsupp.ext fun j => ?_
      have hj : j = 0 := Fin.eq_zero j; subst hj; simp
    rw [hα, ← coeff_mvOneToPoly]
    change Q₁.coeff (α 0) = _
    rw [h0, Polynomial.coeff_zero, MvPolynomial.coeff_zero]
  have hdivQ : (Polynomial.X - Polynomial.C r) ^ k ∣ Q₁.map (Int.castRingHom ℚ) := by
    rw [← mvOneToPoly_map]
    let Q_P : MvPolynomial (Fin 1) (Polynomial ℚ) := MvPolynomial.map Polynomial.C Q_Q
    have hdegP : DegLe Q_P (fun _ => D) :=
      degLe_map Polynomial.C (degLe_map (Int.castRingHom ℚ) hdeg)
    have htay := eval_eq_taylor_divDeriv Q_P (fun _ => D) hdegP
      (fun _ => Polynomial.X) (fun _ => Polynomial.C r)
    have hlhs : MvPolynomial.eval (fun _ => Polynomial.X) Q_P = mvOneToPoly Q_Q := by
      simp [Q_P, mvOneToPoly, MvPolynomial.eval_map]
    rw [hlhs] at htay
    rw [htay]
    refine Finset.dvd_sum fun α _ => ?_
    rw [Fin.prod_univ_one]
    by_cases hlt : α 0 < k
    · have hαlt : ((α 0 : ℕ) : ℝ) < θ * (D : ℝ) := Nat.lt_ceil.mp hlt
      have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
      have hwlt : (∑ j : Fin 1, ((Finsupp.equivFunOnFinite.symm α) j : ℝ) / ((D : ℕ) : ℝ)) < θ := by
        rw [Fin.sum_univ_one]
        simpa [div_lt_iff₀ hDR] using hαlt
      have hzero : MvPolynomial.eval (fun _ => r)
          (divDeriv (Finsupp.equivFunOnFinite.symm α) Q_Q) = 0 := hvan _ hwlt
      have hevC : MvPolynomial.eval (fun _ => Polynomial.C r)
          (divDeriv (Finsupp.equivFunOnFinite.symm α) Q_P) =
          Polynomial.C (MvPolynomial.eval (fun _ => r)
            (divDeriv (Finsupp.equivFunOnFinite.symm α) Q_Q)) := by
        rw [← divDeriv_map Polynomial.C, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
          MvPolynomial.eval_eq', map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_mul, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
      rw [hevC, hzero, map_zero, zero_mul]
      exact dvd_zero _
    · have hge : k ≤ α 0 := by omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hge) _
  obtain ⟨R, hR⟩ := linear_pow_dvd_int_poly hq hcop hdivQ
  have hRne : R ≠ 0 := fun h0 => hQ₁ne (by rw [hR, h0, mul_zero])
  have hlin_lc : (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p).leadingCoeff = (q : ℤ) := by
    have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hdeg1 : (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p).natDegree = 1 := by
      have h1 : (Polynomial.C (q : ℤ) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul_X _ hqZ]
      have h2 : (Polynomial.C p).natDegree = 0 := Polynomial.natDegree_C p
      have hlt : (Polynomial.C p).degree < (Polynomial.C (q : ℤ) * Polynomial.X).degree := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.mpr hqZ) Polynomial.X_ne_zero),
          h1]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      rw [sub_eq_add_neg]
      have hlt' : (-Polynomial.C p).degree < (Polynomial.C (q : ℤ) * Polynomial.X).degree := by
        rwa [Polynomial.degree_neg]
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt', h1]
    rw [Polynomial.leadingCoeff, hdeg1]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero]
  have hlc : Q₁.leadingCoeff = (q : ℤ) ^ k * R.leadingCoeff := by
    rw [hR, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hlin_lc]
  have hRlc_pos : 1 ≤ R.leadingCoeff.natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hRne))
  have hqk_le : q ^ k ≤ Q₁.leadingCoeff.natAbs := by
    rw [hlc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right (q ^ k) hRlc_pos
  have hlc_le : Q₁.leadingCoeff.natAbs ≤ polyHeight Q := by
    rw [Polynomial.leadingCoeff, coeff_mvOneToPoly]
    exact coeff_natAbs_le_polyHeight Q _
  exact hqk_le.trans hlc_le

lemma ratio_chain {m : ℕ} {γ : ℝ} {d : Fin (m+1) → ℕ} (_hγ : 0 ≤ γ) (h1 : γ ≤ 1)
    (h : ∀ j : Fin m, (d j.succ : ℝ) ≤ γ * d j.castSucc) :
    ∀ j : Fin m, (d (Fin.last m) : ℝ) ≤ γ * d j.castSucc := by
  have f (n : ℕ) (hn : n ≤ m) :
      (d (Fin.last m) : ℝ) ≤ d ⟨n,by omega⟩ := by
    induction hn using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ n hn ih =>
      let j : Fin m := ⟨n,hn⟩
      exact ih.trans ((h j).trans (mul_le_of_le_one_left (by positivity) h1))
  exact fun j => (f (j.val+1) j.isLt).trans (h j)

lemma sum_max_sub_div_ge {θ : ℝ} {d r : ℕ} (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d+1) :
    (r:ℝ) * (θ^2/2) ≤ ∑ i : Fin r, max 0 (θ - (i.val : ℝ) / d) := by
  let m := max 1 (r-1)
  let k := ⌈(m:ℝ)*θ⌉₊
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
  have hmd : m ≤ d := by unfold m; omega
  have hmr : m ≤ r := by unfold m; omega
  have hrm : (r:ℝ) ≤ m+1 := by exact_mod_cast (show r ≤ m+1 by unfold m; omega)
  have hk : k ≤ m := Nat.ceil_le.mpr (mul_le_of_le_one_right hm.le ht')
  have hk1 : 0 ≤ (k:ℝ)-m*θ := sub_nonneg.mpr (Nat.le_ceil _)
  have hk2 : 0 ≤ 1-((k:ℝ)-m*θ) := by
    have : (k:ℝ) < m*θ+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  rw [Fin.sum_univ_eq_sum_range (fun i => max 0 (θ - (i:ℝ)/d))]
  calc
    _ ≤ ((m:ℝ)+1)*(θ^2/2) := by gcongr
    _ ≤ ∑ i ∈ range k, (θ-(i:ℝ)/m) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.sum_div]
      have t : 2*(∑ i ∈ range k, (i:ℝ)) = k*((k:ℝ)-1) := by
        have h := congrArg (fun z : ℕ => (z:ℝ)) (sum_range_id_mul_two k)
        by_cases hk : k = 0
        · simp [hk]
        push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at h
        linarith
      rw [le_sub_iff_add_le, add_comm _ (_ / _), ← le_sub_iff_add_le, div_le_iff₀ hm]
      linarith only [t,mul_nonneg hk1 hk2,mul_nonneg hm.le (mul_nonneg ht (sub_nonneg.mpr ht'))]
    _ ≤ ∑ i ∈ range k, max 0 (θ-(i:ℝ)/d) := by
      refine sum_le_sum fun i _ => le_trans ?_ (le_max_right _ _)
      gcongr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (hk.trans hmr))
      (fun _ _ _ => le_max_left _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L1935-L2475 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem roth_lemma : ∀ (m : ℕ) (η : ℝ), 0 < η →
    ∃ (γ : ℝ) (B : ℕ), 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ B ∧
      ∀ (P : MvPolynomial (Fin (m + 1)) ℤ) (d : Fin (m + 1) → ℕ)
        (p : Fin (m + 1) → ℤ) (q : Fin (m + 1) → ℕ),
        P ≠ 0 →
        DegLe P d →
        (∀ j, 1 ≤ d j) →
        (∀ j, 0 < q j) →
        (∀ j, IsCoprime (p j) (q j : ℤ)) →
        (∀ j : Fin m, (d j.succ : ℝ) ≤ γ * (d j.castSucc : ℝ)) →
        (∀ j : Fin (m + 1),
          ((polyHeight P : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (d i))) ^ B < (q j : ℝ) ^ (d j)) →
        ¬ VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
            (fun j => (p j : ℚ) / (q j : ℚ)) d η := by
  intro m
  induction m with
  | zero =>
    intro η hη
    let B := ⌈1 / η⌉₊ + 1
    refine ⟨1, B, zero_lt_one, le_rfl, by omega, ?_⟩
    intro P d p q hP hdeg hd hq hcop _ hdom hvan
    have hdeg0 : DegLe P (fun _ => d 0) := fun α hα j => by
      rw [Fin.eq_zero j]; exact hdeg α hα 0
    have hvan0 : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
        (fun _ => (p 0 : ℚ) / (q 0 : ℚ)) (fun _ => d 0) η := by
      have hξ : (fun j : Fin 1 => (p j : ℚ) / (q j : ℚ)) = (fun _ => (p 0 : ℚ) / (q 0 : ℚ)) :=
        funext fun j => by rw [Fin.eq_zero j]
      intro α hα
      rw [← hξ]
      apply hvan α
      simpa [Fin.sum_univ_one] using hα
    have h1 : q 0 ^ ⌈η * (d 0 : ℝ)⌉₊ ≤ polyHeight P :=
      roth_lemma_one_bound hP hdeg0 (hd 0) (hq 0) (hcop 0) hη hvan0
    have hB_ge : 1 ≤ η * (B : ℝ) := by
      have hceil : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil (1 / η)
      have hle : (⌈1 / η⌉₊ : ℝ) ≤ (B : ℝ) := by
        dsimp only [B]; push_cast; linarith
      have := (div_le_iff₀ hη).mp (hceil.trans hle)
      linarith
    set k := ⌈η * (d 0 : ℝ)⌉₊
    have hdk : d 0 ≤ B * k := by
      have hk : η * (d 0 : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
      have hR : (d 0 : ℝ) ≤ (B : ℝ) * (k : ℝ) := by
        calc (d 0 : ℝ) = 1 * (d 0 : ℝ) := (one_mul _).symm
          _ ≤ (η * (B : ℝ)) * (d 0 : ℝ) :=
              mul_le_mul_of_nonneg_right hB_ge (Nat.cast_nonneg _)
          _ = (B : ℝ) * (η * (d 0 : ℝ)) := by ring
          _ ≤ (B : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
      exact_mod_cast hR
    have hq_ge1 : (1 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast hq 0
    have hpow : (q 0 : ℝ) ^ (d 0) ≤ (polyHeight P : ℝ) ^ B := by
      calc (q 0 : ℝ) ^ (d 0)
          ≤ (q 0 : ℝ) ^ (B * k) := pow_le_pow_right₀ hq_ge1 hdk
        _ = ((q 0 : ℝ) ^ k) ^ B := by rw [mul_comm, pow_mul]
        _ ≤ (polyHeight P : ℝ) ^ B := by
            gcongr
            exact_mod_cast h1
    have h2ge1 : (1 : ℝ) ≤ ∏ i : Fin 1, (2 : ℝ) ^ (d i) := by
      rw [Fin.prod_univ_one]
      exact one_le_pow₀ (by norm_num)
    have hHge0 : (0 : ℝ) ≤ (polyHeight P : ℝ) := Nat.cast_nonneg _
    have hle_dom : (polyHeight P : ℝ) ^ B ≤
        ((polyHeight P : ℝ) * (∏ i : Fin 1, (2 : ℝ) ^ (d i))) ^ B := by
      gcongr
      exact le_mul_of_one_le_right hHge0 h2ge1
    exact not_lt_of_ge (hpow.trans hle_dom) (hdom 0)
  | succ m ih =>
    intro η hη
    let η₀ := min η 1
    have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
    have hη₀_le1 : η₀ ≤ 1 := min_le_right η 1
    have hη₀_leη : η₀ ≤ η := min_le_left η 1
    let η' := η₀ ^ 2 / 16
    have hη'_pos : 0 < η' := by positivity
    obtain ⟨γ', B', hγ'_pos, hγ'_le1, hB'_ge1, hIH⟩ := ih η' hη'_pos
    let γ := min γ' (η₀ / 2)
    have hγ_pos : 0 < γ := lt_min hγ'_pos (by linarith)
    have hγ_le1 : γ ≤ 1 := (min_le_left _ _).trans hγ'_le1
    have hγ_leγ' : γ ≤ γ' := min_le_left _ _
    have hγ_leη2 : γ ≤ η₀ / 2 := min_le_right _ _
    let K := ⌈1 / η'⌉₊ + 1
    let B := max (4 * B') (3 * K)
    have hB_ge1 : 1 ≤ B := le_trans (by omega) (le_max_left (4 * B') (3 * K))
    refine ⟨γ, B, hγ_pos, hγ_le1, hB_ge1, ?_⟩
    intro P d p q hP hdeg hd hq hcop hrat hdom hvan
    have hvan0 : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
        (fun j => (p j : ℚ) / (q j : ℚ)) d η₀ := vanishesBelow_of_le hvan hη₀_leη
    -- Step 1: Decompose P.map ℚ = ∑_{t : Fin r} embLeft (u t) * embRight (v t) with u, v linearly independent
    let dm := d (Fin.last (m + 1))
    have hdm_pos : 1 ≤ dm := hd (Fin.last (m + 1))
    let Pcoeff : Fin (dm + 1) → MvPolynomial (Fin (m + 1)) ℚ := fun k =>
      ∑ α ∈ P.support.image splitLeft,
        MvPolynomial.monomial α
          ((MvPolynomial.coeff (joinIdx α (Finsupp.single 0 k.val)) P : ℤ) : ℚ)
    have hP_decomp_raw : MvPolynomial.map (Int.castRingHom ℚ) P =
        ∑ k : Fin (dm + 1), embLeft (Pcoeff k) * embRight (MvPolynomial.X 0 ^ k.val) := by
      ext γ'
      rw [← joinIdx_split γ', MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
      set α := splitLeft γ'
      set β := splitRight γ'
      have hterm : ∀ k : Fin (dm + 1),
          MvPolynomial.coeff (joinIdx α β)
            (embLeft (Pcoeff k) * embRight (MvPolynomial.X 0 ^ k.val)) =
          if β 0 = k.val then MvPolynomial.coeff α (Pcoeff k) else 0 := by
        intro k
        rw [coeff_joinIdx_embLeft_mul_embRight]
        have hX : MvPolynomial.X (R := ℚ) (0 : Fin 1) ^ k.val =
            MvPolynomial.monomial (Finsupp.single 0 k.val) (1 : ℚ) := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [hX, MvPolynomial.coeff_monomial]
        have hiff : Finsupp.single (0 : Fin 1) k.val = β ↔ β 0 = k.val := by
          constructor
          · intro h; have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simpa using this.symm
          · intro h; refine Finsupp.ext fun j => ?_; have hj : j = 0 := Fin.eq_zero j; subst hj; simp [h]
        by_cases h : β 0 = k.val
        · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
        · rw [if_neg (fun he => h (hiff.mp he)), if_neg h, mul_zero]
      simp only [hterm]
      by_cases hβle : β 0 ≤ dm
      · let k₀ : Fin (dm + 1) := ⟨β 0, by omega⟩
        rw [Finset.sum_eq_single k₀ (fun k _ hk => if_neg (fun h => hk (Fin.ext h.symm)))
          (fun h => absurd (Finset.mem_univ k₀) h), if_pos rfl]
        simp only [Pcoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hmem : α ∈ P.support.image splitLeft
        · rw [Finset.sum_eq_single α (fun a _ ha => if_neg ha) (fun h => absurd hmem h), if_pos rfl]
          have hβeq : Finsupp.single 0 k₀.val = β := by
            refine Finsupp.ext fun j => ?_; have hj : j = 0 := Fin.eq_zero j; subst hj; simp [k₀]
          rw [hβeq]; rfl
        · rw [Finset.sum_eq_zero (fun a ha => if_neg (fun h => hmem (by rwa [← h])))]
          have hnot : joinIdx α β ∉ P.support := fun h =>
            hmem (Finset.mem_image.mpr ⟨joinIdx α β, h, splitLeft_joinIdx α β⟩)
          have h0 := MvPolynomial.notMem_support_iff.mp hnot
          simp [h0]
      · rw [Finset.sum_eq_zero (fun k _ => if_neg (fun h => hβle (by omega)))]
        have hnot : joinIdx α β ∉ P.support := fun h => by
          have hle := hdeg (joinIdx α β) h (Fin.last (m + 1))
          simp only [joinIdx_last] at hle
          exact hβle hle
        have h0 := MvPolynomial.notMem_support_iff.mp hnot
        simp [h0]
    let Msub : Submodule ℚ (MvPolynomial (Fin (m + 1)) ℚ) :=
      Submodule.span ℚ (Set.range Pcoeff)
    have hfinM : Module.Finite ℚ Msub :=
      Module.Finite.span_of_finite ℚ (Set.finite_range Pcoeff)
    let r := Module.finrank ℚ Msub
    let b : Module.Basis (Fin r) ℚ Msub := Module.finBasis ℚ Msub
    have hr_le : r ≤ dm + 1 := by
      have hspan : Module.finrank ℚ Msub ≤ (Finset.univ.image Pcoeff).card := by
        simpa [Msub] using finrank_span_le_card (R := ℚ) (s := Set.range Pcoeff)
      exact hspan.trans (by simpa using (Finset.card_image_le (s := Finset.univ) (f := Pcoeff)))
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr0' : r = 0 := by omega
      have hsub_bot : Msub = ⊥ := Submodule.finrank_eq_zero.mp hr0'
      have hall0 : ∀ k : Fin (dm + 1), Pcoeff k = 0 := by
        intro k
        have hmem : Pcoeff k ∈ Msub := Submodule.subset_span (Set.mem_range_self k)
        rw [hsub_bot, Submodule.mem_bot] at hmem
        exact hmem
      have hP0 : MvPolynomial.map (Int.castRingHom ℚ) P = 0 := by
        rw [hP_decomp_raw]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hall0 k, map_zero, zero_mul]
      exact hP (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hP0))
    let u : Fin r → MvPolynomial (Fin (m + 1)) ℚ := fun t => (b t : MvPolynomial (Fin (m + 1)) ℚ)
    let ccoef : Fin (dm + 1) → Fin r → ℚ := fun k t =>
      b.repr ⟨Pcoeff k, Submodule.subset_span (Set.mem_range_self k)⟩ t
    let v : Fin r → MvPolynomial (Fin 1) ℚ := fun t =>
      ∑ k : Fin (dm + 1), MvPolynomial.C (ccoef k t) * MvPolynomial.X 0 ^ k.val
    have hu_li : LinearIndependent ℚ u :=
      b.linearIndependent.map' Msub.subtype (Submodule.ker_subtype Msub)
    have hv_li : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hgk : ∀ k : Fin (dm + 1), ∑ t : Fin r, g t * ccoef k t = 0 := by
        intro k
        have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 k.val)) hg
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
        have hterm : ∀ t : Fin r,
            MvPolynomial.coeff (Finsupp.single 0 k.val) (g t • v t) = g t * ccoef k t := by
          intro t
          rw [MvPolynomial.coeff_smul, smul_eq_mul]
          congr 1
          simp only [v, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single k (fun k' _ hk' => ?_) (fun h => absurd (Finset.mem_univ k) h)]
          · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial, if_pos rfl]
          · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial, if_neg]
            intro heq
            apply hk'
            ext
            have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq
            simpa using this
        simpa [hterm] using hcoeff
      let φ : Msub →ₗ[ℚ] ℚ := b.constr ℚ g
      have hφ_zero : ∀ x : Msub, φ x = 0 := by
        intro ⟨x, hx⟩
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨k, rfl⟩ := hy
          have hrep := (b.sum_repr ⟨Pcoeff k, Submodule.subset_span (Set.mem_range_self k)⟩).symm
          conv_lhs => rw [hrep]
          rw [map_sum]
          have : ∑ t : Fin r, φ (ccoef k t • b t) = ∑ t : Fin r, g t * ccoef k t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_smul, smul_eq_mul, Module.Basis.constr_basis, mul_comm]
          rw [this, hgk k]
        | zero => exact map_zero φ
        | add x y hx hy ihx ihy =>
          change φ (⟨x, hx⟩ + ⟨y, hy⟩) = 0
          rw [map_add, ihx, ihy, add_zero]
        | smul a x hx ihx =>
          change φ (a • ⟨x, hx⟩) = 0
          rw [map_smul, ihx, smul_zero]
      intro t
      have := hφ_zero (b t)
      simpa [φ] using this
    have hP_uv : MvPolynomial.map (Int.castRingHom ℚ) P =
        ∑ t : Fin r, embLeft (u t) * embRight (v t) := by
      rw [hP_decomp_raw]
      have hPk : ∀ k : Fin (dm + 1), Pcoeff k = ∑ t : Fin r, (ccoef k t) • u t := by
        intro k
        have h := (b.sum_repr ⟨Pcoeff k, Submodule.subset_span (Set.mem_range_self k)⟩).symm
        have hsub := congrArg Msub.subtype h
        rw [map_sum] at hsub
        simp only [map_smul, Submodule.subtype_apply] at hsub
        exact hsub
      calc ∑ k : Fin (dm + 1), embLeft (Pcoeff k) * embRight (MvPolynomial.X 0 ^ k.val)
          = ∑ k : Fin (dm + 1), ∑ t : Fin r,
              MvPolynomial.C (ccoef k t) * embLeft (u t) * embRight (MvPolynomial.X 0 ^ k.val) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hPk k, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [MvPolynomial.smul_eq_C_mul, map_mul]
            simp [embLeft, AlgHom.toRingHom_eq_coe]
        _ = ∑ t : Fin r, ∑ k : Fin (dm + 1),
              embLeft (u t) * (MvPolynomial.C (ccoef k t) * embRight (MvPolynomial.X 0 ^ k.val)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ t : Fin r, embLeft (u t) * embRight (v t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            simp [v, map_sum, map_mul, embRight, AlgHom.toRingHom_eq_coe]
    -- Step 2: Construct generalized Wronskian W over ℤ and factor W = embLeft U₀ * embRight V₀
    obtain ⟨α, hαord, hUdet⟩ := exists_generalized_wronskian_ne_zero r u hu_li
    have hVdet := wronskian_one_ne_zero v hv_li
    let M_int : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (m + 2)) ℤ) :=
      Matrix.of fun s t => divDeriv (joinIdx (α s) (Finsupp.single 0 t.val)) P
    let W : MvPolynomial (Fin (m + 2)) ℤ := M_int.det
    let Umat : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (m + 1)) ℚ) :=
      Matrix.of fun s k => divDeriv (α s) (u k)
    let Vmat : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 1) ℚ) :=
      Matrix.of fun t k => divDeriv (Finsupp.single 0 t.val) (v k)
    have hWfac : MvPolynomial.map (Int.castRingHom ℚ) W = embLeft Umat.det * embRight Vmat.det := by
      rw [show W = M_int.det from rfl, RingHom.map_det]
      have hMprod : M_int.map (MvPolynomial.map (Int.castRingHom ℚ)) =
          (Umat.map embLeft) * (Vmat.map embRight).transpose := by
        ext s t
        simp only [Matrix.map_apply, M_int, Matrix.of_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Umat, Vmat]
        rw [divDeriv_map, hP_uv, divDeriv_sum]
        simp_rw [divDeriv_joinIdx_embLeft_mul_embRight]
      change (M_int.map (MvPolynomial.map (Int.castRingHom ℚ))).det = _
      rw [hMprod, Matrix.det_mul, Matrix.det_transpose]
      congr 1
      · exact (RingHom.map_det embLeft Umat).symm
      · exact (RingHom.map_det embRight Vmat).symm
    have hWne : W ≠ 0 := by
      intro h0
      have h0Q : MvPolynomial.map (Int.castRingHom ℚ) W = 0 := by rw [h0, map_zero]
      rw [hWfac] at h0Q
      have hembL : embLeft (m := m + 1) Umat.det ≠ 0 := fun h =>
        hUdet (MvPolynomial.rename_injective _ (Fin.castSucc_injective (m + 1))
          (by simpa [embLeft, AlgHom.toRingHom_eq_coe] using h))
      have hembR : embRight (m := m + 1) Vmat.det ≠ 0 := by
        intro h
        apply hVdet
        have hinj : Function.Injective (fun _ : Fin 1 => Fin.last (m + 1)) := fun a b _ =>
          (Fin.eq_zero a).trans (Fin.eq_zero b).symm
        exact MvPolynomial.rename_injective _ hinj
          (by simpa [embRight, AlgHom.toRingHom_eq_coe] using h)
      exact mul_ne_zero hembL hembR h0Q
    obtain ⟨U₀, V₀, hWUV, hU₀ne, hV₀ne⟩ := factor_int_split hWne hWfac
    -- Step 3: Degree and Height bounds on W, U₀, V₀
    have hM_deg : ∀ s t : Fin r, DegLe (M_int s t) d := fun s t => degLe_divDeriv hdeg _
    have hW_deg : DegLe W (fun j => r * d j) := by
      rw [show W = M_int.det from rfl, Matrix.det_apply]
      refine degLe_sum Finset.univ _ _ fun σ _ => ?_
      have hprod := degLe_prod Finset.univ (fun i : Fin r => M_int (σ i) i) d (fun i _ => hM_deg (σ i) i)
      simp only [Finset.card_univ, Fintype.card_fin] at hprod
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simpa [h1] using hprod
      · simpa [h1] using degLe_neg hprod
    obtain ⟨hU₀_deg, hV₀_deg⟩ := degLe_of_embLeft_mul_embRight hU₀ne hV₀ne (hWUV ▸ hW_deg)
    let T := ∏ j : Fin (m + 2), 2 ^ (d j)
    have hW_ht : polyHeight W ≤ (polyHeight P * T ^ 3) ^ r := by
      rw [show W = M_int.det from rfl, Matrix.det_apply]
      have hterm : ∀ σ : Equiv.Perm (Fin r),
          polyHeight ((Equiv.Perm.sign σ) • ∏ i : Fin r, M_int (σ i) i) ≤
            (T * (T * polyHeight P)) ^ r := by
        intro σ
        rw [polyHeight_units_smul]
        have h := polyHeight_prod_le Finset.univ (fun i : Fin r => M_int (σ i) i) d
          (T * polyHeight P) (fun i _ => hM_deg (σ i) i)
          (fun i _ => polyHeight_divDeriv_le hdeg _)
        simpa [T, Finset.card_univ, Fintype.card_fin] using h
      have hsum := (polyHeight_sum_le Finset.univ _).trans
        (Finset.sum_le_card_nsmul Finset.univ _ ((T * (T * polyHeight P)) ^ r) (fun σ _ => hterm σ))
      simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at hsum
      have hfac_le : r.factorial ≤ T ^ r := by
        have h1 : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
        have h2 : r ≤ T := by
          have hr1 : r ≤ 2 ^ dm := hr_le.trans Nat.lt_two_pow_self
          have h2T : 2 ^ dm ≤ T := by
            have hmem : Fin.last (m + 1) ∈ (Finset.univ : Finset (Fin (m + 2))) := Finset.mem_univ _
            have hdvd := Finset.dvd_prod_of_mem (fun j : Fin (m + 2) => 2 ^ (d j)) hmem
            have hTpos : 0 < T := Finset.prod_pos fun j _ => pow_pos (by omega) _
            exact Nat.le_of_dvd hTpos hdvd
          exact hr1.trans h2T
        exact h1.trans (Nat.pow_le_pow_left h2 r)
      calc polyHeight (∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ) • ∏ i : Fin r, M_int (σ i) i)
          ≤ r.factorial * (T * (T * polyHeight P)) ^ r := hsum
        _ ≤ T ^ r * (T * (T * polyHeight P)) ^ r := Nat.mul_le_mul_right _ hfac_le
        _ = (polyHeight P * T ^ 3) ^ r := by rw [← mul_pow]; congr 1; ring
    have hht_split : polyHeight U₀ * polyHeight V₀ = polyHeight W := by
      rw [hWUV, polyHeight_embLeft_mul_embRight]
    have hU₀_ht : polyHeight U₀ ≤ polyHeight W := by
      rw [← hht_split]
      exact Nat.le_mul_of_pos_right _ (polyHeight_pos_of_ne_zero hV₀ne)
    have hV₀_ht : polyHeight V₀ ≤ polyHeight W := by
      rw [← hht_split]
      exact Nat.le_mul_of_pos_left _ (polyHeight_pos_of_ne_zero hU₀ne)
    -- Step 4: Vanishing index of W is at least r * (η₀^2 / 8)
    have hratio_last : ∀ k : Fin (m + 1), (dm : ℝ) ≤ γ * (d k.castSucc : ℝ) :=
      ratio_chain hγ_pos.le hγ_le1 hrat
    have hM_van : ∀ s t : Fin r,
        VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) (M_int s t))
          (fun j => (p j : ℚ) / (q j : ℚ)) d (max 0 (η₀ / 2 - (t.val : ℝ) / (dm : ℝ))) := by
      intro s t
      have h1 : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) (M_int s t))
          (fun j => (p j : ℚ) / (q j : ℚ)) d
          (η₀ - ∑ j : Fin (m + 2), ((joinIdx (α s) (Finsupp.single 0 t.val)) j : ℝ) / (d j : ℝ)) := by
        simp only [M_int, Matrix.of_apply]
        rw [divDeriv_map]
        exact vanishesBelow_divDeriv hvan0 _
      have hα_sum : (∑ j : Fin (m + 1), (α s j : ℝ) / (d j.castSucc : ℝ)) ≤ γ := by
        have hdmR : (0 : ℝ) < dm := Nat.cast_pos.mpr (by omega)
        have hle1 : ∀ j : Fin (m + 1),
            (α s j : ℝ) / (d j.castSucc : ℝ) ≤ (α s j : ℝ) * (γ / (dm : ℝ)) := by
          intro j
          have hdjR : (0 : ℝ) < d j.castSucc := Nat.cast_pos.mpr (by have := hd j.castSucc; omega)
          rw [div_le_iff₀ hdjR]
          have hratj := hratio_last j
          have h1' : (α s j : ℝ) * (dm : ℝ) ≤ (α s j : ℝ) * (γ * (d j.castSucc : ℝ)) :=
            mul_le_mul_of_nonneg_left hratj (Nat.cast_nonneg _)
          have h2' : (α s j : ℝ) * (γ / (dm : ℝ)) * (d j.castSucc : ℝ) =
              ((α s j : ℝ) * (γ * (d j.castSucc : ℝ))) / (dm : ℝ) := by ring
          rw [h2', le_div_iff₀ hdmR]
          exact h1'
        calc (∑ j : Fin (m + 1), (α s j : ℝ) / (d j.castSucc : ℝ))
            ≤ ∑ j : Fin (m + 1), (α s j : ℝ) * (γ / (dm : ℝ)) :=
              Finset.sum_le_sum fun j _ => hle1 j
          _ = (∑ j : Fin (m + 1), (α s j : ℝ)) * (γ / (dm : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (s.val : ℝ) * (γ / (dm : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hγ_pos.le hdmR.le)
              exact_mod_cast hαord s
          _ ≤ (dm : ℝ) * (γ / (dm : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hγ_pos.le hdmR.le)
              have hs : s.val ≤ dm := by have := s.isLt; omega
              exact_mod_cast hs
          _ = γ := mul_div_cancel₀ γ hdmR.ne'
      have hjoin_sum : (∑ j : Fin (m + 2),
            ((joinIdx (α s) (Finsupp.single 0 t.val)) j : ℝ) / (d j : ℝ)) =
          (∑ j : Fin (m + 1), (α s j : ℝ) / (d j.castSucc : ℝ)) + (t.val : ℝ) / (dm : ℝ) := by
        rw [Fin.sum_univ_castSucc]
        simp [dm,joinIdx_castSucc,joinIdx_last]
      by_cases hneg : η₀ / 2 - (t.val : ℝ) / (dm : ℝ) ≤ 0
      · rw [max_eq_left hneg]
        exact vanishesBelow_nonpos _ _ _ le_rfl
      · rw [max_eq_right (le_of_not_ge hneg)]
        refine vanishesBelow_of_le h1 ?_
        rw [hjoin_sum]
        linarith
    have hW_van : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) W)
        (fun j => (p j : ℚ) / (q j : ℚ)) d ((r : ℝ) * (η₀ ^ 2 / 8)) := by
      rw [show W = M_int.det from rfl, Matrix.det_apply, map_sum]
      refine vanishesBelow_sum Finset.univ _ _ _ _ fun σ _ => ?_
      have hprod_van : VanishesBelow (∏ i : Fin r, MvPolynomial.map (Int.castRingHom ℚ) (M_int (σ i) i))
          (fun j => (p j : ℚ) / (q j : ℚ)) d
          (∑ i : Fin r, max 0 (η₀ / 2 - (i.val : ℝ) / (dm : ℝ))) :=
        vanishesBelow_prod Finset.univ _ _ _ _ fun i _ => hM_van (σ i) i
      have hsum_ge : (r : ℝ) * (η₀ ^ 2 / 8) ≤
          ∑ i : Fin r, max 0 (η₀ / 2 - (i.val : ℝ) / (dm : ℝ)) := by
        have h := sum_max_sub_div_ge (θ := η₀ / 2) (by linarith) (by linarith) hdm_pos hr_pos hr_le
        have heq : (r : ℝ) * ((η₀ / 2) ^ 2 / 2) = (r : ℝ) * (η₀ ^ 2 / 8) := by ring
        linarith
      have hprod_van' := vanishesBelow_of_le hprod_van hsum_ge
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simpa [h1, map_prod] using hprod_van'
      · simpa [h1, map_prod] using vanishesBelow_neg hprod_van'
    have hW_van_scaled : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) W)
        (fun j => (p j : ℚ) / (q j : ℚ)) (fun j => r * d j) (η₀ ^ 2 / 8) := by
      have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (r : ℝ) * (η₀ ^ 2 / 8) / (r : ℝ) = η₀ ^ 2 / 8 := mul_div_cancel_left₀ _ hrR
      rw [← heq]
      exact (vanishesBelow_scale_weights (by omega : 0 < r)).mpr hW_van
    -- Step 5: Split W.map ℚ = embLeft (U₀.map ℚ) * embRight (V₀.map ℚ) and contradict IH or Base Case
    have hW_split_Q : MvPolynomial.map (Int.castRingHom ℚ) W =
        embLeft (MvPolynomial.map (Int.castRingHom ℚ) U₀) *
          embRight (MvPolynomial.map (Int.castRingHom ℚ) V₀) := by
      rw [hWUV, map_mul, embLeft_map, embRight_map]
    have hU₀Q_ne : MvPolynomial.map (Int.castRingHom ℚ) U₀ ≠ 0 := fun h0 =>
      hU₀ne (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
    have hV₀Q_ne : MvPolynomial.map (Int.castRingHom ℚ) V₀ ≠ 0 := fun h0 =>
      hV₀ne (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
    obtain ⟨θ₁, θ₂, _, _, hθsum, hU₀_van, hV₀_van⟩ :=
      vanishesBelow_mul_split hU₀Q_ne hV₀Q_ne (hW_split_Q ▸ hW_van_scaled)
    have hHge1 : (1 : ℝ) ≤ (polyHeight P : ℝ) := by exact_mod_cast polyHeight_pos_of_ne_zero hP
    have hTR : (T : ℝ) = ∏ i : Fin (m + 2), (2 : ℝ) ^ (d i) := by
      dsimp only [T]; push_cast; rfl
    have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by
      rw [hTR]
      exact Finset.one_le_prod fun i _ => one_le_pow₀ (by norm_num)
    have hHTge1 : (1 : ℝ) ≤ (polyHeight P : ℝ) * (T : ℝ) := one_le_mul_of_one_le_of_one_le hHge1 hTge1
    by_cases hcase : η' ≤ θ₁
    · -- Contradict IH on U₀
      apply hIH U₀ (fun j => r * d j.castSucc) (fun j => p j.castSucc) (fun j => q j.castSucc)
        hU₀ne hU₀_deg
        (fun j => Nat.mul_pos (by omega) (by have := hd j.castSucc; omega))
        (fun j => hq j.castSucc)
        (fun j => hcop j.castSucc)
      · intro j
        have hj := hrat j.castSucc
        have hsucc : (j.castSucc).succ = j.succ.castSucc := rfl
        rw [hsucc] at hj
        push_cast
        have h1 : (d j.succ.castSucc : ℝ) ≤ γ' * (d j.castSucc.castSucc : ℝ) :=
          hj.trans (mul_le_mul_of_nonneg_right hγ_leγ' (Nat.cast_nonneg _))
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      · intro j
        have hprodU : (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc)) ≤ (T : ℝ) ^ r := by
          have h1 : (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc)) =
              (∏ i : Fin (m + 1), (2 : ℝ) ^ (d i.castSucc)) ^ r := by
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => by rw [mul_comm, pow_mul]
          have hsub : (∏ i : Fin (m + 1), (2 : ℝ) ^ (d i.castSucc)) ≤ (T : ℝ) := by
            rw [hTR]
            conv_rhs => rw [Fin.prod_univ_castSucc]
            exact le_mul_of_one_le_right
              (Finset.prod_nonneg fun i _ => pow_nonneg (by norm_num) _)
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          rw [h1]
          exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => pow_nonneg (by norm_num) _) hsub r
        have hU_htR : (polyHeight U₀ : ℝ) ≤ ((polyHeight P : ℝ) * (T : ℝ) ^ 3) ^ r := by
          have h1 : polyHeight U₀ ≤ (polyHeight P * T ^ 3) ^ r := hU₀_ht.trans hW_ht
          exact_mod_cast h1
        have hbase : (polyHeight U₀ : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc)) ≤
            (((polyHeight P : ℝ) * (T : ℝ)) ^ 4) ^ r := by
          calc (polyHeight U₀ : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc))
              ≤ ((polyHeight P : ℝ) * (T : ℝ) ^ 3) ^ r * (T : ℝ) ^ r :=
                mul_le_mul hU_htR hprodU (Finset.prod_nonneg fun _ _ => pow_nonneg (by norm_num) _)
                  (pow_nonneg (by positivity) _)
            _ = ((polyHeight P : ℝ) * (T : ℝ) ^ 4) ^ r := by rw [← mul_pow]; congr 1; ring
            _ ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ 4) ^ r := by
                gcongr
                have hP4 : (polyHeight P : ℝ) ≤ (polyHeight P : ℝ) ^ 4 :=
                  le_self_pow₀ hHge1 (by omega)
                calc (polyHeight P : ℝ) * (T : ℝ) ^ 4
                    ≤ (polyHeight P : ℝ) ^ 4 * (T : ℝ) ^ 4 :=
                      mul_le_mul_of_nonneg_right hP4 (pow_nonneg (by linarith) _)
                  _ = ((polyHeight P : ℝ) * (T : ℝ)) ^ 4 := (mul_pow _ _ _).symm
        calc ((polyHeight U₀ : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc))) ^ B'
            ≤ ((((polyHeight P : ℝ) * (T : ℝ)) ^ 4) ^ r) ^ B' := by gcongr
          _ = (((polyHeight P : ℝ) * (T : ℝ)) ^ (4 * B')) ^ r := by
              rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r := by
              gcongr
              exact le_max_left (4 * B') (3 * K)
          _ < ((q j.castSucc : ℝ) ^ (d j.castSucc)) ^ r := by
              gcongr
              simpa [← hTR] using hdom j.castSucc
          _ = (q j.castSucc : ℝ) ^ (r * d j.castSucc) := by rw [← pow_mul, mul_comm]
      · exact vanishesBelow_of_le hU₀_van hcase
    · -- Contradict Base Case on V₀
      have hθ₂ : η' ≤ θ₂ := by dsimp only [η'] at *; linarith
      have h1 : q (Fin.last (m + 1)) ^ ⌈η' * ((r * dm : ℕ) : ℝ)⌉₊ ≤ polyHeight V₀ :=
        roth_lemma_one_bound hV₀ne hV₀_deg (Nat.mul_pos (by omega) hdm_pos)
          (hq (Fin.last (m + 1))) (hcop (Fin.last (m + 1))) hη'_pos
          (vanishesBelow_of_le hV₀_van hθ₂)
      have hK_ge : 1 ≤ η' * (K : ℝ) := by
        have hceil : 1 / η' ≤ (⌈1 / η'⌉₊ : ℝ) := Nat.le_ceil (1 / η')
        have hle : (⌈1 / η'⌉₊ : ℝ) ≤ (K : ℝ) := by
          dsimp only [K]; push_cast; linarith
        have := (div_le_iff₀ hη'_pos).mp (hceil.trans hle)
        linarith
      set k := ⌈η' * ((r * dm : ℕ) : ℝ)⌉₊
      have hrdk : r * dm ≤ K * k := by
        have hk : η' * ((r * dm : ℕ) : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
        have hR : ((r * dm : ℕ) : ℝ) ≤ (K : ℝ) * (k : ℝ) := by
          calc ((r * dm : ℕ) : ℝ) = 1 * ((r * dm : ℕ) : ℝ) := (one_mul _).symm
            _ ≤ (η' * (K : ℝ)) * ((r * dm : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hK_ge (Nat.cast_nonneg _)
            _ = (K : ℝ) * (η' * ((r * dm : ℕ) : ℝ)) := by ring
            _ ≤ (K : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
        exact_mod_cast hR
      have hqm_ge1 : (1 : ℝ) ≤ (q (Fin.last (m + 1)) : ℝ) := by
        exact_mod_cast hq (Fin.last (m + 1))
      have hV_htR : (polyHeight V₀ : ℝ) ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ 3) ^ r := by
        have h1' : (polyHeight V₀ : ℝ) ≤ ((polyHeight P : ℝ) * (T : ℝ) ^ 3) ^ r := by
          exact_mod_cast hV₀_ht.trans hW_ht
        refine h1'.trans ?_
        gcongr
        have hP3 : (polyHeight P : ℝ) ≤ (polyHeight P : ℝ) ^ 3 :=
          le_self_pow₀ hHge1 (by omega)
        calc (polyHeight P : ℝ) * (T : ℝ) ^ 3
            ≤ (polyHeight P : ℝ) ^ 3 * (T : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hP3 (pow_nonneg (by linarith) _)
          _ = ((polyHeight P : ℝ) * (T : ℝ)) ^ 3 := (mul_pow _ _ _).symm
      have hupper : (q (Fin.last (m + 1)) : ℝ) ^ (r * dm) ≤
          (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r := by
        calc (q (Fin.last (m + 1)) : ℝ) ^ (r * dm)
            ≤ (q (Fin.last (m + 1)) : ℝ) ^ (K * k) := pow_le_pow_right₀ hqm_ge1 hrdk
          _ = ((q (Fin.last (m + 1)) : ℝ) ^ k) ^ K := by rw [mul_comm, pow_mul]
          _ ≤ (polyHeight V₀ : ℝ) ^ K := by gcongr; exact_mod_cast h1
          _ ≤ ((((polyHeight P : ℝ) * (T : ℝ)) ^ 3) ^ r) ^ K := by gcongr
          _ = (((polyHeight P : ℝ) * (T : ℝ)) ^ (3 * K)) ^ r := by
              rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r := by
              gcongr
              exact le_max_right (4 * B') (3 * K)
      have hlower : (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r <
          (q (Fin.last (m + 1)) : ℝ) ^ (r * dm) := by
        calc (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r
            < ((q (Fin.last (m + 1)) : ℝ) ^ dm) ^ r := by
              gcongr
              simpa [← hTR, dm] using hdom (Fin.last (m + 1))
          _ = (q (Fin.last (m + 1)) : ℝ) ^ (r * dm) := by rw [← pow_mul, mul_comm]
      exact not_lt_of_ge hupper hlower

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H2.lean#L2610-L2645 (via LTS Wiki)
lemma translate {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (p : Fin m → ℚ)
    (d : Fin m → ℕ) (hd : DegLe P d) (e : Fin m →₀ ℕ) :
    coeff e (aeval (fun i => X i + C (p i)) P) =
    eval p (divDeriv e (MvPolynomial.map (Int.castRingHom ℚ) P)) := by
  classical
  let Q := MvPolynomial.map (Int.castRingHom ℚ) P
  let D := fun i => d i + e i
  let Xp := fun i => (X i + C (p i) : MvPolynomial (Fin m) ℚ)
  let c : ℚ →+* MvPolynomial (Fin m) ℚ := C
  have hD : DegLe Q D := fun b hb j =>
    le_trans (degLe_map (Int.castRingHom ℚ) hd b hb j) (Nat.le_add_right _ _)
  have heq : aeval Xp P = eval Xp (MvPolynomial.map c Q) := by
    rw [eval_map]
    unfold Q
    rw [eval₂_map]
    have eq : c.comp (Int.castRingHom ℚ) = algebraMap ℤ (MvPolynomial (Fin m) ℚ) :=
      Subsingleton.elim _ _
    rw [eq]
    rfl
  change coeff e (aeval Xp P) = _
  rw [heq, eval_eq_taylor_divDeriv _ D (degLe_map c hD) Xp (c ∘ p), coeff_sum]
  let E := Finsupp.equivFunOnFinite (α := Fin m) (M := ℕ)
  have term (a : Fin m → ℕ) :
      eval (c ∘ p) (divDeriv (E.symm a) (MvPolynomial.map c Q)) *
        (∏ j, (Xp j - (c ∘ p) j)^a j) =
      monomial (E.symm a) (eval p (divDeriv (E.symm a) Q)) := by
    rw [← divDeriv_map, eval_map, ← eval₂_comp, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Xp, c, E]
  rw [sum_eq_single (E e)]
  · rw [term, Equiv.symm_apply_apply, coeff_monomial, if_pos rfl]
  · intro a _ ha
    rw [term, coeff_monomial, if_neg]
    exact fun h => ha ((E.symm_apply_eq).mp h)
  · intro h
    exact (h (Fintype.mem_piFinset.mpr fun j => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_add_left _ _)))).elim

theorem point :
  ∀ m : ℕ, 0 < m → ∃ B : ℕ, 0 < B ∧
    ∀ (P : MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ) (p : Fin m → ℚ),
      P ≠ 0 → (∀ i, 0 < d i) → (∀ i j, i < j → B*d j ≤ d i) →
      (∀ e ∈ P.support, (∀ i, e i ≤ d i) ∧ (P.coeff e).natAbs ≤ 2^(20*∑ i, d i)) →
      (∀ i, 2^(B*∑ j, d j) < (p i).den ^ d i) →
      ∃ e ∈ (aeval (fun i => X i + C (p i)) P).support,
        (∑ i, (e i:ℝ) / (d i:ℝ)) < 1/100000 := by
  rintro (_|m) hm
  · omega
  obtain ⟨γ,B,hg,_,hB,r⟩ := roth_lemma m (1/100000) (by norm_num)
  let N := ⌈1/γ⌉₊+21*B
  refine ⟨N, by unfold N; omega, ?_⟩
  intro P d p hp hd hgap hh hsize
  have deg : DegLe P d := fun e he => (hh e he).1
  have rat (j : Fin m) : (d j.succ:ℝ) ≤ γ * (d j.castSucc:ℝ) := by
    have h : 1/γ ≤ (N:ℝ) := (Nat.le_ceil _).trans (by unfold N; push_cast; simp)
    have e : (N:ℝ)*d j.succ ≤ d j.castSucc := by
      exact_mod_cast hgap j.castSucc j.succ Fin.castSucc_lt_succ
    calc
      _ ≤ ((N:ℝ)*γ)*d j.succ := le_mul_of_one_le_left (by positivity) ((div_le_iff₀ hg).mp h)
      _ = γ*((N:ℝ)*d j.succ) := by ring
      _ ≤ _ := by gcongr
  have ht : polyHeight P ≤ 2^(20*∑ i, d i) :=
    Finset.sup_le_iff.mpr fun e he => (hh e he).2
  have dom (j : Fin (m+1)) :
      ((polyHeight P:ℝ) * ∏ i, (2:ℝ)^(d i))^B < ((p j).den:ℝ)^d j := by
    have claim : (polyHeight P * ∏ i, 2^(d i))^B < (p j).den^d j := by
      calc
        _ ≤ (2^(20*∑ i, d i) * 2^(∑ i, d i))^B := by rw [prod_pow_eq_pow_sum]; gcongr
        _ = 2^((21*B)*(∑ i, d i)) := by rw [← pow_add, ← pow_mul]; congr 1; ring
        _ ≤ 2^(N*(∑ i, d i)) := by
          apply Nat.pow_le_pow_right (by decide)
          exact Nat.mul_le_mul_right _ (by unfold N; omega)
        _ < _ := hsize j
    exact_mod_cast claim
  have no := r P d (fun i => (p i).num) (fun i => (p i).den) hp deg hd
    (fun i => (p i).den_pos) (fun i => (p i).isCoprime_num_den) rat dom
  apply by_contra
  intro bad
  apply no
  simp only [Rat.num_div_den]
  intro e he
  rw [← translate P p d deg e]
  exact notMem_support_iff.mp (fun h => bad ⟨e,h,he⟩)

end RothPart2
namespace RothPart1
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L17-L87 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem siegel_lemma {M N : ℕ} (L : Fin M → Fin N → ℤ) (A B : ℕ)
    (hA : ∀ i j, (L i j).natAbs ≤ A)
    (hcard : (2 * N * A * B + 1) ^ M < (B + 1) ^ N) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ B) ∧
      ∀ i : Fin M, ∑ j : Fin N, L i j * x j = 0 := by
  classical
  -- Map `y : Fin N → Fin (B + 1)` to `Fin M → Fin (2 * N * A * B + 1)` by shifting by `N * A * B`.
  let S := N * A * B
  have hsum_bound : ∀ (y : Fin N → Fin (B + 1)) (i : Fin M),
      0 ≤ (∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ) ∧
      (∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ) < (2 * S + 1 : ℤ) := by
    intro y i
    have habs : (∑ j : Fin N, L i j * (y j : ℤ)).natAbs ≤ S := by
      calc (∑ j : Fin N, L i j * (y j : ℤ)).natAbs
          ≤ ∑ j : Fin N, (L i j * (y j : ℤ)).natAbs := by
            have := Finset.abs_sum_le_sum_abs (f := fun j : Fin N => L i j * (y j : ℤ)) Finset.univ
            exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using this)
        _ = ∑ j : Fin N, (L i j).natAbs * (y j : ℕ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ ∑ _j : Fin N, A * B := by
            refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hA i j) (Nat.lt_succ_iff.mp (y j).isLt)
        _ = N * (A * B) := by simp
        _ = S := by simp [S, mul_assoc]
    have hle1 : -(S : ℤ) ≤ ∑ j : Fin N, L i j * (y j : ℤ) := by
      have := neg_abs_le (∑ j : Fin N, L i j * (y j : ℤ))
      have h1 : |∑ j : Fin N, L i j * (y j : ℤ)| ≤ (S : ℤ) := by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr habs
      linarith
    have hle2 : ∑ j : Fin N, L i j * (y j : ℤ) ≤ (S : ℤ) := by
      have := le_abs_self (∑ j : Fin N, L i j * (y j : ℤ))
      have h1 : |∑ j : Fin N, L i j * (y j : ℤ)| ≤ (S : ℤ) := by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr habs
      linarith
    omega
  let f : (Fin N → Fin (B + 1)) → (Fin M → Fin (2 * S + 1)) := fun y i =>
    ⟨((∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ)).toNat, by
      have hb := hsum_bound y i
      omega⟩
  have hlt : Fintype.card (Fin M → Fin (2 * S + 1)) < Fintype.card (Fin N → Fin (B + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have h2S : 2 * S + 1 = 2 * N * A * B + 1 := by simp [S, mul_assoc]
    rw [h2S]
    exact hcard
  obtain ⟨y₁, y₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hne
    funext j
    have hj := hall j
    exact Fin.ext (by omega)
  · intro j
    dsimp only
    have h1 := (y₁ j).isLt
    have h2 := (y₂ j).isLt
    omega
  · intro i
    have hi : (f y₁ i).val = (f y₂ i).val := congrArg Fin.val (congrFun hfeq i)
    dsimp only [f] at hi
    have hb1 := hsum_bound y₁ i
    have hb2 := hsum_bound y₂ i
    have hsum_eq : ∑ j : Fin N, L i j * (y₁ j : ℤ) = ∑ j : Fin N, L i j * (y₂ j : ℤ) := by
      omega
    calc ∑ j : Fin N, L i j * ((y₁ j : ℤ) - (y₂ j : ℤ))
        = ∑ j : Fin N, (L i j * (y₁ j : ℤ) - L i j * (y₂ j : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin N, L i j * (y₁ j : ℤ)) - ∑ j : Fin N, L i j * (y₂ j : ℤ) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hsum_eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L90-L108 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem siegel_lemma_half {M N : ℕ} (L : Fin M → Fin N → ℤ) (A : ℕ)
    (hN : 0 < N) (hMN : 2 * M ≤ N) (hA : ∀ i j, (L i j).natAbs ≤ A) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ 2 * N * A + 1) ∧
      ∀ i : Fin M, ∑ j : Fin N, L i j * x j = 0 := by
  let B := 2 * N * A + 1
  apply siegel_lemma L A B hA
  have hB1 : 1 ≤ B := by omega
  have h1 : 2 * N * A * B + 1 ≤ B * B := by
    dsimp [B]
    nlinarith
  have h2 : (2 * N * A * B + 1) ^ M ≤ B ^ (2 * M) := by
    calc (2 * N * A * B + 1) ^ M
        ≤ (B * B) ^ M := Nat.pow_le_pow_left h1 M
      _ = (B ^ 2) ^ M := by rw [sq]
      _ = B ^ (2 * M) := by rw [← pow_mul]
  have h3 : B ^ (2 * M) ≤ B ^ N := Nat.pow_le_pow_right hB1 hMN
  have h4 : B ^ N < (B + 1) ^ N := Nat.pow_lt_pow_left (Nat.lt_succ_self B) (by omega)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L111-L127 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma sum_centered_range (d : ℕ) (hd : 0 < d) :
    ∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2) = 0 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsym : ∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2) =
      ∑ k ∈ Finset.range (d + 1), (((d - k : ℕ) : ℝ) / (d : ℝ) - 1 / 2) := by
    symm
    exact Finset.sum_range_reflect (fun k => (k : ℝ) / (d : ℝ) - 1 / 2) (d + 1)
  have hadd : (∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2)) +
      (∑ k ∈ Finset.range (d + 1), (((d - k : ℕ) : ℝ) / (d : ℝ) - 1 / 2)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_sub hkd]
    field_simp [hdR]
    ring
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L130-L143 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma sum_sq_centered_range (d : ℕ) (hd : 0 < d) :
    ∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2) ^ 2 ≤
      (1 / 4 : ℝ) * ((d + 1 : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc ∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2) ^ 2
      ≤ ∑ _k ∈ Finset.range (d + 1), (1 / 4 : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkd : (k : ℝ) ≤ d := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        have h0 : (0 : ℝ) ≤ (k : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg k) hdR.le
        have h1 : (k : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdR).mpr hkd
        nlinarith
    _ = (1 / 4 : ℝ) * ((d + 1 : ℕ) : ℝ) := by
        simp [mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L146-L161 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma sum_piFinset_single {m : ℕ} (s : Fin m → Finset ℕ) (i : Fin m) (f : ℕ → ℝ) :
    ∑ α ∈ Fintype.piFinset s, f (α i) =
      (∑ k ∈ s i, f k) * (∏ j ∈ Finset.univ.erase i, ((s j).card : ℝ)) := by
  classical
  have h1 : ∑ α ∈ Fintype.piFinset s, f (α i) =
      ∑ α ∈ Fintype.piFinset s, ∏ j : Fin m, (if j = i then f (α j) else 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
  rw [h1, ← Finset.prod_univ_sum (t := s) (f := fun j k => if j = i then f k else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L164-L195 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
lemma sum_piFinset_pair {m : ℕ} (s : Fin m → Finset ℕ) {i l : Fin m} (hil : i ≠ l)
    (f g : ℕ → ℝ) :
    ∑ α ∈ Fintype.piFinset s, f (α i) * g (α l) =
      (∑ k ∈ s i, f k) * (∑ k ∈ s l, g k) *
        (∏ j ∈ (Finset.univ.erase i).erase l, ((s j).card : ℝ)) := by
  classical
  have h1 : ∑ α ∈ Fintype.piFinset s, f (α i) * g (α l) =
      ∑ α ∈ Fintype.piFinset s,
        ∏ j : Fin m, (if j = i then f (α j) else if j = l then g (α j) else 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩)]
    have hrest : ∏ j ∈ (Finset.univ.erase i).erase l,
        (if j = i then f (α j) else if j = l then g (α j) else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hji, hjl]
    simp [hil.symm, hrest]
  rw [h1, ← Finset.prod_univ_sum (t := s) (f := fun j k => if j = i then f k else if j = l then g k else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩)]
  rw [mul_assoc]
  congr 1
  · simp
  · congr 1
    · simp [hil.symm]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hji, hjl]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L198-L271 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem chebyshev_grid_tail {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 0 < d j)
    {δ : ℝ} (hδ : 0 < δ) :
    let Box := Fintype.piFinset (fun j : Fin m => Finset.range (d j + 1))
    let Low := Box.filter (fun α => ∑ j : Fin m, (α j : ℝ) / (d j : ℝ) ≤ (1 / 2 - δ) * (m : ℝ))
    (Low.card : ℝ) * (4 * δ ^ 2 * (m : ℝ)) ≤ (Box.card : ℝ) := by
  classical
  intro Box Low
  let s : Fin m → Finset ℕ := fun j => Finset.range (d j + 1)
  let c : Fin m → ℕ → ℝ := fun j k => (k : ℝ) / (d j : ℝ) - 1 / 2
  have hBox_card : (Box.card : ℝ) = ∏ j : Fin m, ((s j).card : ℝ) := by
    simp only [Box, s, Fintype.card_piFinset, Nat.cast_prod]
  -- Second moment of `∑ j, c j (α j)` over `Box`:
  have hvar : ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2 ≤ (m : ℝ) / 4 * (Box.card : ℝ) := by
    have hexpand : ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2 =
        ∑ i : Fin m, ∑ l : Fin m, ∑ α ∈ Box, c i (α i) * c l (α l) := by
      calc ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2
          = ∑ α ∈ Box, ∑ i : Fin m, ∑ l : Fin m, c i (α i) * c l (α l) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [sq, Finset.sum_mul_sum]
        _ = ∑ i : Fin m, ∑ α ∈ Box, ∑ l : Fin m, c i (α i) * c l (α l) := Finset.sum_comm
        _ = ∑ i : Fin m, ∑ l : Fin m, ∑ α ∈ Box, c i (α i) * c l (α l) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hexpand]
    have hoff : ∀ i l : Fin m, i ≠ l → ∑ α ∈ Box, c i (α i) * c l (α l) = 0 := by
      intro i l hil
      change ∑ α ∈ Fintype.piFinset s, c i (α i) * c l (α l) = 0
      rw [sum_piFinset_pair s hil]
      have h0 : ∑ k ∈ s i, c i k = 0 := sum_centered_range (d i) (hd i)
      simp [h0]
    have hdiag : ∀ i : Fin m, ∑ α ∈ Box, c i (α i) * c i (α i) ≤ (1 / 4 : ℝ) * (Box.card : ℝ) := by
      intro i
      change ∑ α ∈ Fintype.piFinset s, (c i (α i)) * (c i (α i)) ≤ _
      have hsq : ∑ α ∈ Fintype.piFinset s, c i (α i) * c i (α i) =
          (∑ k ∈ s i, (c i k) ^ 2) * (∏ j ∈ Finset.univ.erase i, ((s j).card : ℝ)) := by
        simpa only [sq] using sum_piFinset_single s i (fun k => c i k * c i k)
      rw [hsq, hBox_card, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      simpa only [s, c, Finset.card_range] using sum_sq_centered_range (d i) (hd i)
    calc ∑ i : Fin m, ∑ l : Fin m, ∑ α ∈ Box, c i (α i) * c l (α l)
        = ∑ i : Fin m, ∑ α ∈ Box, c i (α i) * c i (α i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · intro l _ hli; exact hoff i l hli.symm
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ ≤ ∑ _i : Fin m, (1 / 4 : ℝ) * (Box.card : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
      _ = (m : ℝ) / 4 * (Box.card : ℝ) := by simp; ring
  -- Markov inequality on `Low`:
  have hmarkov : (Low.card : ℝ) * (δ * (m : ℝ)) ^ 2 ≤ ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2 := by
    calc (Low.card : ℝ) * (δ * (m : ℝ)) ^ 2
        = ∑ _α ∈ Low, (δ * (m : ℝ)) ^ 2 := by simp
      _ ≤ ∑ α ∈ Low, (∑ j : Fin m, c j (α j)) ^ 2 := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hle : ∑ j : Fin m, (α j : ℝ) / (d j : ℝ) ≤ (1 / 2 - δ) * (m : ℝ) :=
            (Finset.mem_filter.mp hα).2
          have hsumc : ∑ j : Fin m, c j (α j) =
              (∑ j : Fin m, (α j : ℝ) / (d j : ℝ)) - (m : ℝ) / 2 := by
            simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
          have hneg : ∑ j : Fin m, c j (α j) ≤ -(δ * (m : ℝ)) := by linarith
          have hnonneg : 0 ≤ δ * (m : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg m)
          nlinarith
      _ ≤ ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hcomb : (Low.card : ℝ) * (δ * (m : ℝ)) ^ 2 ≤ (m : ℝ) / 4 * (Box.card : ℝ) :=
      hmarkov.trans hvar
    have hmul : (Low.card : ℝ) * (4 * δ ^ 2 * (m : ℝ)) * (m : ℝ) ≤ (Box.card : ℝ) * (m : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hmR

end RothPart1

namespace RothPart3
open RothPart1 RothPart2 Finset
noncomputable def mass (f : Polynomial ℤ) := 1 + ∑ k ∈ range (f.natDegree + 1), (f.coeff k).natAbs

lemma coeff_mass (f : Polynomial ℤ) :
    (∑ i : Fin f.natDegree, (f.coeff i.val).natAbs) + f.leadingCoeff.natAbs ≤ mass f := by
  unfold mass
  rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range, Polynomial.leadingCoeff]
  omega

lemma height_absorb {N H S : ℕ} (hn : N ≤ 2^S) (hh : 1 ≤ H) (hs : 1 ≤ S) :
    2 * N * (2^S * H^S) + 1 ≤ (12*H)^S := by
  have e : 0 < 2^S * (2^S * H^S) := by positivity
  calc
    _ ≤ 3 * (2^S * (2^S * H^S)) := by nlinarith [Nat.mul_le_mul_right (2^S * H^S) hn]
    _ ≤ 3^S * (2^S * (2^S * H^S)) := Nat.mul_le_mul_right _ (le_self_pow₀ (by decide) (by omega))
    _ = _ := by rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L794-L816 (via LTS Wiki)
lemma small_kernel {α β : Type} [Fintype α] [Fintype β] (L : α → β → ℤ) (A : ℕ)
    (hn : 0 < Fintype.card β) (hm : 2*Fintype.card α ≤ Fintype.card β)
    (h : ∀ i j, (L i j).natAbs ≤ A) :
    ∃ x : β → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ 2 * Fintype.card β * A + 1) ∧
      ∀ i, ∑ j, L i j * x j = 0 := by
  let u := Fintype.equivFin α
  let v := Fintype.equivFin β
  obtain ⟨z,⟨j,hj⟩,hz,he⟩ := siegel_lemma_half (fun i j => L (u.symm i) (v.symm j))
    A hn hm (fun i j => h _ _)
  refine ⟨fun b => z (v b),⟨v.symm j,by simpa⟩,fun j => hz _,?_⟩
  intro i
  have e := he (u i)
  rw [← Equiv.sum_comp v] at e
  simpa only [Equiv.symm_apply_apply] using e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L2493-L2550 (via LTS Wiki)
lemma scaled_powers {f : Polynomial ℤ} {x : ℝ} (hd : 2 ≤ f.natDegree) (hx : Polynomial.aeval x f = 0)
    (S : ℕ) : ∀ s ≤ S, ∃ u : Fin f.natDegree → ℤ,
      (∀ k, (u k).natAbs ≤ mass f ^ S) ∧
        (f.leadingCoeff:ℝ)^S * x^s = ∑ k, (u k:ℝ) * x^k.val := by
  have hrec : (f.leadingCoeff:ℝ) * x^f.natDegree =
      -∑ i : Fin f.natDegree, (f.coeff i.val : ℝ) * x^i.val := by
    rw [Polynomial.aeval_eq_sum_range, sum_range_succ, sum_range] at hx
    simp only [zsmul_eq_mul] at hx
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hx)
  have hsmall (S s : ℕ) (h : s < f.natDegree) : ∃ u : Fin f.natDegree → ℤ,
      (∀ k, (u k).natAbs ≤ mass f ^ S) ∧
        (f.leadingCoeff:ℝ)^S * x^s = ∑ k, (u k:ℝ) * x^k.val := by
    let i : Fin f.natDegree := ⟨s,h⟩
    refine ⟨fun k => if k = i then f.leadingCoeff^S else 0,?_,?_⟩
    · intro k
      dsimp only
      split
      · rw [Int.natAbs_pow]
        exact Nat.pow_le_pow_left ((Nat.le_add_left _ _).trans (coeff_mass f)) _
      · simp
    · rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [i]
      · intro k _ hki; simp [hki]
  induction S with
  | zero =>
    intro s hs
    exact hsmall _ _ (by omega)
  | succ S ih =>
    intro s hs
    by_cases h : s < f.natDegree
    · exact hsmall _ _ h
    have he (i : Fin f.natDegree) := ih (s - f.natDegree + i.val) (by omega)
    choose u hu eu using he
    refine ⟨fun k => -∑ i, f.coeff i.val * u i k,?_,?_⟩
    · intro k
      rw [Int.natAbs_neg,pow_succ']
      refine (Int.natAbs_sum_le _ _).trans ?_
      have hm : (∑ i : Fin f.natDegree, (f.coeff i.val).natAbs) ≤ mass f :=
        (Nat.le_add_right _ _).trans (coeff_mass f)
      refine le_trans ?_ (Nat.mul_le_mul_right _ hm)
      rw [sum_mul]
      exact sum_le_sum fun i _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hu i k)
    · calc
        _ = (f.leadingCoeff:ℝ)^S * x^(s - f.natDegree) *
              ((f.leadingCoeff:ℝ) * x^f.natDegree) := by
          rw [pow_succ]
          conv_lhs => rhs; rw [← Nat.sub_add_cancel (le_of_not_gt h), pow_add]
          ring
        _ = -∑ i : Fin f.natDegree, (f.coeff i.val:ℝ) *
              ((f.leadingCoeff:ℝ)^S * x^(s - f.natDegree + i.val)) := by
          rw [hrec, mul_neg, mul_sum]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [pow_add];ring
        _ = _ := by
          simp_rw [eu, mul_sum, Int.cast_neg, Int.cast_sum, Int.cast_mul, neg_mul, sum_mul]
          rw [sum_neg_distrib, sum_comm]
          simp only [mul_assoc]

lemma monomial_equations {f : Polynomial ℤ} {x : ℝ} (hd : 2 ≤ f.natDegree)
    (hx : Polynomial.aeval x f = 0) {m S : ℕ}
    (α β : Fin m →₀ ℕ) (hb : ∑ j, β j ≤ S) :
    ∃ u : Fin f.natDegree → ℤ, (∀ k, (u k).natAbs ≤ 2^S * mass f ^ S) ∧
    ∀ a : ℤ, (f.leadingCoeff:ℝ)^S *
      MvPolynomial.eval (fun _ => x) (divDeriv α (MvPolynomial.map (Int.castRingHom ℝ)
        (MvPolynomial.monomial β a))) = ∑ k, ((u k * a : ℤ):ℝ) * x^k.val := by
  by_cases h : α ≤ β
  · have he : ∑ j, (β - α) j ≤ S := (sum_le_sum (s:=univ) (fun j _ =>
        (show (β-α) j ≤ β j by rw [Finsupp.tsub_apply]; omega))).trans hb
    obtain ⟨u,hu,eu⟩ := scaled_powers hd hx S _ he
    let c := ∏ j, (β j).choose (α j)
    have hc : c ≤ 2^S := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
      rw [← prod_pow_eq_pow_sum]
      exact prod_le_prod' fun j _ => Nat.choose_le_two_pow _ _
    refine ⟨fun k => c * u k, fun k => ?_, fun a => ?_⟩
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul hc (hu k)
    rw [MvPolynomial.map_monomial, divDeriv_monomial, if_pos h, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (by simp), prod_pow_eq_pow_sum, ← Nat.cast_prod]
    change _ * ((c:ℝ)* (a:ℝ) * _) = _
    rw [mul_left_comm,eu,mul_sum]
    apply sum_congr rfl
    intro k _
    push_cast
    ring
  · refine ⟨fun _ => 0, fun _ => by simp, fun a => ?_⟩
    rw [MvPolynomial.map_monomial, divDeriv_monomial, if_neg h]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L2615-L2704 (via LTS Wiki)
set_option maxHeartbeats 1500000 in
lemma exists_aux_poly {f : Polynomial ℤ} {x : ℝ} (hf : f ≠ 0) (hd : 2 ≤ f.natDegree)
    (hx : Polynomial.aeval x f = 0) (d : Fin (2048 * f.natDegree) → ℕ)
    (hd1 : ∀ j, 1 ≤ d j) :
    ∃ P : MvPolynomial (Fin (2048 * f.natDegree)) ℤ, P ≠ 0 ∧ DegLe P d ∧
      polyHeight P ≤ (12 * mass f) ^ (∑ j, d j) ∧
      VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => x) d
        ((1/2 - 1/64 : ℝ) * ((2048 * f.natDegree : ℕ) : ℝ)) := by
  classical
  let m := 2048 * f.natDegree
  let S := ∑ j, d j
  let Box := Fintype.piFinset (fun j : Fin m => Finset.range (d j + 1))
  let Low := Box.filter (fun α => ∑ j : Fin m, (α j : ℝ) / (d j : ℝ) ≤
    (1 / 2 - 1/64) * (m : ℝ))
  have hcard : 2 * Fintype.card (↥Low × Fin f.natDegree) ≤ Fintype.card ↥Box := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
    have h : (Low.card : ℝ) * (4 * (1/64:ℝ) ^ 2 * (m : ℝ)) ≤ (Box.card : ℝ) :=
      chebyshev_grid_tail d hd1 (by norm_num)
    have he : 4 * (1/64:ℝ) ^ 2 * (m : ℝ) = 2 * f.natDegree := by
      dsimp [m]; push_cast; ring
    rw [he,mul_left_comm] at h
    exact_mod_cast h
  have hsize : Fintype.card ↥Box ≤ 2 ^ S := by
    rw [Fintype.card_coe]
    simp only [Box,Fintype.card_piFinset,card_range]
    rw [show S = ∑ j, d j from rfl, ← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun j _ => Nat.lt_two_pow_self
  have hpos : 0 < Fintype.card ↥Box := by
    simp only [Fintype.card_coe,Box,Fintype.card_piFinset,card_range]
    exact prod_pos fun _ _ => Nat.succ_pos _
  have hS : 1 ≤ S := by
    let j : Fin m := ⟨0,by unfold m;omega⟩
    exact (hd1 j).trans (single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ j))
  let t := fun b : ↥Box => (Finsupp.equivFunOnFinite.symm b.val : Fin m →₀ ℕ)
  have ht (b : ↥Box) (j : Fin m) : t b j ≤ d j :=
    Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp b.property j))
  have tinj : Function.Injective t := fun _ _ he =>
    Subtype.ext (Finsupp.equivFunOnFinite.symm.injective he)
  have he (a : ↥Low) (b : ↥Box) :=
    monomial_equations hd hx (Finsupp.equivFunOnFinite.symm a.val) (t b)
      (show ∑ j, t b j ≤ S from sum_le_sum fun j _ => ht b j)
  choose u hu eu using he
  obtain ⟨v,⟨b₀,hb₀⟩,hv,hl⟩ := small_kernel
    (fun a : ↥Low × Fin f.natDegree => fun b : ↥Box => u a.1 b a.2)
    (2^S * mass f ^ S) hpos hcard (fun a b => hu _ b _)
  let P := ∑ b : ↥Box, MvPolynomial.monomial (t b) (v b)
  have hcf (γ : Fin m →₀ ℕ) :
      MvPolynomial.coeff γ P = ∑ b : ↥Box, if t b = γ then v b else 0 := by
    simp only [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  have hcb (b : ↥Box) : MvPolynomial.coeff (t b) P = v b := by
    rw [hcf,sum_eq_single_of_mem b (mem_univ _), if_pos rfl]
    exact fun b' _ hn => if_neg (tinj.ne hn)
  have hmem (γ : Fin m →₀ ℕ) (hg : γ ∈ P.support) : ∃ b, t b = γ := by
    by_contra! hn
    exact MvPolynomial.mem_support_iff.mp hg ((hcf γ).trans
      (sum_eq_zero fun b _ => if_neg (hn b)))
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro hp
    exact hb₀ ((hcb b₀).symm.trans (by rw [hp,MvPolynomial.coeff_zero]))
  · intro γ hg
    obtain ⟨b,rfl⟩ := hmem γ hg
    exact ht b
  · unfold polyHeight
    refine Finset.sup_le_iff.mpr fun γ hg => ?_
    obtain ⟨b,rfl⟩ := hmem γ hg
    rw [hcb]
    exact (hv b).trans (height_absorb hsize (by unfold mass;omega) hS)
  · intro γ hg
    unfold P
    rw [map_sum, divDeriv_sum, map_sum]
    by_cases hb : (fun j => γ j) ∈ Box
    · let a : ↥Low := ⟨fun j => γ j, mem_filter.mpr ⟨hb,hg.le⟩⟩
      have hc : (f.leadingCoeff:ℝ)^S ≠ 0 :=
        pow_ne_zero _ (Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf))
      apply (mul_eq_zero.mp (show (f.leadingCoeff:ℝ)^S * _ = 0 from ?_)).resolve_left hc
      rw [mul_sum]
      have et : Finsupp.equivFunOnFinite.symm a.val = γ := by ext; rfl
      have hev := eu a
      rw [et] at hev
      refine (sum_congr rfl fun b _ => hev b (v b)).trans ?_
      rw [sum_comm]
      refine sum_eq_zero fun k _ => ?_
      rw [← sum_mul, ← Int.cast_sum, show ∑ b, u a b k * v b = 0 from hl (a,k), Int.cast_zero,
        zero_mul]
    · refine sum_eq_zero fun b _ => ?_
      have hh : ¬ γ ≤ t b := by
        intro e
        exact hb (Fintype.mem_piFinset.mpr fun j =>
          mem_range.mpr (Nat.lt_succ_of_le ((e j).trans (ht b j))))
      rw [MvPolynomial.map_monomial, divDeriv_monomial, if_neg hh, map_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L2708-L2718 (via LTS Wiki)
lemma exp_error {x : ℝ} {q : ℕ} (hq : 2 ≤ q) (h : |x|^4 * (q:ℝ)^9 < 1) :
    |x| ≤ Real.exp (-(9/4) * Real.log q) := by
  have hq' : (0:ℝ) < q := by positivity
  have he : Real.exp (-(9/4) * Real.log q)^4 * (q:ℝ)^9 = 1 := by
    rw [← Real.exp_nat_mul, show (q:ℝ)^9 = Real.exp ((9:ℕ) * Real.log q) by
      rw [Real.exp_nat_mul, Real.exp_log hq'], ← Real.exp_add]
    norm_num
    ring_nf
  by_contra! hh
  exact h.not_ge (he.ge.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le hh.le _) (by positivity)))

open MvPolynomial
private lemma boxsize {m : ℕ} {d : Fin m → ℕ} {P : MvPolynomial (Fin m) ℤ}
    (hp : DegLe P d) : P.support.card ≤ 2^(∑ j, d j) := by
  let s := Fintype.piFinset (fun j => range (d j + 1))
  have h : P.support.card ≤ s.card :=
    card_le_card_of_injOn (fun b j => b j) (fun b hb =>
      Fintype.mem_piFinset.mpr fun j => mem_range.mpr (Nat.lt_succ_of_le (hp b hb j)))
      (fun _ _ _ _ he => Finsupp.ext (congrFun he))
  refine h.trans ?_
  simp only [s, Fintype.card_piFinset, card_range, ← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun _ _ => Nat.lt_two_pow_self

private lemma eval_height {m : ℕ} {d : Fin m → ℕ} {P : MvPolynomial (Fin m) ℤ}
    (hp : DegLe P d) (x : ℝ) :
    |eval (fun _ => x) (MvPolynomial.map (Int.castRingHom ℝ) P)| ≤
      (2:ℝ)^(∑ j, d j) * ((polyHeight P:ℝ) * (1+|x|)^(∑ j, d j)) := by
  rw [eval_map, eval₂_eq']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have c : (P.support.card:ℝ) ≤ (2:ℝ)^(∑ j, d j) := by exact_mod_cast boxsize hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right c (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  rw [abs_mul, prod_pow_eq_pow_sum, abs_pow, Int.coe_castRingHom]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have t := coeff_natAbs_le_polyHeight P e
    change |(↑(coeff e P : ℤ):ℝ)| ≤ _
    exact_mod_cast (show |coeff e P| ≤ (polyHeight P:ℤ) by
      rw [← Int.natCast_natAbs]; exact_mod_cast t)
  · exact (pow_le_pow_left₀ (abs_nonneg x) (by linarith : |x| ≤ 1+|x|) _).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg x]) (sum_le_sum fun j _ => hp _ he j))

private lemma eval_denom {m : ℕ} (p : Fin m → ℤ) {q d : Fin m → ℕ}
    (hq : ∀ j, 2 ≤ q j) {P : MvPolynomial (Fin m) ℤ} (hp : DegLe P d) :
    ∃ z : ℤ, (z:ℝ) = (∏ j, (q j:ℝ)^d j) *
      eval (fun j => (p j:ℝ)/q j) (MvPolynomial.map (Int.castRingHom ℝ) P) := by
  refine ⟨∑ e ∈ P.support, coeff e P * ∏ j, (p j)^(e j) * (q j:ℤ)^(d j - e j), ?_⟩
  rw [eval_map, eval₂_eq', mul_sum, Int.cast_sum]
  refine sum_congr rfl fun e he => ?_
  rw [mul_left_comm, ← prod_mul_distrib, Int.cast_mul, Int.coe_castRingHom, Int.cast_prod]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have h : (q j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq j; omega)
  push_cast
  rw [pow_sub₀ _ h (hp _ he _), div_pow]
  ring

private lemma cast_eval {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (p : Fin m → ℤ) (q : Fin m → ℕ) :
    ((eval (fun j => (p j:ℚ)/q j) (MvPolynomial.map (Int.castRingHom ℚ) P) : ℚ) : ℝ) =
      eval (fun j => (p j:ℝ)/q j) (MvPolynomial.map (Int.castRingHom ℝ) P) := by
  rw [eval_map, eval₂_eq', eval_map, eval₂_eq']
  simp

private lemma tail_decay {m : ℕ} {p : Fin m → ℤ} {q d : Fin m → ℕ} {x L : ℝ}
    (hL : 0 < L) (hd : ∀ j, 1 ≤ d j) (hq : ∀ j, 2 ≤ q j)
    (ha : ∀ j, |x - (p j:ℝ)/q j|^4 * (q j:ℝ)^9 < 1)
    (hl : ∀ j, (256/257:ℝ)*L ≤ (d j:ℝ) * Real.log (q j))
    (b : Fin m → ℕ) (hb : (30/64:ℝ)*m ≤ ∑ j, (b j:ℝ)/d j) :
    |∏ j, ((p j:ℝ)/q j-x) ^ b j| ≤ Real.exp (-(270/257) * m * L) := by
  let t := fun j => (b j:ℝ) * (-(9/4) * Real.log (q j))
  rw [abs_prod]
  apply le_trans (b:=Real.exp (∑ j, t j))
  · rw [Real.exp_sum]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro j _
    rw [abs_pow, abs_sub_comm]
    unfold t
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (exp_error (hq j) (ha j)) _
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ j, (-(9/4:ℝ)*(256/257*L))*((b j:ℝ)/d j) := by
      refine sum_le_sum fun j _ => ?_
      have pos : (0:ℝ) < d j := Nat.cast_pos.mpr (hd _)
      unfold t
      rw [← mul_div_assoc, le_div_iff₀ pos]
      linarith only [mul_le_mul_of_nonneg_left (hl j) (Nat.cast_nonneg (b j) : (0:ℝ) ≤ b j)]
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonpos_left hb (by linarith : -(9/4:ℝ)*(256/257*L) ≤ 0)).trans_eq (by ring)

private lemma denom_bound {m : ℕ} {q d : Fin m → ℕ} {L : ℝ}
    (hq : ∀ j, 2 ≤ q j) (hu : ∀ j, (d j:ℝ)*Real.log (q j) ≤ L) :
    (∏ j, (q j:ℝ) ^ d j) ≤ Real.exp (m*L) := by
  apply le_trans (b:=Real.exp (∑ j, (d j:ℝ) * Real.log (q j)))
  · rw [Real.exp_sum]
    apply le_of_eq
    refine prod_congr rfl fun j _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (by have := hq j; omega))]
  · apply Real.exp_le_exp.mpr
    simpa using sum_le_sum (s:=univ) (fun j _ => hu j)

private lemma cutoff_bound {m S : ℕ} {L C t : ℝ} (hm : 0 < m)
    (hL : 0 < L) (hc : 0 < C)
    (hs : (S:ℝ) ≤ m*L/t) (ht : 0 < t) (hl : 40 * Real.log C < t) :
    Real.exp (m*L) * (C^S * Real.exp (-(270/257)*m*L)) < 1 := by
  have e : (S:ℝ) * (40*Real.log C) ≤ m*L :=
    (mul_le_mul_of_nonneg_left hl.le (by positivity)).trans ((le_div_iff₀ ht).mp hs)
  rw [show C^S = Real.exp ((S:ℝ)*Real.log C) by rw [Real.exp_nat_mul, Real.exp_log hc],
    ← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith only [e, mul_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m) hL]

set_option maxHeartbeats 1500000 in
private lemma taylor_estimate {m : ℕ} {p : Fin m → ℤ} {q d : Fin m → ℕ}
    {Q : MvPolynomial (Fin m) ℤ} {H : ℕ} {x L : ℝ}
    (hL : 0 < L) (hd : ∀ j, 1 ≤ d j) (hq : ∀ j, 2 ≤ q j)
    (ha : ∀ j, |x - (p j:ℝ)/q j|^4 * (q j:ℝ)^9 < 1)
    (hl : ∀ j, (256/257:ℝ)*L ≤ (d j:ℝ) * Real.log (q j))
    (hQ : DegLe Q d) (hh : polyHeight Q ≤ (24 * H) ^ ∑ j, d j)
    (hv : VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) Q) (fun _ => x) d
        ((30/64:ℝ)*m)) :
    |eval (fun j => (p j:ℝ)/q j) (MvPolynomial.map (Int.castRingHom ℝ) Q)| ≤
      (((192 * H:ℕ):ℝ) * (1 + |x|)) ^ (∑ j, d j) *
        Real.exp (-(270/257)*m*L) := by
  let S := ∑ j, d j
  let K := (96:ℝ)*H*(1+|x|)
  let Box := Fintype.piFinset fun j => range (d j + 1)
  have hsize : (Box.card:ℝ) ≤ (2:ℝ)^S := by
    have h : Box.card ≤ 2^S := by
      simp only [Box,Fintype.card_piFinset,card_range,S,← prod_pow_eq_pow_sum]
      exact prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    exact_mod_cast h
  have hcoeff (b : Fin m →₀ ℕ) :
      |eval (fun _ => x) (divDeriv b (MvPolynomial.map (Int.castRingHom ℝ) Q))| ≤ K^S := by
    rw [← divDeriv_map]
    apply (eval_height (degLe_divDeriv hQ b) x).trans
    have h' : polyHeight (divDeriv b Q) ≤ 2^S * (24 * H)^S := by
      refine (polyHeight_divDeriv_le hQ b).trans ?_
      rw [prod_pow_eq_pow_sum]
      exact Nat.mul_le_mul_left _ hh
    have h'' : (polyHeight (divDeriv b Q):ℝ) ≤ 2^S*(24*(H:ℝ))^S := by exact_mod_cast h'
    calc
      _ ≤ (2:ℝ)^S*(2^S*(24*(H:ℝ))^S*(1+|x|)^S) := by gcongr
      _ = K^S := by rw [← mul_pow, ← mul_pow, ← mul_pow]; unfold K; congr 1; ring
  rw [eval_eq_taylor_divDeriv _ d (degLe_map (Int.castRingHom ℝ) hQ) _ (fun _ => x)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Box, K^S * Real.exp (-(270/257)*m*L) := by
      refine sum_le_sum fun b _ => ?_
      by_cases hb : (∑ j, (b j:ℝ) / d j) < (30/64:ℝ)*m
      · rw [hv (Finsupp.equivFunOnFinite.symm b) hb, zero_mul, abs_zero]
        unfold K
        positivity
      rw [abs_mul]
      exact mul_le_mul (hcoeff (Finsupp.equivFunOnFinite.symm b)) (tail_decay hL hd hq ha hl b (le_of_not_gt hb))
        (abs_nonneg _) (by unfold K; positivity)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hsize (show 0 ≤ K^S * Real.exp (-(270/257)*m*L) by unfold K; positivity)).trans_eq ?_
      rw [← mul_assoc, ← mul_pow]
      have he : 2*K = ((192*H:ℕ):ℝ)*(1+|x|) := by unfold K; push_cast; ring
      rw [he]

private lemma taylor_vanish_at_pq {m : ℕ} [NeZero m] {p : Fin m → ℤ} {q d : Fin m → ℕ}
    {P : MvPolynomial (Fin m) ℤ} {H : ℕ} {x L : ℝ} (hH : 1 ≤ H) (hL : 0 < L)
    (hP : DegLe P d) (hht : polyHeight P ≤ (12 * H) ^ ∑ j, d j)
    (hv : VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => x) d
      ((1/2 - 1/64 : ℝ) * (m:ℝ)))
    (hd : ∀ j, 1 ≤ d j) (hq : ∀ j, 2 ≤ q j)
    (hb : ∀ j, |x - (p j:ℝ)/q j|^4 * (q j:ℝ)^9 < 1)
    (hu : ∀ j, (d j:ℝ)*Real.log (q j) ≤ L)
    (hl : ∀ j, (256/257:ℝ)*L ≤ (d j:ℝ)*Real.log (q j))
    (hs : ((∑ j, d j:ℕ):ℝ) ≤ m*L / Real.log (q 0))
    (ht : 0 < Real.log (q 0))
    (hc : 40 * Real.log (((192*H:ℕ):ℝ)*(1+|x|)) < Real.log (q 0)) :
    VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
      (fun j => (p j:ℚ)/q j) d (1/64) := by
  intro α hα
  let Q := divDeriv α P
  let y := fun j => (p j:ℝ)/q j
  have hm : 0 < m := NeZero.pos m
  have hQ : DegLe Q d := degLe_divDeriv hP α
  have hh : polyHeight Q ≤ (24*H) ^ (∑ j, d j) := by
    refine (polyHeight_divDeriv_le hP α).trans ?_
    rw [prod_pow_eq_pow_sum]
    exact (Nat.mul_le_mul_left _ hht).trans_eq (by rw [← mul_pow]; congr 1; ring)
  have hv' : VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) Q)
      (fun _ => x) d ((30/64:ℝ)*m) := by
    unfold Q
    rw [divDeriv_map]
    apply vanishesBelow_of_le (vanishesBelow_divDeriv hv α)
    linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
  obtain ⟨z,hz⟩ := eval_denom p hq hQ
  have hp (j) : 0 < (q j:ℝ) := Nat.cast_pos.mpr (by have := hq j; omega)
  have hdpos : 0 < ∏ j, (q j:ℝ)^d j := prod_pos fun j _ => pow_pos (hp j) _
  have hsmall : |(z:ℝ)| < 1 := by
    rw [hz, abs_mul, abs_of_pos hdpos]
    exact (mul_le_mul (denom_bound hq hu) (taylor_estimate hL hd hq hb hl hQ hh hv')
      (abs_nonneg _) (Real.exp_pos _).le).trans_lt (cutoff_bound (C:=((192*H:ℕ):ℝ)*(1+|x|)) hm hL (by positivity) hs ht hc)
  have hz0 : z = 0 := by
    by_contra hn
    exact hsmall.not_ge (by exact_mod_cast Int.one_le_abs hn)
  rw [hz0, Int.cast_zero] at hz
  rw [← divDeriv_map]
  apply (Rat.cast_injective (α:=ℝ))
  rw [cast_eval, Rat.cast_zero]
  exact (mul_eq_zero.mp hz.symm).resolve_left hdpos.ne'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L2919-L3262 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem roth_finite_9_4 (α : ℝ)
    (halg : ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval α f = 0)
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    ∃ Q₀ : ℕ, ∀ (p : ℤ) (q : ℕ), Q₀ < q → IsCoprime p (q : ℤ) →
      1 ≤ |α - (p : ℝ) / (q : ℝ)| ^ 4 * (q : ℝ) ^ 9 := by
  classical
  obtain ⟨f, hf, hroot⟩ := halg
  set D := f.natDegree
  have hD : 2 ≤ D := by
    by_contra hlt
    have hD1 : D = 0 ∨ D = 1 := by omega
    rcases hD1 with h0 | h1
    · have hfC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : f.coeff 0 ≠ 0 := fun h => hf (by rw [hfC, h, map_zero])
      rw [hfC, Polynomial.aeval_C] at hroot
      exact hc0 (by simpa using hroot)
    · have hlin : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
            Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
        · have hgt : f.natDegree < k + 2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero,
            Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
      have hc1 : f.coeff 1 ≠ 0 := fun h => by
        have hlc : f.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, show f.natDegree = 1 from h1]; exact h
        exact Polynomial.leadingCoeff_ne_zero.mpr hf hlc
      rw [hlin] at hroot
      simp at hroot
      let r0 : ℚ := -(f.coeff 0 : ℚ) / (f.coeff 1 : ℚ)
      have hr : (r0 : ℝ) = α := by
        have hc1R : (f.coeff 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc1
        dsimp only [r0]
        push_cast
        rw [div_eq_iff hc1R]
        linarith
      exact hirr r0 hr
  let m := 2048 * D
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  let m' := m - 1
  have hm_eq : m' + 1 = m := by dsimp [m']; omega
  let Hf := 1 + ∑ k ∈ Finset.range (D + 1), (f.coeff k).natAbs
  have hHf1 : 1 ≤ Hf := by dsimp [Hf]; omega
  have hHfR : (1 : ℝ) ≤ (Hf : ℝ) := by exact_mod_cast hHf1
  let C_ht : ℝ := (24 * Hf : ℕ)
  let C_1 : ℝ := (192 * Hf : ℕ) * (1 + |α|)
  have hCht_ge2 : (2 : ℝ) ≤ C_ht := by dsimp [C_ht]; push_cast; linarith
  have hC1_ge2 : (2 : ℝ) ≤ C_1 := by
    have h1 : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
    have h2 : (192 : ℝ) ≤ (192 * Hf : ℕ) := by push_cast; linarith
    dsimp [C_1]
    nlinarith
  obtain ⟨γ, B, hγpos, hγle1, hBge1, hRoth⟩ := roth_lemma m' (1 / 64 : ℝ) (by norm_num)
  by_contra hinf
  push Not at hinf
  -- Recursively choose `m` approximations `(p_j, q_j)` with `q_0` huge and `log q_{j+1} ≥ (2/γ) log q_j`
  have hstep : ∀ Q₀ : ℕ, ∃ pq : ℤ × ℕ,
      Q₀ < pq.2 ∧ IsCoprime pq.1 (pq.2 : ℤ) ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ^ 4 * (pq.2 : ℝ) ^ 9 < 1 := fun Q₀ => by
    obtain ⟨p, q, h1, h2, h3⟩ := hinf Q₀
    exact ⟨(p, q), h1, h2, h3⟩
  let Qstart : ℕ :=
    ⌈Real.exp (max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2)⌉₊ + 2
  let seq : ℕ → ℤ × ℕ :=
    Nat.rec (Classical.choose (hstep Qstart)) fun _ prev =>
      Classical.choose (hstep (⌈Real.exp ((2 / γ) * Real.log (prev.2 : ℝ) + 1)⌉₊ + prev.2))
  have hseq0 : Qstart < (seq 0).2 ∧ IsCoprime (seq 0).1 ((seq 0).2 : ℤ) ∧
      |α - ((seq 0).1 : ℝ) / ((seq 0).2 : ℝ)| ^ 4 * ((seq 0).2 : ℝ) ^ 9 < 1 :=
    Classical.choose_spec (hstep Qstart)
  have hseq_succ : ∀ n : ℕ,
      ⌈Real.exp ((2 / γ) * Real.log ((seq n).2 : ℝ) + 1)⌉₊ + (seq n).2 < (seq (n + 1)).2 ∧
      IsCoprime (seq (n + 1)).1 ((seq (n + 1)).2 : ℤ) ∧
      |α - ((seq (n + 1)).1 : ℝ) / ((seq (n + 1)).2 : ℝ)| ^ 4 * ((seq (n + 1)).2 : ℝ) ^ 9 < 1 :=
    fun n => Classical.choose_spec (hstep _)
  let p : Fin (m' + 1) → ℤ := fun j => (seq j.val).1
  let q : Fin (m' + 1) → ℕ := fun j => (seq j.val).2
  have hq_ge2 : ∀ j : Fin (m' + 1), 2 ≤ q j := by
    intro j
    have hmono : ∀ n : ℕ, Qstart < (seq n).2 := by
      intro n
      induction n with
      | zero => exact hseq0.1
      | succ n ih =>
        have h1 := (hseq_succ n).1
        omega
    have := hmono j.val
    dsimp [q, Qstart] at *
    omega
  have hq_mono : ∀ {a b : ℕ}, a ≤ b → (seq a).2 ≤ (seq b).2 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      have h1 := (hseq_succ b).1
      omega
  have hcop : ∀ j : Fin (m' + 1), IsCoprime (p j) (q j : ℤ) := by
    intro j
    cases h : j.val with
    | zero => simpa [p, q, h] using hseq0.2.1
    | succ n => simpa [p, q, h] using (hseq_succ n).2.1
  have happrox : ∀ j : Fin (m' + 1),
      |α - (p j : ℝ) / (q j : ℝ)| ^ 4 * (q j : ℝ) ^ 9 < 1 := by
    intro j
    cases h : j.val with
    | zero => simpa [p, q, h] using hseq0.2.2
    | succ n => simpa [p, q, h] using (hseq_succ n).2.2
  have hlog_q0_pos : 0 < Real.log (q 0 : ℝ) := by
    have h2 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (show 1 < q 0 by have := hq_ge2 0; omega)
    exact Real.log_pos h2
  have hlog_q_pos : ∀ j : Fin (m' + 1), 0 < Real.log (q j : ℝ) := by
    intro j
    have h2 : (1 : ℝ) < (q j : ℝ) := by exact_mod_cast (show 1 < q j by have := hq_ge2 j; omega)
    exact Real.log_pos h2
  have hlog_q0_le : ∀ j : Fin (m' + 1), Real.log (q 0 : ℝ) ≤ Real.log (q j : ℝ) := by
    intro j
    refine Real.log_le_log (by exact_mod_cast (show 0 < q 0 by have := hq_ge2 0; omega)) ?_
    exact_mod_cast hq_mono (Nat.zero_le j.val)
  have hlog_q_le_last : ∀ j : Fin (m' + 1), Real.log (q j : ℝ) ≤ Real.log (q (Fin.last m') : ℝ) := by
    intro j
    refine Real.log_le_log (by exact_mod_cast (show 0 < q j by have := hq_ge2 j; omega)) ?_
    exact_mod_cast hq_mono (Nat.le_of_lt_succ j.isLt)
  have hlog_q0_big : max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2 <
      Real.log (q 0 : ℝ) := by
    have h1 : Real.exp (max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2) <
        (q 0 : ℝ) := by
      have hlt : (Qstart : ℝ) < (q 0 : ℝ) := by exact_mod_cast hseq0.1
      have hceil : Real.exp (max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2) ≤
          (⌈Real.exp (max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2)⌉₊ : ℝ) :=
        Nat.le_ceil _
      dsimp only [Qstart] at hlt
      push_cast at hlt
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at hlog
  have hlog_ratio : ∀ j : Fin m',
      (2 / γ) * Real.log (q j.castSucc : ℝ) < Real.log (q j.succ : ℝ) := by
    intro j
    have hlt := (hseq_succ j.val).1
    have hexp : Real.exp ((2 / γ) * Real.log (q j.castSucc : ℝ) + 1) < (q j.succ : ℝ) := by
      have hceil : Real.exp ((2 / γ) * Real.log (q j.castSucc : ℝ) + 1) ≤
          (⌈Real.exp ((2 / γ) * Real.log (q j.castSucc : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have hltR : ((⌈Real.exp ((2 / γ) * Real.log ((seq j.val).2 : ℝ) + 1)⌉₊ + (seq j.val).2 : ℕ) : ℝ) <
          ((seq (j.val + 1)).2 : ℝ) := by exact_mod_cast hlt
      push_cast at hltR
      have hnonneg : (0 : ℝ) ≤ ((seq j.val).2 : ℝ) := Nat.cast_nonneg _
      simp only [q, Fin.val_castSucc, Fin.val_succ] at hceil ⊢
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    linarith
  -- Choose degrees `d j = ⌊L / log (q j)⌋₊` with `L = 256 * log (q (last))`
  let L : ℝ := 256 * Real.log (q (Fin.last m') : ℝ)
  have hLpos : 0 < L := mul_pos (by norm_num) (hlog_q_pos _)
  let d : Fin (m' + 1) → ℕ := fun j => ⌊L / Real.log (q j : ℝ)⌋₊
  have hd_ge256 : ∀ j : Fin (m' + 1), 256 ≤ d j := by
    intro j
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (hlog_q_pos j)]
    dsimp [L]
    linarith [hlog_q_le_last j]
  have hd_ge1 : ∀ j : Fin (m' + 1), 1 ≤ d j := fun j => le_trans (by omega) (hd_ge256 j)
  have hd_log_le : ∀ j : Fin (m' + 1), (d j : ℝ) * Real.log (q j : ℝ) ≤ L := by
    intro j
    have hfl : (d j : ℝ) ≤ L / Real.log (q j : ℝ) :=
      Nat.floor_le (div_nonneg hLpos.le (hlog_q_pos j).le)
    exact (le_div_iff₀ (hlog_q_pos j)).mp hfl
  have hd_log_ge : ∀ j : Fin (m' + 1), (256 / 257 : ℝ) * L ≤ (d j : ℝ) * Real.log (q j : ℝ) := by
    intro j
    have hlt : L / Real.log (q j : ℝ) < (d j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLlt : L < ((d j : ℝ) + 1) * Real.log (q j : ℝ) := (div_lt_iff₀ (hlog_q_pos j)).mp hlt
    have h256 : (256 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd_ge256 j
    have hle : (d j : ℝ) + 1 ≤ (257 / 256 : ℝ) * (d j : ℝ) := by linarith
    have hLle : L ≤ (257 / 256 : ℝ) * ((d j : ℝ) * Real.log (q j : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hle (hlog_q_pos j).le
      linarith
    linarith
  have hd_ratio : ∀ j : Fin m', (d j.succ : ℝ) ≤ γ * (d j.castSucc : ℝ) := by
    intro j
    have h1 : (d j.succ : ℝ) ≤ L / Real.log (q j.succ : ℝ) := by
      dsimp only [d]
      exact Nat.floor_le (div_nonneg hLpos.le (hlog_q_pos j.succ).le)
    have h2 : L / Real.log (q j.succ : ℝ) ≤ (γ / 2) * (L / Real.log (q j.castSucc : ℝ)) := by
      have hrat := hlog_ratio j
      rw [div_le_iff₀ (hlog_q_pos j.succ)]
      have hmul : (γ / 2) * (L / Real.log (q j.castSucc : ℝ)) *
          ((2 / γ) * Real.log (q j.castSucc : ℝ)) = L := by
        field_simp [hγpos.ne', (hlog_q_pos j.castSucc).ne']
      have hle := mul_le_mul_of_nonneg_left hrat.le
        (mul_nonneg (div_nonneg hγpos.le (by norm_num : (0 : ℝ) ≤ 2))
          (div_nonneg hLpos.le (hlog_q_pos j.castSucc).le))
      linarith
    have h3 : (256 / 257 : ℝ) * (L / Real.log (q j.castSucc : ℝ)) ≤ (d j.castSucc : ℝ) := by
      have hlogp := hlog_q_pos j.castSucc
      have h4 : (256 / 257 : ℝ) * (L / Real.log (q j.castSucc : ℝ)) * Real.log (q j.castSucc : ℝ) =
          (256 / 257 : ℝ) * L := by
        field_simp [hlogp.ne']
      have h5 : (256 / 257 : ℝ) * (L / Real.log (q j.castSucc : ℝ)) * Real.log (q j.castSucc : ℝ) ≤
          (d j.castSucc : ℝ) * Real.log (q j.castSucc : ℝ) := by linarith [hd_log_ge j.castSucc]
      exact le_of_mul_le_mul_right h5 hlogp
    have h4 : (γ / 2) * (L / Real.log (q j.castSucc : ℝ)) ≤ γ * (d j.castSucc : ℝ) := by
      have hnonneg : 0 ≤ L / Real.log (q j.castSucc : ℝ) :=
        div_nonneg hLpos.le (hlog_q_pos j.castSucc).le
      nlinarith
    exact h1.trans (h2.trans h4)
  -- Construct auxiliary polynomial `P` in `m' + 1 = m` variables via `exists_aux_poly`
  let eFin : Fin (m' + 1) ≃ Fin m := finCongr hm_eq
  let d_m : Fin m → ℕ := fun k => d (eFin.symm k)
  obtain ⟨P_m, hPm_ne, hPm_deg, hPm_ht, hPm_van⟩ :=
    exists_aux_poly hf hD hroot d_m (fun k => hd_ge1 (eFin.symm k))
  let P : MvPolynomial (Fin (m' + 1)) ℤ := MvPolynomial.rename eFin.symm P_m
  have hP_ne : P ≠ 0 := fun h0 =>
    hPm_ne (MvPolynomial.rename_injective eFin.symm eFin.symm.injective (by simpa [P] using h0))
  have hcoeff_ren : ∀ {R : Type} [CommRing R] (G : MvPolynomial (Fin m) R) (γ : Fin (m' + 1) →₀ ℕ),
      MvPolynomial.coeff γ (MvPolynomial.rename eFin.symm G) =
        MvPolynomial.coeff (Finsupp.mapDomain eFin γ) G := by
    intro R _ G γ
    induction G using MvPolynomial.induction_on' with
    | monomial β c =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.mapDomain eFin.symm β = γ ↔ β = Finsupp.mapDomain eFin γ := by
        constructor
        · intro h
          rw [← h, ← Finsupp.mapDomain_comp, show eFin ∘ eFin.symm = id from funext eFin.apply_symm_apply,
            Finsupp.mapDomain_id]
        · intro h
          rw [h, ← Finsupp.mapDomain_comp, show eFin.symm ∘ eFin = id from funext eFin.symm_apply_apply,
            Finsupp.mapDomain_id]
      by_cases h : β = Finsupp.mapDomain eFin γ
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun he => h (hiff.mp he)), if_neg h]
    | add G₁ G₂ ih₁ ih₂ =>
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ih₁, ih₂]
  have hP_coeff : ∀ γ : Fin (m' + 1) →₀ ℕ,
      MvPolynomial.coeff γ P = MvPolynomial.coeff (Finsupp.mapDomain eFin γ) P_m := by
    intro γ
    dsimp only [P]
    exact hcoeff_ren P_m γ
  have hP_deg : DegLe P d := by
    intro γ hγ j
    rw [MvPolynomial.mem_support_iff, hP_coeff] at hγ
    have hle := hPm_deg (Finsupp.mapDomain eFin γ) (MvPolynomial.mem_support_iff.mpr hγ) (eFin j)
    rw [Finsupp.mapDomain_apply eFin.injective] at hle
    simpa [d_m] using hle
  set S := ∑ j : Fin (m' + 1), d j
  have hS_eq : ∑ k : Fin m, d_m k = S := by
    dsimp [d_m, S]
    exact Equiv.sum_comp eFin.symm d
  have hP_ht : polyHeight P ≤ (12 * Hf) ^ S := by
    rw [polyHeight_le_iff]
    intro γ
    rw [hP_coeff, ← hS_eq]
    exact (coeff_natAbs_le_polyHeight P_m _).trans hPm_ht
  have hP_van : VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => α) d
      ((1 / 2 - 1 / 64 : ℝ) * (m : ℝ)) := by
    intro γ hγlt
    let γm : Fin m →₀ ℕ := Finsupp.mapDomain eFin γ
    have hγm_lt : (∑ k : Fin m, (γm k : ℝ) / (d_m k : ℝ)) < (1 / 2 - 1 / 64 : ℝ) * (m : ℝ) := by
      have heq : (∑ k : Fin m, (γm k : ℝ) / (d_m k : ℝ)) =
          ∑ j : Fin (m' + 1), (γ j : ℝ) / (d j : ℝ) := by
        rw [← Equiv.sum_comp eFin]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [γm, d_m, Finsupp.mapDomain_apply eFin.injective]
      rwa [heq]
    have hdiv_ren : divDeriv γ (MvPolynomial.map (Int.castRingHom ℝ) P) =
        MvPolynomial.rename eFin.symm (divDeriv γm (MvPolynomial.map (Int.castRingHom ℝ) P_m)) := by
      ext ν
      rw [coeff_divDeriv, MvPolynomial.coeff_map, hP_coeff, hcoeff_ren, coeff_divDeriv,
        MvPolynomial.coeff_map, Finsupp.mapDomain_add]
      congr 1
      rw [← Equiv.prod_comp eFin]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [γm, Finsupp.mapDomain_apply eFin.injective]
    rw [hdiv_ren, MvPolynomial.eval_rename]
    exact hPm_van γm hγm_lt
  -- Sum of degrees bound `S ≤ (m * L) / log q_0`
  have hS_le : (S : ℝ) ≤ (m : ℝ) * L / Real.log (q 0 : ℝ) := by
    have hmR : ((m' : ℝ) + 1) = (m : ℝ) := by exact_mod_cast hm_eq
    calc (S : ℝ) = ∑ j : Fin (m' + 1), (d j : ℝ) := by simp [S]
      _ ≤ ∑ j : Fin (m' + 1), L / Real.log (q j : ℝ) :=
          Finset.sum_le_sum fun j _ => Nat.floor_le (div_nonneg hLpos.le (hlog_q_pos j).le)
      _ ≤ ∑ _j : Fin (m' + 1), L / Real.log (q 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left hLpos.le hlog_q0_pos (hlog_q0_le j)
      _ = ((m' : ℝ) + 1) * (L / Real.log (q 0 : ℝ)) := by simp
      _ = (m : ℝ) * L / Real.log (q 0 : ℝ) := by rw [hmR]; ring
  -- Verify height-denominator domination for Roth's Lemma
  have hdom : ∀ j : Fin (m' + 1),
      ((polyHeight P : ℝ) * (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i))) ^ B < (q j : ℝ) ^ (d j) := by
    intro j
    have hprod2 : (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i)) = (2 : ℝ) ^ S := by
      rw [Finset.prod_pow_eq_pow_sum]
    have hHT_le : (polyHeight P : ℝ) * (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i)) ≤ C_ht ^ S := by
      rw [hprod2]
      have hHle : (polyHeight P : ℝ) ≤ ((12 * Hf : ℕ) : ℝ) ^ S := by exact_mod_cast hP_ht
      calc (polyHeight P : ℝ) * (2 : ℝ) ^ S
          ≤ ((12 * Hf : ℕ) : ℝ) ^ S * (2 : ℝ) ^ S :=
            mul_le_mul_of_nonneg_right hHle (pow_nonneg (by norm_num) _)
        _ = C_ht ^ S := by
            rw [← mul_pow]; congr 1; dsimp [C_ht]; push_cast; ring
    have hLHS_le : ((polyHeight P : ℝ) * (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i))) ^ B ≤
        C_ht ^ (B * S) := by
      calc ((polyHeight P : ℝ) * (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i))) ^ B
          ≤ (C_ht ^ S) ^ B := by gcongr
        _ = C_ht ^ (B * S) := by rw [← pow_mul, mul_comm]
    suffices hstrict : C_ht ^ (B * S) < (q j : ℝ) ^ (d j) from lt_of_le_of_lt hLHS_le hstrict
    have hCht_pos : 0 < C_ht := by linarith
    have hqj_pos : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast (show 0 < q j by have := hq_ge2 j; omega)
    rw [← Real.log_lt_log_iff (pow_pos hCht_pos _) (pow_pos hqj_pos _),
      Real.log_pow, Real.log_pow]
    push_cast
    have hlogCht_nn : 0 ≤ Real.log C_ht := Real.log_nonneg (by linarith)
    have h1 : (B : ℝ) * (S : ℝ) * Real.log C_ht ≤
        (B : ℝ) * ((m : ℝ) * L / Real.log (q 0 : ℝ)) * Real.log C_ht := by
      have hBnn : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      have := mul_le_mul_of_nonneg_left hS_le hBnn
      exact mul_le_mul_of_nonneg_right this hlogCht_nn
    have h2 : 2 * (B : ℝ) * (m : ℝ) * Real.log C_ht < Real.log (q 0 : ℝ) := by
      have := le_max_right (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht)
      linarith
    have h3 : (B : ℝ) * ((m : ℝ) * L / Real.log (q 0 : ℝ)) * Real.log C_ht < (1 / 2 : ℝ) * L := by
      have heq : (B : ℝ) * ((m : ℝ) * L / Real.log (q 0 : ℝ)) * Real.log C_ht =
          ((B : ℝ) * (m : ℝ) * Real.log C_ht / Real.log (q 0 : ℝ)) * L := by ring
      rw [heq]
      refine mul_lt_mul_of_pos_right ?_ hLpos
      rw [div_lt_iff₀ hlog_q0_pos]
      linarith
    have h4 := hd_log_ge j
    linarith
  -- Verify `VanishesBelow (P.map ℚ) (p/q) d (1/64)` via `taylor_vanish_at_pq`
  have hvan_pq : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
      (fun j => (p j : ℚ) / (q j : ℚ)) d (1 / 64 : ℝ) := by
    have hlogC1 : 40 * Real.log (((192 * Hf : ℕ) : ℝ) * (1 + |α|)) < Real.log (q 0 : ℝ) := by
      have := le_max_left (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht)
      dsimp only [C_1] at this
      linarith
    exact taylor_vanish_at_pq hHf1 hLpos hP_deg hP_ht (by simpa [hm_eq] using hP_van)
      hd_ge1 hq_ge2 happrox hd_log_le hd_log_ge (by simpa [hm_eq, S] using hS_le)
      hlog_q0_pos hlogC1
  -- Contradict Roth's Lemma!
  exact hRoth P d p q hP_ne hP_deg hd_ge1 (fun j => by have := hq_ge2 j; omega)
    hcop hd_ratio hdom hvan_pq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H2.lean#L3265-L3370 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
theorem roth_theorem_9_4 (α : ℝ)
    (halg : ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval α f = 0)
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c ≤ |α - (p : ℝ) / (q : ℝ)| ^ 4 * (q : ℝ) ^ 9 := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := roth_finite_9_4 α halg hirr
  let S_fin : Finset (ℤ × ℕ) :=
    insert (0, 1) ((Finset.Icc (1 : ℕ) Q₀).biUnion fun q =>
      (Finset.Icc (⌊(q : ℝ) * α⌋ - (q : ℤ) - 1) (⌈(q : ℝ) * α⌉ + (q : ℤ) + 1)).image fun p => (p, q))
  have hS_ne : S_fin.Nonempty := Finset.insert_nonempty _ _
  let val : ℤ × ℕ → ℝ := fun pq => |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ^ 4 * (pq.2 : ℝ) ^ 9
  let c : ℝ := min 1 (S_fin.inf' hS_ne val)
  have hval_pos : ∀ pq ∈ S_fin, 0 < val pq := by
    intro pq hpq
    have hq_pos : 0 < pq.2 := by
      simp only [S_fin, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hpq
      rcases hpq with rfl | ⟨q, ⟨hq1, _⟩, p, _, rfl⟩
      · omega
      · exact hq1
    have hne : α - (pq.1 : ℝ) / (pq.2 : ℝ) ≠ 0 := by
      intro h0
      have heq : (((pq.1 : ℚ) / (pq.2 : ℚ) : ℚ) : ℝ) = α := by
        push_cast; linarith
      exact hirr ((pq.1 : ℚ) / (pq.2 : ℚ)) heq
    have habs : 0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| := abs_pos.mpr hne
    have hqR : (0 : ℝ) < (pq.2 : ℝ) := Nat.cast_pos.mpr hq_pos
    exact mul_pos (pow_pos habs 4) (pow_pos hqR 9)
  have hc_pos : 0 < c := by
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    exact hval_pos
  refine ⟨c, hc_pos, ?_⟩
  intro p q hq
  let g : ℕ := Nat.gcd p.natAbs q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs hq
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right p.natAbs q
  have hg_dvd_p : (g : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left p.natAbs q)
  let p' : ℤ := p / (g : ℤ)
  let q' : ℕ := q / g
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) hg_pos
  have hq'_le : q' ≤ q := Nat.div_le_self q g
  have hcop' : IsCoprime p' (q' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnat : p'.natAbs = p.natAbs / g := by
      have hp_eq : p = (g : ℤ) * p' := (Int.mul_ediv_cancel' hg_dvd_p).symm
      have habs : p.natAbs = g * p'.natAbs := by
        rw [hp_eq, Int.natAbs_mul, Int.natAbs_natCast]
      rw [habs, Nat.mul_div_cancel_left _ hg_pos]
    change Nat.gcd p'.natAbs (q' : ℤ).natAbs = 1
    rw [Int.natAbs_natCast, hnat]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : (p : ℝ) / (q : ℝ) = (p' : ℝ) / (q' : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq'_pos.ne'
    have hp_eq : (p : ℝ) = (g : ℝ) * (p' : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hg_dvd_p).symm
    have hq_eq : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_q).symm
    rw [hp_eq, hq_eq]
    field_simp [hgR, hq'R]
  have hmono : val (p', q') ≤ |α - (p : ℝ) / (q : ℝ)| ^ 4 * (q : ℝ) ^ 9 := by
    dsimp only [val]
    rw [hfrac]
    gcongr
  refine le_trans ?_ hmono
  by_cases hbig : Q₀ < q'
  · exact (min_le_left _ _).trans (hQ₀ p' q' hbig hcop')
  · by_cases hfar : 1 ≤ |α - (p' : ℝ) / (q' : ℝ)|
    · have h1 : (1 : ℝ) ≤ val (p', q') := by
        dsimp only [val]
        have hq1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pos
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hfar) (one_le_pow₀ hq1)
      exact (min_le_left _ _).trans h1
    · push Not at hfar
      have hmem : (p', q') ∈ S_fin := by
        simp only [S_fin, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
        right
        refine ⟨q', ⟨hq'_pos, by omega⟩, p', ⟨?_, ?_⟩, rfl⟩
        · have hq'R : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
          have hsub : -(q' : ℝ) < (q' : ℝ) * α - (p' : ℝ) ∧ (q' : ℝ) * α - (p' : ℝ) < (q' : ℝ) := by
            have h1 := abs_lt.mp hfar
            have hmul1 := mul_lt_mul_of_pos_left h1.1 hq'R
            have hmul2 := mul_lt_mul_of_pos_left h1.2 hq'R
            have heq : (q' : ℝ) * (α - (p' : ℝ) / (q' : ℝ)) = (q' : ℝ) * α - (p' : ℝ) := by
              field_simp [hq'R.ne']
            rw [heq] at hmul1 hmul2
            exact ⟨by linarith, by linarith⟩
          have hfl : ((⌊(q' : ℝ) * α⌋ : ℤ) : ℝ) ≤ (q' : ℝ) * α := Int.floor_le _
          have hR : ((⌊(q' : ℝ) * α⌋ - (q' : ℤ) - 1 : ℤ) : ℝ) ≤ (p' : ℝ) := by
            push_cast; linarith
          exact_mod_cast hR
        · have hq'R : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
          have hsub : -(q' : ℝ) < (q' : ℝ) * α - (p' : ℝ) := by
            have h1 := (abs_lt.mp hfar).1
            have hmul1 := mul_lt_mul_of_pos_left h1 hq'R
            have heq : (q' : ℝ) * (α - (p' : ℝ) / (q' : ℝ)) = (q' : ℝ) * α - (p' : ℝ) := by
              field_simp [hq'R.ne']
            rw [heq] at hmul1
            linarith
          have hce : (q' : ℝ) * α ≤ ((⌈(q' : ℝ) * α⌉ : ℤ) : ℝ) := Int.le_ceil _
          have hR : (p' : ℝ) ≤ ((⌈(q' : ℝ) * α⌉ + (q' : ℤ) + 1 : ℤ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast hR
      exact (min_le_right _ _).trans (Finset.inf'_le val hmem)

end RothPart3

namespace LinearRoth

private lemma one_le_abs_int (z : ℤ) (hz : z ≠ 0) : (1:ℝ) ≤ |(z:ℝ)| := by
  exact_mod_cast Int.one_le_abs hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.H2.lean#L4089-L4133 (via LTS Wiki)
lemma slope (a : ℝ) (ha : ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval a f = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j : ℤ, i ≠ 0 → i*a+j ≠ 0 →
      c ≤ |(i:ℝ)|^2 * |i*a+j| := by
  by_cases hr : ∃ r : ℚ, (r:ℝ) = a
  · obtain ⟨r, rfl⟩ := hr
    have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
    refine ⟨1 / r.den, by positivity, ?_⟩
    intro i j hi hn
    have eq : ((i*r.num+j*(r.den:ℤ) : ℤ):ℝ) = (i*(r:ℝ)+j)*r.den := by
      push_cast
      rw [Rat.cast_def]
      field_simp
    have nz : i*r.num+j*(r.den:ℤ) ≠ 0 := by
      intro h
      rw [h, Int.cast_zero] at eq
      exact mul_ne_zero hn hd.ne' eq.symm
    have h := one_le_abs_int _ nz
    rw [eq, abs_mul, abs_of_pos hd] at h
    exact ((div_le_iff₀ hd).mpr h).trans (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (one_le_abs_int i hi)))
  push Not at hr
  obtain ⟨c, hc, h⟩ := RothPart3.roth_theorem_9_4 a ha hr
  refine ⟨min 1 c, lt_min zero_lt_one hc, ?_⟩
  intro i j hi _
  have hi' := one_le_abs_int i hi
  have hn : (i:ℝ) ≠ 0 := by exact_mod_cast hi
  have he : (i.natAbs:ℝ) = |(i:ℝ)| := by simp
  obtain ⟨p,hp⟩ : ∃ p : ℤ, (p:ℝ) / i.natAbs = -(j:ℝ) / i := by
    rw [he]
    rcases lt_or_gt_of_ne hn with hneg|hpos
    · exact ⟨j, by rw [abs_of_neg hneg, div_neg, neg_div]⟩
    · exact ⟨-j, by rw [abs_of_pos hpos, Int.cast_neg]⟩
  have H := h p i.natAbs (Int.natAbs_pos.mpr hi)
  rw [hp, he, show a - -(j:ℝ) / i = (i*a+j)/i by field_simp; ring,
    abs_div, div_pow] at H
  have hs : c ≤ (|(i:ℝ)|^2 * |i*a+j|)^4 := by
    apply H.trans
    calc
      _ = |i*a+j|^4 * |(i:ℝ)|^5 := by field_simp
      _ ≤ |i*a+j|^4 * |(i:ℝ)|^8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi' (by decide)) (by positivity)
      _ = _ := by ring
  rcases le_total 1 (|(i:ℝ)|^2 * |i*a+j|) with h1|h1
  · exact (min_le_left _ _).trans h1
  exact (min_le_right _ _).trans (hs.trans (pow_le_of_le_one (by positivity) h1 (by decide)))

private lemma linear_lower (x y : ℝ) (hx : IsAlgebraic ℤ x) (hy : IsAlgebraic ℤ y) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j : ℤ, i ≠ 0 → i*x+j*y ≠ 0 →
      c ≤ |(i:ℝ)|^2 * |i*x+j*y| := by
  by_cases h : y = 0
  · subst y
    by_cases g : x = 0
    · subst x
      exact ⟨1,zero_lt_one,by simp⟩
    refine ⟨|x|,abs_pos.mpr g,?_⟩
    intro i j hi _
    rw [mul_zero, add_zero, abs_mul]
    have hi' := one_le_abs_int _ hi
    exact (le_mul_of_one_le_left (abs_nonneg _) hi').trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hi'))
  have hxy : IsAlgebraic ℤ (x/y) := by rw [div_eq_mul_inv]; exact hx.mul hy.inv
  obtain ⟨c,hc,f⟩ := slope (x/y) hxy
  refine ⟨c*|y|,mul_pos hc (abs_pos.mpr h),?_⟩
  intro i j hi hij
  have he : i*x+j*y = (i*(x/y)+j)*y := by field_simp
  rw [he] at hij ⊢
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (f _ _ hi (left_ne_zero_of_mul hij)) (abs_nonneg _)

private lemma coeff_alg (t : ℝ)
    (ht : ∃ u v w : ℤ, u*v*w = 0 ∧ t = u + v*(1/√2) + w*(1/√3)) :
    IsAlgebraic ℤ t := by
  obtain ⟨u,v,w,_,rfl⟩ := ht
  have a : IsAlgebraic ℤ (√2) :=
    IsAlgebraic.of_pow (n:=2) (by decide) (by
      rw [Real.sq_sqrt (by norm_num)]
      simpa using (isIntegral_intCast (R:=ℤ) (B:=ℝ) 2).isAlgebraic)
  have b : IsAlgebraic ℤ (√3) :=
    IsAlgebraic.of_pow (n:=2) (by decide) (by
      rw [Real.sq_sqrt (by norm_num)]
      simpa using (isIntegral_intCast (R:=ℤ) (B:=ℝ) 3).isAlgebraic)
  have e (z : ℤ) : IsAlgebraic ℤ (z:ℝ) := (isIntegral_intCast z).isAlgebraic
  rw [one_div, one_div]
  exact ((e u).add ((e v).mul a.inv)).add ((e w).mul b.inv)

theorem binary :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    let F := {x : ℝ | ∃ u v w : ℤ, u*v*w = 0 ∧ x = u + v*a + w*b}
    ∀ x ∈ F, ∀ y ∈ F, ∃ C : ℝ, 1 ≤ C ∧
      ∀ i j : ℤ, i ≠ 0 → i*x+j*y ≠ 0 → 1 ≤ |(i:ℝ)| * (C * |(i:ℝ)|^2 * |i*x+j*y|)^32 := by
  intro a b F x hx y hy
  obtain ⟨c,hc,h⟩ := linear_lower x y (coeff_alg x hx) (coeff_alg y hy)
  let C := max 1 c⁻¹
  refine ⟨C, le_max_left _ _, ?_⟩
  intro i j hi hn
  have hh : 1 ≤ C * |(i:ℝ)|^2 * |i*x+j*y| := by
    rw [mul_assoc]
    calc
      (1:ℝ) = c⁻¹*c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) (h i j hi hn) hc.le
        (zero_le_one.trans (le_max_left _ _))
  exact one_le_mul_of_one_le_of_one_le (one_le_abs_int _ hi) (one_le_pow₀ hh)

end LinearRoth

namespace ThinBoxes

open Real Finset Matrix MvPolynomial
open scoped Classical

def planes : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  ∃ P : Finset (ℤ × ℤ × ℤ), (0,0,0) ∉ P ∧
    ∀ u v z : ℤ, u ≠ 0 → v ≠ 0 →
      (|(u:ℝ)| * |(v:ℝ)| * |u*a+v*b-z|)^60 *
        max (max |(u:ℝ)| |(v:ℝ)|) |(z:ℝ)| < 1 →
      ∃ p ∈ P, p.1*u + p.2.1*v + p.2.2*z = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L32-L37 (via LTS Wiki)
def coeffBound : Prop :=
  ∀ (m S : ℕ) (P : MvPolynomial (Fin m × Fin 3) ℤ) (r : Fin m → ℝ) (B : ℝ),
    P.totalDegree ≤ S → (∀ i, 0 < r i) →
    (∀ x : Fin m × Fin 3 → ℝ, (∀ i, |x (i,0)| ≤ 1 ∧ |x (i,1)| ≤ 1 ∧ |x (i,2)| ≤ r i) →
      |aeval x P| ≤ B) →
    ∀ e ∈ P.support, ∏ i, r i ^ e (i,2) ≤ 2^(6*S)*B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L46-L53 (via LTS Wiki)
def pointBound : Prop :=
  ∀ m : ℕ, 0 < m → ∃ B : ℕ, 0 < B ∧
    ∀ (P : MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ) (p : Fin m → ℚ),
      P ≠ 0 → (∀ i, 0 < d i) → (∀ i j, i < j → B*d j ≤ d i) →
      (∀ e ∈ P.support, (∀ i, e i ≤ d i) ∧ (P.coeff e).natAbs ≤ 2^(20*∑ i, d i)) →
      (∀ i, 2^(B*∑ j, d j) < (p i).den ^ d i) →
      ∃ e ∈ (aeval (fun i => X i + C (p i)) P).support,
        (∑ i, (e i:ℝ) / (d i:ℝ)) < 1/100000

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L55-L64 (via LTS Wiki)
lemma denominator_dvd (a b : ℤ) (ha : a ≠ 0) :
    a ∣ ((-(b:ℚ)/a).den:ℤ)*b := by
  let r := -(b:ℚ) / a
  have h : (r.num:ℚ) / r.den = -(b:ℚ) / a := r.num_div_den
  have e := (div_eq_div_iff (by exact_mod_cast r.den_ne_zero)
      (by exact_mod_cast ha)).mp h
  refine ⟨-r.num,?_⟩
  have he : (r.den:ℚ)*b = a*(-(r.num:ℚ)) := by linarith
  change (r.den:ℤ) * b = a * (-r.num)
  exact_mod_cast he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L66-L99 (via LTS Wiki)
lemma large_ratio (x t : Fin 3 → ℤ) (ht : x ⬝ᵥ t = 1) (n : ℕ) (hn : 0 < n)
    (hx : ∃ i, (2:ℝ)^n ≤ |(x i:ℝ)|) :
    ∃ i j : Fin 3, i ≠ j ∧ x i ≠ 0 ∧ 2^n ≤ (-(x j:ℚ)/x i).den^2 := by
  obtain ⟨i,hi⟩ := hx
  have h : 2^n ≤ (x i).natAbs := by
    have hh : (2:ℤ)^n ≤ |x i| := by exact_mod_cast hi
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have h1 : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  have hnz : x i ≠ 0 := by intro e;rw [e,Int.natAbs_zero] at h;omega
  let q := fun j => (-(x j:ℚ)/x i).den
  have qi : q i = 1 := by
    unfold q
    rw [neg_div,div_self (by exact_mod_cast hnz)]
    norm_num
  let D := ∏ j, q j
  have dp : 0 < D := prod_pos fun j _ => Rat.den_pos _
  have div : x i ∣ (D:ℤ) := by
    rw [← mul_one (D:ℤ), ← ht,dotProduct,mul_sum]
    apply dvd_sum
    intro j hj
    obtain ⟨l,hl⟩ := (show q j ∣ D from dvd_prod_of_mem q hj)
    rw [hl,Nat.cast_mul,show (q j:ℤ)*l*(x j*t j) = (q j*x j)*(l*t j) by ring]
    exact dvd_mul_of_dvd_left (denominator_dvd _ _ hnz) _
  have lb := h.trans (Int.natAbs_le_of_dvd_ne_zero div (by exact_mod_cast dp.ne'))
  rw [Int.natAbs_natCast] at lb
  obtain ⟨j,hj,hmax⟩ := exists_max_image (univ.erase i) q
    (by apply card_pos.mp; simp)
  refine ⟨i,j,(mem_erase.mp hj).1.symm,hnz,lb.trans ?_⟩
  unfold D
  rw [← mul_prod_erase _ q (mem_univ i),qi,one_mul]
  calc
    _ ≤ ∏ _k ∈ univ.erase i, q j := prod_le_prod' (fun k hk => hmax k hk)
    _ = _ := by rw [prod_const];simp [q]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L103-L118 (via LTS Wiki)
lemma minors (y z : Fin 3 → ℤ) (i j : Fin 3) (hne : i ≠ j)
    (hi : crossProduct y z i ≠ 0) :
    ∃ l, i ≠ l ∧ j ≠ l ∧ y j*z l-y l*z j ≠ 0 ∧
      crossProduct y z i * (y i*z l-y l*z i) =
        -crossProduct y z j * (y j*z l-y l*z j) := by
  obtain ⟨l,hil,hjl⟩ : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  refine ⟨l,hil,hjl,?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals
    simp [crossProduct] at hi ⊢
    constructor
    · intro he
      apply hi
      linarith
    · ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L120-L127 (via LTS Wiki)
lemma two_rows (u v a b c d : ℚ) (h : a*d-b*c ≠ 0) (p : ℚ)
    (hp : u*d-v*c = p*(a*d-b*c)) :
    ∃ s t f g q : ℚ, s*a+t*b=1 ∧ f*a+g*b=0 ∧ s*c+t*d=0 ∧ f*c+g*d=1 ∧
      s*u+t*v=p ∧ f*u+g*v=q := by
  refine ⟨d/(a*d-b*c), -c/(a*d-b*c), -b/(a*d-b*c), a/(a*d-b*c),
    -b/(a*d-b*c)*u+a/(a*d-b*c)*v,?_,?_,?_,?_,?_,rfl⟩
  all_goals rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff h]
  all_goals first | ring1 | linarith only [hp]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L129-L135 (via LTS Wiki)
lemma affine_eval {m : ℕ} (j : Fin m) (s t f g a b p q : ℚ)
    (hp : s*a+t*b=p) (hq : f*a+g*b=q) :
    (C s + C f * X j) * C a + (C t + C g * X j) * C b =
      C p + C q * X j := by
  rw [← hp,← hq]
  simp only [map_add,map_mul]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L137-L155 (via LTS Wiki)
lemma graph {m : ℕ} (r : Fin m) (y z : Fin 3 → ℤ)
    (i j : Fin 3) (hne : i ≠ j) (hi : crossProduct y z i ≠ 0) :
    ∃ (l : Fin 3) (s t : MvPolynomial (Fin m) ℚ) (q : ℚ),
      (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧
      (s*C (y j:ℚ)+t*C (z j:ℚ) = 1 ∧ s*C (y l:ℚ)+t*C (z l:ℚ) = X r) ∧
      s*C (y i:ℚ)+t*C (z i:ℚ) = C (-(crossProduct y z j : ℚ)/crossProduct y z i) + C q * X r := by
  obtain ⟨l,hil,hjl,hn,he⟩ := minors y z i j hne hi
  let p := -(crossProduct y z j : ℚ)/crossProduct y z i
  have hn' : (y j:ℚ)*z l-z j*y l ≠ 0 := by rw [mul_comm (z j:ℚ)];exact_mod_cast hn
  have hp : (y i:ℚ)*z l-z i*y l=p*((y j:ℚ)*z l-z j*y l) := by
    unfold p
    rw [div_mul_eq_mul_div,eq_div_iff (by exact_mod_cast hi),mul_comm (z i:ℚ),
      mul_comm (z j:ℚ),mul_comm _ (crossProduct y z i:ℚ)]
    exact_mod_cast he
  obtain ⟨s,t,f,g,q,h1,h2,h3,h4,h5,h6⟩ := two_rows _ _ _ _ _ _ hn' p hp
  refine ⟨l,C s+C f*X r,C t+C g*X r,q,⟨hne,hil,hjl⟩,⟨?_,?_⟩,?_⟩
  · simpa only [map_one,map_zero,zero_mul,add_zero,zero_add,one_mul] using affine_eval r _ _ _ _ _ _ _ _ h1 h2
  · simpa only [map_one,map_zero,zero_mul,add_zero,zero_add,one_mul] using affine_eval r _ _ _ _ _ _ _ _ h3 h4
  · simpa only [p] using affine_eval r _ _ _ _ _ _ _ _ h5 h6

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L158-L166 (via LTS Wiki)
lemma first_layer {m : ℕ} (s : Finset (Fin m →₀ ℕ)) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ f : (Fin m →₀ ℕ) → MvPolynomial (Fin m) ℚ,
      coeff a (∑ b ∈ s, monomial b 1 * f b) = constantCoeff (f a) := by
  obtain ⟨a,ha,hl⟩ := Finset.exists_minimalFor id s hs
  refine ⟨a,ha,fun f => ?_⟩
  rw [coeff_sum, sum_eq_single_of_mem a ha]
  · rw [coeff_monomial_mul',if_pos le_rfl,tsub_self,one_mul,constantCoeff_eq]
  · intro b hb hba
    rw [coeff_monomial_mul',if_neg (fun e => hba (le_antisymm e (hl hb e)))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L168-L177 (via LTS Wiki)
lemma shear_constant {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (p q : Fin m → ℚ)
    (e : Fin m →₀ ℕ) :
    constantCoeff (coeff e (aeval (fun i => X i + C (C (p i) + C (q i) * X i)) P)) =
      coeff e (aeval (fun i => X i + C (p i)) P) := by
  rw [← coeff_map]
  have h : (MvPolynomial.map (constantCoeff : MvPolynomial (Fin m) ℚ →+* ℚ)).comp
        (aeval (R:=ℤ) (fun i => X i + C (C (p i) + C (q i) * X i))).toRingHom =
      (aeval (R:=ℤ) (fun i => X i + C (p i))).toRingHom := by
    ext <;> simp
  exact congrArg (coeff e) (DFunLike.congr_fun h P)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L179-L193 (via LTS Wiki)
lemma low_layer {m : ℕ} (S : Finset (Fin m →₀ ℕ)) (hs : S.Nonempty)
    (A : (Fin m →₀ ℕ) → MvPolynomial (Fin m) ℤ) (p q : Fin m → ℚ)
    (n : Fin m → ℕ) (D : ℕ)
    (hv : ∀ e : Fin m →₀ ℕ, 100000 * ∑ i, n i * e i < D →
        ∑ a ∈ S, monomial a 1 * coeff e
          (aeval (fun i => X i + C (C (p i) + C (q i) * X i)) (A a)) = 0) :
    ∃ a ∈ S, ∀ e ∈ (aeval (fun i => X i + C (p i)) (A a)).support,
      D ≤ 100000 * ∑ i, n i * e i := by
  obtain ⟨a,ha,hmin⟩ := first_layer S hs
  refine ⟨a,ha,fun e he => ?_⟩
  by_contra! h
  have eq := hmin (fun b => coeff e
    (aeval (fun i => X i + C (C (p i) + C (q i) * X i)) (A b)))
  rw [hv e h,coeff_zero,shear_constant] at eq
  exact (mem_support_iff.mp he) eq.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L198-L232 (via LTS Wiki)
lemma balanced {m : ℕ} (n d : Fin m → ℕ) (D B : ℕ)
    (hD : 0 < D)
    (hn : ∀ i, 2*B*m+1 ≤ n i)
    (hg : ∀ i j, i < j → B*n i ≤ n j)
    (hd : ∀ i, d i*n i = D)
    (p : Fin m → ℚ) (hp : ∀ i, 2^n i ≤ (p i).den^2) :
    (∀ i, 0 < d i) ∧ (∀ i j, i < j → B*d j ≤ d i) ∧
    (∀ i, 2^(B*∑ j, d j) < (p i).den ^ d i) := by
  have dp : ∀ i, 0 < d i := fun i =>
    Nat.pos_of_ne_zero (fun e => by have hh := hd i;rw [e,zero_mul] at hh;omega)
  refine ⟨dp,?_,?_⟩
  · intro i j h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n i by have := hn i;omega)
    rw [hd,show B*d j*n i=d j*(B*n i) by ring]
    exact (Nat.mul_le_mul_left _ (hg i j h)).trans_eq (hd j)
  · intro i
    have h : (2*B*m+1) * (∑ j, d j) ≤ m*D := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _j : Fin m, D := sum_le_sum fun j _ =>
          (Nat.mul_le_mul_right _ (hn j)).trans_eq ((Nat.mul_comm _ _).trans (hd j))
        _ = _ := by simp
    have hs : 0 < ∑ j, d j := sum_pos (fun j _ => dp j) ⟨i,mem_univ _⟩
    have hlt : B*(∑ j, d j)*2 < D := by
      apply Nat.lt_of_mul_lt_mul_left (a:=m)
      rw [add_mul,one_mul] at h
      rw [show m*(B*(∑ j, d j)*2) = 2*B*m*(∑ j, d j) by ring]
      omega
    apply lt_of_not_ge
    intro hn'
    have hw := Nat.pow_le_pow_left hn' 2
    have hu := Nat.pow_le_pow_left (hp i) (d i)
    rw [← pow_mul,Nat.mul_comm (n i),hd,← pow_mul,Nat.mul_comm 2] at hu
    rw [← pow_mul,← pow_mul] at hw
    exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hlt).not_ge (hu.trans hw)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L234-L248 (via LTS Wiki)
lemma low_weight {m : ℕ} (n d : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hd : ∀ i, d i*n i = D) (e : Fin m →₀ ℕ)
    (he : (∑ i, (e i:ℝ) / (d i:ℝ)) < 1/100000) :
    100000 * ∑ i, n i * e i < D := by
  have hd' (i) : (d i:ℝ) * (n i:ℝ) = D := by exact_mod_cast hd i
  have dp : (0:ℝ) < D := by exact_mod_cast hD
  have eq : (∑ i, (e i:ℝ) / (d i:ℝ)) * D = ∑ i, (n i:ℝ) * (e i:ℝ) := by
    rw [sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    have h : (d i:ℝ) ≠ 0 := left_ne_zero_of_mul ((hd' i).trans_ne dp.ne')
    rw [← hd' i, ← mul_assoc, div_mul_cancel₀ _ h, mul_comm]
  have h := mul_lt_mul_of_pos_right he dp
  rw [eq] at h
  have h' : (100000:ℝ) * ∑ i, (n i:ℝ) * (e i:ℝ) < D := by linarith
  exact_mod_cast h'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L250-L256 (via LTS Wiki)
lemma log_width (n : ℕ) (U : ℝ) (h : 1 ≤ U) (hh : U ≤ ((2:ℝ)^n)^2166) :
    0 ≤ logb 2 U ∧ logb 2 U ≤ 2166*n := by
  refine ⟨logb_nonneg (by norm_num) h,
    (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith) hh).trans_eq ?_⟩
  rw [← pow_mul, ← Real.rpow_natCast,logb_rpow (by norm_num) (by norm_num)]
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L258-L270 (via LTS Wiki)
lemma unscale (n : ℕ) (k j : Fin 3) (x y b : ℝ)
    (hy : |y| ≤ if j=k then 1/((2:ℝ)^n)^2 else 2)
    (he : x = y*2^b) :
    |x| ≤ 2 * 2^(b - if j=k then 2*(n:ℝ) else 0) := by
  rw [he,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^b)]
  split_ifs at hy ⊢
  · rw [Real.rpow_sub (by norm_num),show 2*(n:ℝ) = (↑(n*2:ℕ):ℝ) by push_cast;ring,
      Real.rpow_natCast,pow_mul]
    apply (mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ)≤2^b)).trans
    rw [one_div, inv_mul_eq_div]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [sub_zero]
    gcongr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L272-L289 (via LTS Wiki)
lemma rows (U V : ℝ) (hu : 0 < U) (hv : 0 < V) (dual : Bool)
    (x : Fin 3 → ℤ) :
    let F := if dual then
        ![((x 0:ℝ)+x 2*(1/√2))*U, ((x 1:ℝ)+x 2*(1/√3))*V, -(x 2:ℝ)/(U*V)]
      else ![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*(1/√2)+x 1*(1/√3)-x 2)*(U*V)]
    let G := if dual then
        ![(x 0:ℝ)+x 2*(1/√2), (x 1:ℝ)+x 2*(1/√3), -(x 2:ℝ)]
      else ![(x 0:ℝ), (x 1:ℝ), x 0*(1/√2)+x 1*(1/√3)-x 2]
    let a := logb 2 U
    let b := logb 2 V
    let v := if dual then ![-a,-b,a+b] else ![a,b,-(a+b)]
    ∀ j, G j = F j * 2^(v j) := by
  have u : (2:ℝ)^logb 2 U = U := rpow_logb (by norm_num) (by norm_num) hu
  have v : (2:ℝ)^logb 2 V = V := rpow_logb (by norm_num) (by norm_num) hv
  intro F G a b w j
  cases dual <;> fin_cases j <;>
    simp [G,F,w,a,b,Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      Real.rpow_add (by norm_num : (0:ℝ)<2),u,v] <;> field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L293-L327 (via LTS Wiki)
lemma weights (n : ℕ) (U V : ℝ) (dual : Bool) (k : Fin 3)
    (hu : 1 ≤ U) (hu' : U ≤ ((2:ℝ)^n)^2166)
    (hv : 1 ≤ V) (hv' : V ≤ ((2:ℝ)^n)^2166) :
    let F := fun x : Fin 3 → ℤ =>
      if dual then
        ![((x 0:ℝ)+x 2*(1/√2))*U, ((x 1:ℝ)+x 2*(1/√3))*V, -(x 2:ℝ)/(U*V)]
      else ![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*(1/√2)+x 1*(1/√3)-x 2)*(U*V)]
    let G := fun x : Fin 3 → ℤ =>
      if dual then
        ![(x 0:ℝ)+x 2*(1/√2), (x 1:ℝ)+x 2*(1/√3), -(x 2:ℝ)]
      else ![(x 0:ℝ), (x 1:ℝ), x 0*(1/√2)+x 1*(1/√3)-x 2]
    ∃ w : Fin 3 → ℝ, (∀ j, |w j| ≤ 4334*n) ∧ (∑ j, w j) = -2*n ∧
      ∀ x j, |F x j| ≤ (if j=k then 1/((2:ℝ)^n)^2 else 2) →
        |G x j| ≤ 2*2^(w j) := by
  intro F G
  let a := logb 2 U
  let b := logb 2 V
  let v := if dual then ![-a,-b,a+b] else ![a,b,-(a+b)]
  have hz : ∑ j, v j = 0 := by
    cases dual <;> simp [v,Fin.sum_univ_three]
    ring
  have hbound (j) : |v j| ≤ 4332*(n:ℝ) := by
    have ha := log_width n U hu hu'
    have hb := log_width n V hv hv'
    rw [abs_le]
    cases dual <;> fin_cases j <;> simp [v,a,b] <;> constructor <;> linarith
  refine ⟨fun j => v j - if j=k then 2*(n:ℝ) else 0, ?_, ?_, ?_⟩
  · intro j
    have h := abs_le.mp (hbound j)
    dsimp only
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  · rw [sum_sub_distrib,hz]
    simp
  · intro x j h
    exact unscale n k j _ _ (v j) h (rows U V (by linarith) (by linarith) dual x j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L330-L343 (via LTS Wiki)
lemma exponent_set {m : ℕ} (d : Fin m → ℕ) :
    ∃ E : Finset (Fin m → Fin 3 → ℕ), ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i := by
  let T := Fintype.piFinset (fun i : Fin m =>
    Fintype.piFinset (fun _ : Fin 3 => range (d i+1)))
  refine ⟨T.filter (fun e => ∀ i, ∑ j, e i j = d i),fun e => ?_⟩
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  intro he
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Fintype.mem_piFinset.mpr
  intro j
  exact mem_range.mpr (Nat.lt_succ_of_le
    ((single_le_sum (f:=e i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq (he i)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L347-L389 (via LTS Wiki)
lemma zero_mixed {m : ℕ} (d : Fin m → ℕ)
    (E : Finset (Fin m → Fin 3 → ℕ)) (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (w : Fin m → Fin 3 → ℝ) (D : ℕ)
    (hs : ∀ i, (∑ j, w i j) * d i = -2 * D)
    (i k : Fin m) (hik : i ≠ k) :
    let f := fun i (e : Fin m → Fin 3 → ℕ) => 3*(∑ j, w i j * e i j) + 2*D
    ∑ e ∈ E, f i e * f k e = 0 := by
  intro f
  let T := fun (a : Fin 3) (e : Fin m → Fin 3 → ℕ) (l : Fin m) (j : Fin 3) =>
    if l=i then e l (j+a) else e l j
  have mem (a : Fin 3) (e) (he : e ∈ E) : T a e ∈ E := by
    apply (hE _).mpr
    intro l
    by_cases hl : l=i
    · simp only [T,if_pos hl]
      exact (Equiv.sum_comp (Equiv.addRight a) (e l)).trans ((hE e).mp he l)
    · simp only [T,if_neg hl]
      exact (hE e).mp he l
  have inv (a : Fin 3) (e) : T (-a) (T a e) = e := by
    funext l j
    by_cases hl : l=i <;> simp [T,hl]
  have rotate (a : Fin 3) :
      ∑ e ∈ E, f i e * f k e = ∑ e ∈ E, f i (T a e) * f k e := by
    symm
    apply sum_nbij' (T a) (T (-a)) (mem _) (mem _) (fun e _ => inv a e)
      (fun e _ => by simpa using inv (-a) e)
    intro e _
    have h : f k (T a e) = f k e := by simp only [f,T,if_neg hik.symm]
    rw [h]
  have center (e) (he : e ∈ E) : ∑ a : Fin 3, f i (T a e) = 0 := by
    have cycle (j : Fin 3) : ∑ a : Fin 3, (e i (j+a):ℝ) = d i := by
      exact_mod_cast (Equiv.sum_comp (Equiv.addLeft j) (e i)).trans ((hE e).mp he i)
    unfold f
    simp only [T,if_true,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [sum_comm]
    simp_rw [← mul_sum,cycle,← sum_mul,hs]
    norm_num
    ring
  have h : ∑ _a : Fin 3, ∑ e ∈ E, f i e * f k e = 0 := by
    rw [sum_congr rfl (fun a _ => rotate a),sum_comm]
    exact sum_eq_zero fun e he => by rw [← sum_mul,center e he,zero_mul]
  simpa using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L391-L406 (via LTS Wiki)
lemma second_moment {α : Type} {m : ℕ} (E : Finset α) (f : Fin m → α → ℝ)
    (D : ℝ) (h : ∀ i, ∀ e ∈ E, |f i e| ≤ 13004*D)
    (hz : ∀ i k, i ≠ k → ∑ e ∈ E, f i e*f k e = 0) :
    ∑ e ∈ E, (∑ i, f i e)^2 ≤ (m:ℝ)*E.card*(13004*D)^2 := by
  have diagonal (i : Fin m) :
      (∑ k, ∑ e ∈ E, f i e*f k e) ≤ (E.card:ℝ)*(13004*D)^2 := by
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => hz i k hk.symm)]
    refine (sum_le_card_nsmul E _ ((13004*D)^2) (fun e he => ?_)).trans_eq (by simp)
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i e he) _
  simp_rw [sq (∑ i, f i _),sum_mul_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ (E.card*(13004*D)^2) (fun i _ => ?_)).trans_eq ?_
  · rw [sum_comm]
    exact diagonal i
  · simp [mul_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L408-L430 (via LTS Wiki)
lemma tail_card {α : Type} {m : ℕ} (E T : Finset α) (ht : T ⊆ E) (f : Fin m → α → ℝ)
    (D : ℝ) (hd : 0 < D) (hm : (8:ℝ)*13004^2 ≤ m)
    (hb : ∀ e ∈ T, (m:ℝ)*D ≤ ∑ i, f i e)
    (h : ∑ e ∈ E, (∑ i, f i e)^2 ≤ (m:ℝ)*E.card*(13004*D)^2) :
    8*T.card ≤ E.card := by
  have lo : (T.card:ℝ)*((m:ℝ)*D)^2 ≤ (m:ℝ)*E.card*(13004*D)^2 := by
    calc
      _ = ∑ _e ∈ T, ((m:ℝ)*D)^2 := by simp
      _ ≤ ∑ e ∈ T, (∑ i, f i e)^2 :=
        sum_le_sum fun e he => pow_le_pow_left₀ (by positivity) (hb e he) _
      _ ≤ ∑ e ∈ E, (∑ i, f i e)^2 :=
        sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := h
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by norm_num) hm
  have h' : 8*(T.card:ℝ) ≤ E.card := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((m:ℝ)*D)^2 by positivity)
    calc
      _ = 8*((T.card:ℝ)*((m:ℝ)*D)^2) := by ring
      _ ≤ 8*((m:ℝ)*E.card*(13004*D)^2) := by gcongr
      _ = 8*13004^2*((m:ℝ)*E.card*D^2) := by ring
      _ ≤ (m:ℝ)*((m:ℝ)*E.card*D^2) := by gcongr
      _ = _ := by ring
  exact_mod_cast h'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L432-L461 (via LTS Wiki)
lemma count_bad {m : ℕ} (hm : (8:ℝ)*13004^2 ≤ m)
    (n d : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (hd : ∀ i, d i*n i=D)
    (w : Fin m → Fin 3 → ℝ) (hw : ∀ i j, |w i j| ≤ 4334*n i)
    (hw' : ∀ i, (∑ j, w i j) = -2*n i) :
    ∃ E : Finset (Fin m → Fin 3 → ℕ), (∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) ∧
      8*(E.filter (fun e => -(m:ℝ)*D < 3*∑ i, ∑ j, w i j*e i j)).card ≤ E.card := by
  obtain ⟨E,hE⟩ := exponent_set d
  let f := fun i (e : Fin m → Fin 3 → ℕ) => 3*(∑ j, w i j * e i j) + 2*D
  have hnd (i) : (n i:ℝ) * d i = D := by rw [mul_comm];exact_mod_cast hd i
  have hs (i) : (∑ j, w i j)*d i = -2*D := by rw [hw',mul_assoc,hnd]
  have hbound (i) (e) (he : e ∈ E) : |f i e| ≤ 13004*D := by
    have hsum : ∑ j, (e i j:ℝ) = d i := by exact_mod_cast (hE e).mp he i
    have hwgt : |∑ j, w i j * e i j| ≤ 4334*D := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j, 4334*(n i:ℝ)*e i j := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (e i j))]
          exact mul_le_mul_of_nonneg_right (hw i j) (by positivity)
        _ = _ := by rw [← mul_sum,hsum,mul_assoc,hnd]
    unfold f
    rw [abs_le] at hwgt ⊢
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) D]
  refine ⟨E,hE,tail_card E _ (filter_subset _ _) f D (by positivity) hm ?_
    (second_moment E f D hbound (zero_mixed d E hE w D hs))⟩
  intro e he
  have hh := (mem_filter.mp he).2
  unfold f
  rw [sum_add_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L465-L492 (via LTS Wiki)
lemma multiply_entry (a b : ℝ) (ha : a^2 = 1/2) (hb : b^2 = 1/3)
    (x : ℝ) (hx : x = 0 ∨ x = 1 ∨ x = -1 ∨ x = a ∨ x = b)
    (u : Fin 4 → ℤ) (B : ℕ) (hu : ∀ j, (u j).natAbs ≤ B) :
    let r := ![(1:ℝ),a,b,a*b]
    ∃ v : Fin 4 → ℤ, (∀ j, (v j).natAbs ≤ 6*B) ∧
      6*x*(∑ j, (u j:ℝ)*r j) = ∑ j, (v j:ℝ)*r j := by
  intro r
  have h (c : ℤ) (i : Fin 4) (hc : c.natAbs ≤ 6) : (c*u i).natAbs ≤ 6*B := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hc (hu i)
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by simp,by simp⟩
  · refine ⟨fun j => 6*u j,fun j => h _ _ (by decide),?_⟩
    rw [mul_one,mul_sum]
    exact sum_congr rfl fun j _ => by push_cast;ring
  · refine ⟨fun j => -6*u j,fun j => h _ _ (by decide),?_⟩
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by push_cast;ring
  · refine ⟨![3*u 1,6*u 0,3*u 3,6*u 2],?_,?_⟩
    · intro j
      fin_cases j <;> exact h _ _ (by decide)
    simp [r,Fin.sum_univ_succ]
    linear_combination 6*((u 1:ℝ)+(u 3:ℝ)*b)*ha
  · refine ⟨![2*u 2,2*u 3,6*u 0,6*u 1],?_,?_⟩
    · intro j
      fin_cases j <;> exact h _ _ (by decide)
    simp [r,Fin.sum_univ_succ]
    linear_combination 6*((u 2:ℝ)+(u 3:ℝ)*a)*hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L494-L515 (via LTS Wiki)
lemma product_entries {α : Type} (s : Finset α)
    (a b : ℝ) (ha : a^2 = 1/2) (hb : b^2 = 1/3)
    (x : α → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1 ∨ x i = a ∨ x i = b) :
    let r := ![(1:ℝ),a,b,a*b]
    ∃ v : Fin 4 → ℤ, (∀ j, (v j).natAbs ≤ 6^s.card) ∧
      6^s.card * (∏ i ∈ s, x i) = ∑ j, (v j:ℝ)*r j := by
  intro r
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨![1,0,0,0],?_,?_⟩
    · intro j; fin_cases j <;> simp
    · simp [r,Fin.sum_univ_succ]
  | @insert i s hi ih =>
    obtain ⟨u,hu,e⟩ := ih
    obtain ⟨v,hv,f⟩ := multiply_entry a b ha hb (x i) (hx i) u _ hu
    refine ⟨v,?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ']
      exact hv
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi]
    refine Eq.trans ?_ f
    rw [← e]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L516-L530 (via LTS Wiki)
lemma involution (a b : ℝ) (dual : Bool) :
    let G := fun x : Fin 3 → ℝ =>
      if dual then ![x 0+x 2*a,x 1+x 2*b,-x 2]
      else ![x 0,x 1,x 0*a+x 1*b-x 2]
    ∃ A : Fin 3 → Fin 3 → ℝ,
      (∀ j k, A j k = 0 ∨ A j k = 1 ∨ A j k = -1 ∨ A j k = a ∨ A j k = b) ∧
      ∀ x j, x j = ∑ k, A j k * G x k := by
  intro G
  cases dual
  · refine ⟨![![1,0,0],![0,1,0],![a,b,-1]],?_,?_⟩
    · intro j k; fin_cases j <;> fin_cases k <;> simp
    · intro x j; fin_cases j <;> simp [G,Fin.sum_univ_three]; ring
  · refine ⟨![![1,0,a],![0,1,b],![0,0,-1]],?_,?_⟩
    · intro j k; fin_cases j <;> fin_cases k <;> simp
    · intro x j; fin_cases j <;> simp [G,Fin.sum_univ_three] <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L532-L580 (via LTS Wiki)
lemma words {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) (a : E) :
    let T := Σ i : Fin m, Σ j : Fin 3, Fin (a.val i j)
    Fintype.card T = ∑ i, d i ∧
    (∀ x : Fin m → Fin 3 → ℝ, (∏ i, ∏ j, x i j ^ a.val i j) =
      ∏ t : T, x t.1 t.2.1) ∧
    ∃ f : (T → Fin 3) → E, ∀ u (x : Fin m → Fin 3 → ℝ),
      (∏ t : T, x t.1 (u t)) = ∏ i, ∏ j, x i j ^ (f u).val i j := by
  intro T
  have ha := (hE _).mp a.property
  refine ⟨?_,?_,?_⟩
  · simp [T,Fintype.card_sigma,ha]
  · intro x
    simp [T,Fintype.prod_sigma]
  let b := fun (u : T → Fin 3) (i : Fin m) (j : Fin 3) =>
    ∑ t : T, if t.1=i ∧ u t=j then 1 else (0:ℕ)
  have mem (u) : b u ∈ E := by
    apply (hE _).mpr
    intro i
    unfold b
    rw [sum_comm]
    have he (t : T) :
        (∑ j : Fin 3, if t.1=i ∧ u t=j then 1 else (0:ℕ)) = if t.1=i then 1 else 0 := by
      by_cases h : t.1=i <;> simp [h]
    simp_rw [he]
    unfold T
    rw [Fintype.sum_sigma]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [Fintype.card_sigma,ha]
    · intro l _ hl
      simp [hl]
  refine ⟨fun u => ⟨b u,mem u⟩,fun u x => ?_⟩
  change _ = ∏ i, ∏ j, x i j ^ b u i j
  unfold b
  simp_rw [← prod_pow_eq_pow_sum]
  have swap (i : Fin m) :
      (∏ j, ∏ t : T, x i j ^ (if t.1=i ∧ u t=j then 1 else (0:ℕ))) =
        ∏ t : T, ∏ j, x i j ^ (if t.1=i ∧ u t=j then 1 else (0:ℕ)) := prod_comm
  simp_rw [swap]
  rw [prod_comm]
  apply prod_congr rfl
  intro t _
  rw [prod_eq_single_of_mem t.1 (mem_univ _)]
  · rw [prod_eq_single_of_mem (u t) (mem_univ _)]
    · simp
    · intro j _ hj
      simp [hj.symm]
  · intro i _ hi
    simp [hi.symm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L582-L607 (via LTS Wiki)
lemma reindex_words {β α : Type} [Fintype α] [Fintype β] (f : α → β)
    (c : α → Fin 4 → ℤ) (r : Fin 4 → ℝ) (B : ℕ)
    (h : ∀ a j, (c a j).natAbs ≤ B) :
    ∃ L : β → Fin 4 → ℤ, (∀ b j, (L b j).natAbs ≤ Fintype.card α * B) ∧
      ∀ M : β → ℝ, ∑ a, (∑ j, (c a j:ℝ)*r j)*M (f a) =
        ∑ b, (∑ j, (L b j:ℝ)*r j)*M b := by
  let U := fun b => univ.filter (fun a => f a = b)
  refine ⟨fun b j => ∑ a ∈ U b, c a j, ?_,fun M => ?_⟩
  · intro b j
    have h' : |∑ a ∈ U b, c a j| ≤ ((Fintype.card α:ℤ)*B) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ U b, (B:ℤ) := sum_le_sum fun a _ =>
          by rw [← Int.natCast_natAbs]; exact_mod_cast h a j
        _ = ((U b).card:ℤ)*B := by simp
        _ ≤ _ := by gcongr;exact card_le_univ _
    rw [← Int.natCast_natAbs] at h'
    exact_mod_cast h'
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl fun b _ => ?_
  change (∑ a ∈ U b, (∑ j, (c a j:ℝ)*r j)*M (f a)) =
    (∑ j, (↑(∑ a ∈ U b, c a j):ℝ)*r j)*M b
  push_cast
  simp_rw [sum_mul]
  rw [sum_comm (s:=univ) (t:=U b)]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L609-L650 (via LTS Wiki)
lemma expand_one {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) (dual : Fin m → Bool) (a : E) :
    let S := ∑ i, d i
    let r := fun j => ![(1:ℝ),1/√2,1/√3,1/√2*(1/√3)] j / 6^S
    let G := fun (i : Fin m) (x : Fin 3 → ℝ) =>
      if dual i then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    let M := fun (a : E) (x : Fin m → Fin 3 → ℝ) => ∏ i, ∏ j, x i j ^ a.val i j
    ∃ L : E → Fin 4 → ℤ, (∀ b j, (L b j).natAbs ≤ 18^S) ∧
      ∀ x, M a x = ∑ b, (∑ j, (L b j:ℝ)*r j)*M b (fun i => G i (x i)) := by
  intro S r G M
  let T := Σ i : Fin m, Σ j : Fin 3, Fin (a.val i j)
  obtain ⟨hc,hx,f,hf⟩ := words d E hE a
  change Fintype.card T = S at hc
  choose A hA hrow using fun i => involution (1/√2) (1/√3) (dual i)
  let g := fun (t : T) k => A t.1 t.2.1 k
  have ha : ((1:ℝ)/√2)^2=1/2 := by rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  have hb : ((1:ℝ)/√3)^2=1/3 := by rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  have word (u : T → Fin 3) : ∃ c : Fin 4 → ℤ, (∀ j, (c j).natAbs ≤ 6^S) ∧
      (∏ t, g t (u t)) = ∑ j, (c j:ℝ) * r j := by
    obtain ⟨c,hc',e⟩ := product_entries univ _ _ ha hb
      (fun t : T => g t (u t)) (fun t => hA _ _ _)
    rw [card_univ,hc] at hc' e
    refine ⟨c,hc',?_⟩
    unfold r
    simp_rw [← mul_div_assoc _ _ ((6:ℝ)^S),← sum_div]
    rw [eq_div_iff (by positivity),mul_comm]
    exact e
  choose c hcoeff eq using word
  obtain ⟨L,hL,he⟩ := reindex_words f c r _ hcoeff
  refine ⟨L,fun b j => (hL b j).trans_eq ?_,fun x => ?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,hc,← mul_pow]
    rfl
  rw [← he]
  have row (t : T) : x t.1 t.2.1 = ∑ k, g t k * G t.1 (x t.1) k :=
    hrow t.1 _ _
  unfold M
  rw [hx x]
  simp_rw [row]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_mul_distrib, eq u,hf u (fun i => G i (x i))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L651-L680 (via LTS Wiki)
lemma basis_change :
  ∀ (m : ℕ) (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ)),
    (∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) →
    ∀ dual : Fin m → Bool,
    let G := fun (i : Fin m) (x : Fin 3 → ℝ) =>
      if dual i then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    let M := fun (a : E) (x : Fin m → Fin 3 → ℝ) => ∏ i, ∏ j, x i j ^ a.val i j
    ∃ (L : E → E → Fin 4 → ℤ) (r : Fin 4 → ℝ),
      (∀ b a j, (L b a j).natAbs ≤ 18^(∑ i, d i)) ∧ (∀ j, |r j| ≤ 4) ∧
      ∀ a x, M a x = ∑ b, (∑ j, (L b a j:ℝ)*r j)*M b (fun i => G i (x i)) := by
  intro m d E hE dual G M
  let S := ∑ i, d i
  let r := fun j => ![(1:ℝ),1/√2,1/√3,1/√2*(1/√3)] j / 6^S
  choose L hL eval using expand_one d E hE dual
  refine ⟨fun b a => L a b,r,fun b a j => hL a b j,?_,eval⟩
  intro j
  have h6 : (1:ℝ) ≤ 6^S := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ)/√2 ≤ 1 := (div_le_one (by positivity)).mpr (by norm_num)
  have h3 : (1:ℝ)/√3 ≤ 1 := (div_le_one (by positivity)).mpr (by norm_num)
  have h : |![(1:ℝ),1/√2,1/√3,1/√2*(1/√3)] j| ≤ 1 := by
    fin_cases j
    · exact abs_one.le
    · exact (abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/√2)).le.trans h2
    · exact (abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/√3)).le.trans h3
    · exact (abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/√2*(1/√3))).le.trans
        (mul_le_one₀ h2 (by positivity) h3)
  unfold r
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 6^S),div_le_iff₀ (by positivity)]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L683-L752 (via LTS Wiki)
lemma siegel_lemma {M N : ℕ} (L : Fin M → Fin N → ℤ) (A B : ℕ)
    (hA : ∀ i j, (L i j).natAbs ≤ A)
    (hcard : (2 * N * A * B + 1) ^ M < (B + 1) ^ N) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ B) ∧
      ∀ i : Fin M, ∑ j : Fin N, L i j * x j = 0 := by
  classical
  -- Map `y : Fin N → Fin (B + 1)` to `Fin M → Fin (2 * N * A * B + 1)` by shifting by `N * A * B`.
  let S := N * A * B
  have hsum_bound : ∀ (y : Fin N → Fin (B + 1)) (i : Fin M),
      0 ≤ (∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ) ∧
      (∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ) < (2 * S + 1 : ℤ) := by
    intro y i
    have habs : (∑ j : Fin N, L i j * (y j : ℤ)).natAbs ≤ S := by
      calc (∑ j : Fin N, L i j * (y j : ℤ)).natAbs
          ≤ ∑ j : Fin N, (L i j * (y j : ℤ)).natAbs := by
            have := Finset.abs_sum_le_sum_abs (f := fun j : Fin N => L i j * (y j : ℤ)) Finset.univ
            exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using this)
        _ = ∑ j : Fin N, (L i j).natAbs * (y j : ℕ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ ∑ _j : Fin N, A * B := by
            refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hA i j) (Nat.lt_succ_iff.mp (y j).isLt)
        _ = N * (A * B) := by simp
        _ = S := by simp [S, mul_assoc]
    have hle1 : -(S : ℤ) ≤ ∑ j : Fin N, L i j * (y j : ℤ) := by
      have := neg_abs_le (∑ j : Fin N, L i j * (y j : ℤ))
      have h1 : |∑ j : Fin N, L i j * (y j : ℤ)| ≤ (S : ℤ) := by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr habs
      linarith
    have hle2 : ∑ j : Fin N, L i j * (y j : ℤ) ≤ (S : ℤ) := by
      have := le_abs_self (∑ j : Fin N, L i j * (y j : ℤ))
      have h1 : |∑ j : Fin N, L i j * (y j : ℤ)| ≤ (S : ℤ) := by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr habs
      linarith
    omega
  let f : (Fin N → Fin (B + 1)) → (Fin M → Fin (2 * S + 1)) := fun y i =>
    ⟨((∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ)).toNat, by
      have hb := hsum_bound y i
      omega⟩
  have hlt : Fintype.card (Fin M → Fin (2 * S + 1)) < Fintype.card (Fin N → Fin (B + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have h2S : 2 * S + 1 = 2 * N * A * B + 1 := by simp [S, mul_assoc]
    rw [h2S]
    exact hcard
  obtain ⟨y₁, y₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hne
    funext j
    have hj := hall j
    exact Fin.ext (by omega)
  · intro j
    dsimp only
    have h1 := (y₁ j).isLt
    have h2 := (y₂ j).isLt
    omega
  · intro i
    have hi : (f y₁ i).val = (f y₂ i).val := congrArg Fin.val (congrFun hfeq i)
    dsimp only [f] at hi
    have hb1 := hsum_bound y₁ i
    have hb2 := hsum_bound y₂ i
    have hsum_eq : ∑ j : Fin N, L i j * (y₁ j : ℤ) = ∑ j : Fin N, L i j * (y₂ j : ℤ) := by
      omega
    calc ∑ j : Fin N, L i j * ((y₁ j : ℤ) - (y₂ j : ℤ))
        = ∑ j : Fin N, (L i j * (y₁ j : ℤ) - L i j * (y₂ j : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin N, L i j * (y₁ j : ℤ)) - ∑ j : Fin N, L i j * (y₂ j : ℤ) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hsum_eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L755-L772 (via LTS Wiki)
lemma siegel_lemma_half {M N : ℕ} (L : Fin M → Fin N → ℤ) (A : ℕ)
    (hN : 0 < N) (hMN : 2 * M ≤ N) (hA : ∀ i j, (L i j).natAbs ≤ A) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ 2 * N * A + 1) ∧
      ∀ i : Fin M, ∑ j : Fin N, L i j * x j = 0 := by
  let B := 2 * N * A + 1
  apply siegel_lemma L A B hA
  have hB1 : 1 ≤ B := by omega
  have h1 : 2 * N * A * B + 1 ≤ B * B := by
    dsimp [B]
    nlinarith
  have h2 : (2 * N * A * B + 1) ^ M ≤ B ^ (2 * M) := by
    calc (2 * N * A * B + 1) ^ M
        ≤ (B * B) ^ M := Nat.pow_le_pow_left h1 M
      _ = (B ^ 2) ^ M := by rw [sq]
      _ = B ^ (2 * M) := by rw [← pow_mul]
  have h3 : B ^ (2 * M) ≤ B ^ N := Nat.pow_le_pow_right hB1 hMN
  have h4 : B ^ N < (B + 1) ^ N := Nat.pow_lt_pow_left (Nat.lt_succ_self B) (by omega)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L774-L792 (via LTS Wiki)
lemma card_exponents {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) :
    0 < Fintype.card E ∧ Fintype.card E ≤ 8^(∑ i, d i) := by
  have mem : (fun i => ![d i,0,0]) ∈ E := (hE _).mpr (by simp [Fin.sum_univ_three])
  refine ⟨Fintype.card_pos_iff.mpr ⟨_,mem⟩,?_⟩
  have small (e : E) (i : Fin m) (j : Fin 3) : e.val i j < 2^(d i) :=
    ((single_le_sum (f:=e.val i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq
      ((hE _).mp e.property i)).trans_lt Nat.lt_two_pow_self
  let f : E → ((i : Fin m) → Fin 3 → Fin (2^(d i))) :=
    fun e i j => ⟨e.val i j,small e i j⟩
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (funext fun i => funext fun j =>
      congrArg Fin.val (congrFun (congrFun h i) j))
  refine (Fintype.card_le_of_injective f inj).trans_eq ?_
  rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,Nat.mul_comm,pow_mul]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L794-L816 (via LTS Wiki)
lemma kernel_vector {α β : Type} [Fintype α] [Fintype β]
    (L : α → β → ℤ) (S : ℕ) (hs : 0 < S)
    (hm : 2*Fintype.card α ≤ Fintype.card β)
    (hn : 0 < Fintype.card β) (hn' : Fintype.card β ≤ 8^S)
    (h : ∀ i j, (L i j).natAbs ≤ 18^S) :
    ∃ x : β → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ 2^(20*S)) ∧
      ∀ i, ∑ j, L i j * x j = 0 := by
  let u := Fintype.equivFin α
  let v := Fintype.equivFin β
  obtain ⟨z,⟨j,hj⟩,hz,he⟩ := siegel_lemma_half (fun i j => L (u.symm i) (v.symm j))
    (18^S) hn hm (fun i j => h _ _)
  refine ⟨fun b => z (v b),⟨v.symm j,by simpa⟩,fun j => (hz _).trans ?_,?_⟩
  · have h1 : 1 ≤ Fintype.card β * 18^S := Nat.mul_pos hn (by positivity)
    calc
      _ ≤ 4*(8^S*18^S) := by nlinarith [Nat.mul_le_mul_right (18^S) hn']
      _ ≤ 4^S*(8^S*18^S) := Nat.mul_le_mul_right _ (le_self_pow₀ (by decide) hs.ne')
      _ = (4*(8*18))^S := by rw [mul_pow,mul_pow]
      _ ≤ (2^20)^S := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [pow_mul]
  · intro i
    have e := he (u i)
    rw [← Equiv.sum_comp v] at e
    simpa only [Equiv.symm_apply_apply] using e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L817-L854 (via LTS Wiki)
lemma transformed_bound {α : Type} [Fintype α] (S : ℕ) (hs : 0 < S)
    (hcard : Fintype.card α ≤ 8^S)
    (L : α → Fin 4 → ℤ) (hL : ∀ a j, (L a j).natAbs ≤ 18^S)
    (P : α → ℤ) (hP : ∀ a, (P a).natAbs ≤ 2^(20*S))
    (r : Fin 4 → ℝ) (hr : ∀ j, |r j| ≤ 4) :
    |∑ j, (↑(∑ a, L a j*P a):ℝ)*r j| ≤ 2^(32*S) := by
  have hsum (j : Fin 4) :
      |(↑(∑ a, L a j*P a):ℝ)| ≤ 8^S*(18^S*2^(20*S)) := by
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a : α, (18:ℝ)^S*2^(20*S) := by
        refine sum_le_sum fun a _ => ?_
        rw [abs_mul]
        have hl : |(L a j:ℝ)| ≤ 18^S := by
          have u : |L a j| ≤ (18:ℤ)^S := by rw [← Int.natCast_natAbs];exact_mod_cast hL a j
          exact_mod_cast u
        have hp : |(P a:ℝ)| ≤ 2^(20*S) := by
          have u : |P a| ≤ (2:ℤ)^(20*S) := by rw [← Int.natCast_natAbs];exact_mod_cast hP a
          exact_mod_cast u
        gcongr
      _ = (Fintype.card α:ℝ)*(18^S*2^(20*S)) := by simp
      _ ≤ _ := by gcongr; exact_mod_cast hcard
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 4, (8:ℝ)^S*(18^S*2^(20*S))*4 :=
      sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hsum j) (hr j) (abs_nonneg _) (by positivity)
    _ = 16*(8^S*(18^S*(2^20)^S)) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_mul]
      norm_num
      ring
    _ ≤ 16^S*(8^S*(18^S*(2^20)^S)) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hs.ne') (by positivity)
    _ = (16*(8*(18*2^20)))^S := by simp only [mul_pow]
    _ ≤ ((2:ℝ)^32)^S := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [pow_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L856-L868 (via LTS Wiki)
lemma rearrange {α γ : Type} [Fintype α]
    (M N : α → γ → ℝ) (L : α → α → Fin 4 → ℤ) (r : Fin 4 → ℝ)
    (he : ∀ a x, M a x = ∑ b, (∑ j, (L b a j:ℝ)*r j)*N b x)
    (P : α → ℤ) (x : γ) :
    ∑ a, (P a:ℝ)*M a x =
      ∑ b, (∑ j, (↑(∑ a, L b a j*P a):ℝ)*r j)*N b x := by
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  push_cast
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L871-L904 (via LTS Wiki)
lemma auxiliary {m : ℕ} (d : Fin m → ℕ) (hs : 0 < ∑ i, d i)
    (E : Finset (Fin m → Fin 3 → ℕ)) (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (w : Fin m → Fin 3 → ℝ) (D : ℕ) (dual : Fin m → Bool)
    (hcount : 8*(E.filter (fun e => -(m:ℝ)*D < 3*∑ i, ∑ j, w i j*e i j)).card ≤ E.card) :
    let G := fun (i : Fin m) (x : Fin 3 → ℝ) =>
      if dual i then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    let M := fun (a : E) (x : Fin m → Fin 3 → ℝ) => ∏ i, ∏ j, x i j ^ a.val i j
    ∃ (P : E → ℤ) (R : E → ℝ), (∃ a, P a ≠ 0) ∧
      (∀ a, (P a).natAbs ≤ 2^(20*∑ i, d i)) ∧ (∀ a, |R a| ≤ 2^(32*∑ i, d i)) ∧
      (∀ b, R b ≠ 0 → 3*(∑ i, ∑ j, w i j*b.val i j) ≤ -(m:ℝ)*D) ∧
      (∀ x, ∑ a, (P a:ℝ)*M a x = ∑ b, R b*M b (fun i => G i (x i))) := by
  intro G M
  let B := E.filter (fun e => -(m:ℝ)*D < 3*∑ i, ∑ j, w i j*e i j)
  let inc := fun b : B => (⟨b.val,(mem_filter.mp b.property).1⟩ : E)
  obtain ⟨L,r,hL,hr,he⟩ := basis_change m d E hE dual
  have hsize : 2*Fintype.card (B × Fin 4) ≤ Fintype.card E := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe]
    change 8*B.card ≤ E.card at hcount
    omega
  obtain ⟨hn,hc⟩ := card_exponents d E hE
  obtain ⟨P,hP,hp,hzero⟩ := kernel_vector
    (fun b : B × Fin 4 => fun a => L (inc b.1) a b.2) _ hs hsize hn hc
    (fun b a => hL _ _ _)
  refine ⟨P,fun b => ∑ j, (↑(∑ a, L b a j*P a):ℝ)*r j,hP,hp,
    fun b => transformed_bound _ hs hc (L b) (hL b) P hp r hr,?_,
    rearrange M (fun b x => M b (fun i => G i (x i))) L r he P⟩
  intro b hb
  by_contra! hh
  let bad : B := ⟨b.val,mem_filter.mpr ⟨b.property,hh⟩⟩
  apply hb
  refine sum_eq_zero fun j _ => ?_
  have h : ∑ a, L b a j*P a = 0 := hzero (bad,j)
  rw [h,Int.cast_zero,zero_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L909-L931 (via LTS Wiki)
lemma thin_degree {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (P : E → ℤ) (y z : Fin m → Fin 3 → ℤ) (I : Fin m → Fin 3) :
    let T := fun i j => C (y i j) * X (i,(0:Fin 3)) + C (z i j) * X (i,1)
      + if j=I i then X (i,2) else 0
    let Q := ∑ a : E, C (P a)*∏ i, ∏ j, T i j ^ a.val i j
    Q.totalDegree ≤ ∑ i, d i := by
  intro T Q
  have h (i j) : (T i j).totalDegree ≤ 1 := by
    unfold T
    refine (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans
      (max_le ((totalDegree_mul ..).trans ?_) ((totalDegree_mul ..).trans ?_))) ?_)
    · rw [totalDegree_C,totalDegree_X]
    · rw [totalDegree_C,totalDegree_X]
    · split_ifs <;> simp
  apply totalDegree_finsetSum_le
  intro a _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd ..).trans (sum_le_sum fun i _ => ?_)
  rw [← (hE _).mp a.property i]
  refine (totalDegree_finsetProd ..).trans (sum_le_sum fun j _ => ?_)
  exact (totalDegree_pow ..).trans (mul_le_of_le_one_right (Nat.zero_le _) (h i j))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L933-L961 (via LTS Wiki)
lemma thin_projection {m : ℕ} (P : MvPolynomial (Fin m × Fin 3) ℤ)
    (s t : Fin m → MvPolynomial (Fin m) ℚ) (e : Fin m →₀ ℕ) :
    let Y : Fin m × Fin 3 → MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ) :=
      fun p => ![C (s p.1),C (t p.1), X p.1] p.2
    coeff e (aeval Y P) ≠ 0 → ∃ u ∈ P.support, ∀ i, u (i,2) = e i := by
  intro Y
  by_contra! h
  obtain ⟨hne,hn⟩ := h
  apply hne
  rw [P.as_sum,map_sum,coeff_sum]
  refine sum_eq_zero fun u hu => ?_
  let v : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => u (i,2))
  have hv : v ≠ e := by
    obtain ⟨i,hi⟩ := hn u hu
    exact fun eq => hi (congrArg (fun w : Fin m →₀ ℕ => w i) eq)
  have id : (∏ i, (X i : MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ)) ^ u (i,2)) =
      monomial v 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_one,one_mul]
    rfl
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, show ∀ i, Y (i,2) = X i from fun _ => rfl,
    show ∀ i, Y (i,0) = C (s i) from fun _ => rfl,
    show ∀ i, Y (i,1) = C (t i) from fun _ => rfl]
  rw [prod_mul_distrib,id,← mul_assoc]
  have hC : (algebraMap ℤ (MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ))) (coeff u P) =
      C ((coeff u P : ℤ) : MvPolynomial (Fin m) ℚ) := by simp
  rw [hC]
  simp only [← map_pow,← map_mul,← map_prod]
  rw [C_mul_monomial,coeff_monomial,if_neg hv]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L963-L979 (via LTS Wiki)
lemma weight_product {m : ℕ} (d : Fin m → ℕ) (a : Fin m → Fin 3 → ℕ)
    (ha : ∀ i, ∑ j, a i j=d i) (D : ℕ) (w x : Fin m → Fin 3 → ℝ)
    (hw : 3*(∑ i, ∑ j, w i j*a i j) ≤ -(m:ℝ)*D)
    (h : ∀ i j, |x i j| ≤ 8*2^(w i j)) :
    |∏ i, ∏ j, x i j ^ a i j| ≤ (8:ℝ)^(∑ i, d i)*2^(-(m:ℝ)*D/3) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have aux (i) : |∏ j, x i j ^ a i j| ≤
      (8:ℝ)^d i * 2^(∑ j, w i j*a i j) := by
    rw [abs_prod,← ha i,← prod_pow_eq_pow_sum,Real.rpow_sum_of_pos h2,← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => ?_)
    rw [abs_pow,Real.rpow_mul_natCast h2.le,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
  rw [abs_prod]
  refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => aux i)).trans ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← Real.rpow_sum_of_pos h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith)) (by positivity)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L981-L1005 (via LTS Wiki)
lemma weight_total {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (D : ℕ) (w x : Fin m → Fin 3 → ℝ) (R : E → ℝ)
    (hr : ∀ a, |R a| ≤ 2^(32*∑ i, d i))
    (hw : ∀ a, R a ≠ 0 → 3*(∑ i, ∑ j, w i j*a.val i j) ≤ -(m:ℝ)*D)
    (h : ∀ i j, |x i j| ≤ 8*2^(w i j)) :
    |∑ a : E, R a * ∏ i, ∏ j, x i j ^ a.val i j| ≤
      2^(38*∑ i, d i)*2^(-(m:ℝ)*D/3) := by
  let S := ∑ i, d i
  have hc : (Fintype.card E:ℝ) ≤ 8^S := by exact_mod_cast (card_exponents d E hE).2
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let b := 2^(32*S)*((8:ℝ)^S*2^(-(m:ℝ)*D/3))
  refine (sum_le_card_nsmul univ _ b ?_).trans ?_
  · intro a _
    by_cases hz : R a = 0
    · rw [hz,zero_mul,abs_zero];unfold b;positivity
    rw [abs_mul]
    exact mul_le_mul (hr a) (weight_product d _ ((hE _).mp a.property) D w x (hw a hz) h)
      (abs_nonneg _) (by positivity)
  · rw [card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by unfold b;positivity : 0 ≤ b)).trans_eq ?_
    unfold b S
    rw [show (8:ℝ)=2^3 by norm_num,← pow_mul,show 38*(∑ i, d i) =
        3*(∑ i, d i) + 32*(∑ i, d i) + 3*(∑ i, d i) by omega,pow_add,pow_add]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1007-L1047 (via LTS Wiki)
lemma inside_row (dual : Bool) (y z : Fin 3 → ℤ) (i j : Fin 3)
    (s t u w : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hu : |u| ≤ 2^w) :
    let G := fun x : Fin 3 → ℝ =>
      if dual then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    |G (fun l => y l) j| ≤ 2*2^w → |G (fun l => z l) j| ≤ 2*2^w →
    |G (fun l => (y l:ℝ)*s + (z l:ℝ)*t + if l=i then u else 0) j| ≤ 8*2^w := by
  intro G hy hz
  let a := fun l => (y l:ℝ)
  let b := fun l => (z l:ℝ)
  let c := fun l => if l=i then u else 0
  have eq : G (fun l => (y l:ℝ)*s + (z l:ℝ)*t + if l=i then u else 0) j =
      G a j*s + G b j*t + G c j := by
    change G (fun l => a l*s+b l*t+c l) j = _
    cases dual <;> fin_cases j <;> simp [G] <;> ring
  have hv (l) : |c l| ≤ 2^w := by
    unfold c
    split_ifs
    · exact hu
    · rw [abs_zero];positivity
  have H (l) (x : ℝ) (hx : |x| ≤ 1) : |c l*x| ≤ 2^w := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (hv _)
  have h2 := H 2 (1/√2) (by rw [abs_of_pos (by positivity),div_le_one (by positivity)];norm_num)
  have h3 := H 2 (1/√3) (by rw [abs_of_pos (by positivity),div_le_one (by positivity)];norm_num)
  have h0 := H 0 (1/√2) (by rw [abs_of_pos (by positivity),div_le_one (by positivity)];norm_num)
  have h1 := H 1 (1/√3) (by rw [abs_of_pos (by positivity),div_le_one (by positivity)];norm_num)
  have h4 : |G c j| ≤ 4*2^w := by
    have v0 := hv 0
    have v1 := hv 1
    have v2 := hv 2
    rw [abs_le] at v0 v1 v2 h2 h3 h0 h1 ⊢
    simp only [one_div] at h2 h3 h0 h1
    cases dual <;> fin_cases j <;> simp [G] <;> constructor <;> linarith
  have yy : |G a j*s| ≤ 2*2^w := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans hy
  have zz : |G b j*t| ≤ 2*2^w := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hz
  rw [eq,abs_le]
  rw [abs_le] at yy zz h4
  constructor <;> linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1049-L1070 (via LTS Wiki)
lemma large_weight {m : ℕ} (n d : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hm : 0 < m) (hn : ∀ i, 256 ≤ n i) (hd : ∀ i, d i*n i=D)
    (e : Fin m →₀ ℕ) (he : 100000*(∑ i, n i*e i)<D) :
    (2:ℝ)^(6*∑ i, d i) * (2^(38*∑ i, d i)*2^(-(m:ℝ)*D/3)) <
      ∏ i, ((2:ℝ)^(-4334*(n i:ℝ)))^(e i) := by
  have hsum : 256*(∑ i, d i) ≤ m*D := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _i : Fin m, D := sum_le_sum fun i _ =>
        (Nat.mul_le_mul_right _ (hn i)).trans_eq ((Nat.mul_comm _ _).trans (hd i))
      _ = _ := by simp
  have h1 : 256*(∑ i, (d i:ℝ)) ≤ (m:ℝ)*D := by exact_mod_cast hsum
  have h2 : 100000*(∑ i, (n i:ℝ)*e i)<(m:ℝ)*D := by
    exact_mod_cast he.trans_le (Nat.le_mul_of_pos_left D hm)
  have hp : (0:ℝ) < 2 := by norm_num
  simp_rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_sum_of_pos hp]
  rw [← Real.rpow_natCast,← Real.rpow_natCast (2:ℝ) (38*∑ i, d i),
    ← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  push_cast
  simp_rw [mul_assoc,← mul_sum]
  linarith [show (0:ℝ)<(m:ℝ)*D by positivity]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1072-L1118 (via LTS Wiki)
lemma small_box (box : coeffBound) {m : ℕ} (hm : 0 < m)
    (n d : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hn : ∀ i, 256 ≤ n i) (hd : ∀ i, d i*n i = D)
    (w : Fin m → Fin 3 → ℝ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hw : ∀ i j, |w i j| ≤ 4334*n i)
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) (dual : Fin m → Bool) :
    let G := fun (i : Fin m) (x : Fin 3 → ℝ) =>
      if dual i then ![x 0+x 2*(1/√2), x 1+x 2*(1/√3), -x 2]
      else ![x 0, x 1, x 0*(1/√2)+x 1*(1/√3)-x 2]
    let M := fun (a : E) (x : Fin m → Fin 3 → ℝ) => ∏ i, ∏ j, x i j ^ a.val i j
    ∀ (P : E → ℤ) (R : E → ℝ), (∀ a, |R a| ≤ 2^(32*∑ i, d i)) →
    (∀ b, R b ≠ 0 → 3*(∑ i, ∑ j, w i j*b.val i j) ≤ -(m:ℝ)*D) →
    (∀ x, ∑ a, (P a:ℝ)*M a x = ∑ b, R b*M b (fun i => G i (x i))) →
    ∀ y z : Fin m → Fin 3 → ℤ,
      (∀ i j, |G i (fun l => y i l) j| ≤ 2*2^(w i j) ∧
              |G i (fun l => z i l) j| ≤ 2*2^(w i j)) →
    ∀ I : Fin m → Fin 3,
    let T := fun i j => C (y i j) * X (i,(0:Fin 3)) + C (z i j) * X (i,1)
      + if j=I i then X (i,2) else 0
    let Q := ∑ a : E, C (P a)*∏ i, ∏ j, T i j ^ a.val i j
    ∀ u ∈ Q.support, D ≤ 100000 * ∑ i, n i*u (i,2) := by
  intro G M P R hr hr' he y z hy I T Q u hu
  let r := fun i => (2:ℝ)^(-4334*(n i:ℝ))
  let B := (2:ℝ)^(38*∑ i, d i)*2^(-(m:ℝ)*D/3)
  have hb (x : Fin m × Fin 3 → ℝ)
      (hx : ∀ i, |x (i,0)| ≤ 1 ∧ |x (i,1)| ≤ 1 ∧ |x (i,2)| ≤ r i) :
      |aeval x Q| ≤ B := by
    let v := fun i j => (y i j:ℝ)*x (i,0) + (z i j:ℝ)*x (i,1) +
      if j=I i then x (i,2) else 0
    have ht (i j) : aeval x (T i j) = v i j := by
      unfold T v
      split_ifs <;> simp
    have hh (i j) : |G i (v i) j| ≤ 8*2^(w i j) := by
      have hl : r i ≤ 2^(w i j) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [(abs_le.mp (hw i j)).1])
      exact inside_row _ _ _ (I i) j _ _ _ _ (hx i).1 (hx i).2.1
        ((hx i).2.2.trans hl) (hy i j).1 (hy i j).2
    have hq : aeval x Q = ∑ a, (P a:ℝ)*M a v := by
      unfold Q M
      simp only [map_sum,map_mul,map_prod,map_pow,ht,aeval_C,algebraMap_int_eq]
      rfl
    rw [hq,he]
    exact weight_total d E hE D w _ R hr hr' hh
  have h := box m _ Q r B (thin_degree d E hE P y z I) (fun i => by unfold r; positivity) hb u hu
  by_contra! hlow
  let e : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => u (i,2))
  exact (large_weight n d D hD hm hn hd e hlow).not_ge h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1120-L1125 (via LTS Wiki)
lemma product_three (I J L : Fin 3) (h : I ≠ J ∧ I ≠ L ∧ J ≠ L)
    {R : Type} [CommMonoid R] (f : Fin 3 → R) :
    ∏ j, f j = f I * f J * f L := by
  obtain ⟨a,b,c⟩ := h
  rw [Fin.prod_univ_three]
  fin_cases I <;> fin_cases J <;> fin_cases L <;> first | contradiction | ac_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1127-L1141 (via LTS Wiki)
lemma chart_injective {m : ℕ} (d : Fin m → ℕ) (E : Finset (Fin m → Fin 3 → ℕ))
    (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i) (I J L : Fin m → Fin 3)
    (h : ∀ i, I i ≠ J i ∧ I i ≠ L i ∧ J i ≠ L i)
    (a b : E) (hi : ∀ i, a.val i (I i) = b.val i (I i))
    (hl : ∀ i, a.val i (L i) = b.val i (L i)) : a = b := by
  apply Subtype.ext
  funext i j
  have hsum := ((hE _).mp a.property i).trans ((hE _).mp b.property i).symm
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at hsum
  have aux (r s t : Fin 3) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
      (hr : a.val i r = b.val i r) (ht : a.val i t = b.val i t) :
      a.val i j = b.val i j := by
    fin_cases r <;> fin_cases s <;> fin_cases t <;> try contradiction
    all_goals fin_cases j <;> simp at hr ht ⊢ <;> omega
  exact aux _ _ _ (h i).1 (h i).2.1 (h i).2.2 (hi i) (hl i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1143-L1173 (via LTS Wiki)
lemma chart_poly {m : ℕ} {α : Type} [Fintype α] (f g : α → Fin m →₀ ℕ)
    (inj : ∀ a b, f a = f b → g a = g b → a=b)
    (P : α → ℤ) (hp : ∃ a, P a ≠ 0) (d : Fin m → ℕ)
    (hf : ∀ a i, f a i ≤ d i) (hb : ∀ a, (P a).natAbs ≤ 2^(20*∑ i, d i)) :
    let S := (univ.filter (fun a => P a ≠ 0)).image g
    let A := fun b => ∑ a ∈ univ.filter (fun a => g a=b), monomial (f a) (P a)
    S.Nonempty ∧ ∀ b ∈ S, A b ≠ 0 ∧ ∀ e ∈ (A b).support, (∀ i, e i ≤ d i) ∧
      ((A b).coeff e).natAbs ≤ 2^(20*∑ i, d i) := by
  intro S A
  have eq (a : α) : (A (g a)).coeff (f a) = P a := by
    unfold A
    rw [coeff_sum,sum_eq_single_of_mem a (by simp)]
    · rw [coeff_monomial,if_pos rfl]
    · intro c hc hca
      rw [coeff_monomial,if_neg (fun h => hca (inj _ _ h (mem_filter.mp hc).2))]
  obtain ⟨a,ha⟩ := hp
  refine ⟨⟨g a,mem_image_of_mem g (by simp [ha])⟩,?_⟩
  intro b h
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h
  refine ⟨fun hz => (mem_filter.mp hc).2 (by rw [← eq c,hz,coeff_zero]),?_⟩
  intro e he
  by_cases hex : ∃ a, f a=e ∧ g a=g c
  · obtain ⟨a,rfl,hg⟩ := hex
    rw [← hg,eq]
    exact ⟨hf a,hb a⟩
  exfalso
  apply (mem_support_iff.mp he)
  unfold A
  rw [coeff_sum]
  refine sum_eq_zero fun a ha' => ?_
  rw [coeff_monomial,if_neg (fun h => hex ⟨a,h,(mem_filter.mp ha').2⟩)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1174-L1203 (via LTS Wiki)
lemma group_chart {m : ℕ} {α : Type} [Fintype α] (f g : α → Fin m →₀ ℕ)
    (P : α → ℤ) (Y : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ)) :
    let S := (univ.filter (fun a => P a ≠ 0)).image g
    let A := fun b => ∑ a ∈ univ.filter (fun a => g a=b), monomial (f a) (P a)
    ∑ b ∈ S, C (monomial b 1) * aeval Y (A b) =
      ∑ a, C (monomial (g a) 1) * aeval Y (monomial (f a) (P a)) := by
  intro S A
  let F := fun a => C (monomial (g a) 1) * aeval Y (monomial (f a) (P a))
  let U := univ.filter (fun a => P a ≠ 0)
  have H : ∀ a ∈ U, g a ∈ S := fun a h => mem_image_of_mem g h
  have sub (b) :
      ∑ a ∈ univ.filter (fun a => g a=b), monomial (f a) (P a) =
        ∑ a ∈ U.filter (fun a => g a=b), monomial (f a) (P a) := by
    symm
    refine sum_subset (filter_subset_filter _ (filter_subset _ _)) ?_
    intro a ha hn
    have h : P a = 0 := by
      by_contra he
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,(mem_filter.mp ha).2⟩)
    simp [h]
  refine Eq.trans ?_ (show ∑ a ∈ U, F a = ∑ a, F a from ?_)
  · rw [← sum_fiberwise_of_maps_to H]
    refine sum_congr rfl fun b _ => ?_
    unfold A
    rw [sub,map_sum,mul_sum]
    exact sum_congr rfl fun a ha => by unfold F; rw [(mem_filter.mp ha).2]
  · apply sum_subset (filter_subset _ _)
    intro a ha h
    have h0 : P a = 0 := by simpa [U] using h
    simp [F,h0]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1205-L1237 (via LTS Wiki)
lemma substitute_term {m : ℕ} (I J L : Fin m → Fin 3)
    (h : ∀ i, I i ≠ J i ∧ I i ≠ L i ∧ J i ≠ L i)
    (y z : Fin m → Fin 3 → ℤ) (s t : Fin m → MvPolynomial (Fin m) ℚ)
    (a : Fin m → Fin 3 → ℕ) (c : ℤ) :
    let V := fun i j => s i * C (y i j : ℚ) + t i * C (z i j : ℚ)
    let T := fun i j => C (y i j) * X (i,(0:Fin 3)) + C (z i j) * X (i,1)
      + if j=I i then X (i,2) else 0
    let Y : Fin m × Fin 3 → MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ) :=
      fun p => ![C (s p.1),C (t p.1), X p.1] p.2
    let f := Finsupp.equivFunOnFinite.symm (fun i => a i (I i))
    let g := Finsupp.equivFunOnFinite.symm (fun i => a i (L i))
    (∀ i, V i (J i) = 1 ∧ V i (L i) = X i) →
    C (monomial g 1) * aeval (fun i => X i + C (V i (I i))) (monomial f c) =
      aeval Y (C c * ∏ i, ∏ j, T i j ^ a i j) := by
  intro V T Y f g hv
  have ht (i j) : aeval Y (T i j) = C (V i j) + if j=I i then X i else 0 := by
    have y0 : Y (i,0) = C (s i) := rfl
    have y1 : Y (i,1) = C (t i) := rfl
    have y2 : Y (i,2) = X i := rfl
    unfold T V
    split_ifs <;> simp [y0,y1,y2] <;> ring
  have block (i) :
      ∏ j, aeval Y (T i j) ^ a i j =
        (X i+C (V i (I i))) ^ f i * C ((X i) ^ g i) := by
    rw [product_three _ _ _ (h i),ht,ht,ht,(hv i).1,(hv i).2,
      if_pos rfl,if_neg (h i).1.symm,if_neg (h i).2.1.symm,map_one,add_zero,add_zero,
      one_pow,mul_one,add_comm,map_pow]
    rfl
  rw [map_mul,aeval_C,map_prod]
  simp_rw [map_prod,map_pow,block]
  rw [prod_mul_distrib,← map_prod,monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_one,one_mul,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1238-L1287 (via LTS Wiki)
lemma specialize {m : ℕ} (n d : Fin m → ℕ) (D : ℕ)
    (E : Finset (Fin m → Fin 3 → ℕ)) (hE : ∀ e, e ∈ E ↔ ∀ i, ∑ j, e i j = d i)
    (P : E → ℤ) (hp : ∃ a, P a ≠ 0) (hb : ∀ a, (P a).natAbs ≤ 2^(20*∑ i, d i))
    (y z : Fin m → Fin 3 → ℤ) (I J L : Fin m → Fin 3)
    (h : ∀ i, I i ≠ J i ∧ I i ≠ L i ∧ J i ≠ L i) :
    let T := fun i j => C (y i j) * X (i,(0:Fin 3)) + C (z i j) * X (i,1)
      + if j=I i then X (i,2) else 0
    let Q := ∑ a : E, C (P a)*∏ i, ∏ j, T i j ^ a.val i j
    (∀ u ∈ Q.support, D ≤ 100000 * ∑ i, n i*u (i,2)) →
    ∃ S : Finset (Fin m →₀ ℕ), S.Nonempty ∧
      ∃ A : (Fin m →₀ ℕ) → MvPolynomial (Fin m) ℤ,
      (∀ a ∈ S, A a ≠ 0 ∧ ∀ e ∈ (A a).support, (∀ i, e i ≤ d i) ∧
        ((A a).coeff e).natAbs ≤ 2^(20*∑ i, d i)) ∧
      ∀ s t : Fin m → MvPolynomial (Fin m) ℚ,
      let T := fun i j => s i * C (y i j : ℚ) + t i * C (z i j : ℚ)
      (∀ i, T i (J i) = 1 ∧ T i (L i) = X i) →
      ∀ e : Fin m →₀ ℕ, 100000 * ∑ i, n i * e i < D →
        ∑ a ∈ S, monomial a 1 * coeff e
          (aeval (fun i => X i + C (T i (I i))) (A a)) = 0 := by
  intro T Q hvan
  let f := fun a : E => Finsupp.equivFunOnFinite.symm (fun i => a.val i (I i))
  let g := fun a : E => Finsupp.equivFunOnFinite.symm (fun i => a.val i (L i))
  have inj (a b) (hf : f a = f b) (hg : g a = g b) : a=b :=
    chart_injective d E hE I J L h a b
      (fun i => DFunLike.congr_fun hf i) (fun i => DFunLike.congr_fun hg i)
  have bound (a : E) (i) : f a i ≤ d i :=
    (single_le_sum (f:=a.val i) (fun _ _ => Nat.zero_le _) (mem_univ (I i))).trans_eq
      ((hE _).mp a.property i)
  let S := (univ.filter (fun a => P a ≠ 0)).image g
  let A := fun b => ∑ a ∈ univ.filter (fun a => g a=b), monomial (f a) (P a)
  obtain ⟨hs,ha⟩ := chart_poly f g inj P hp d bound hb
  refine ⟨S,hs,A,ha,?_⟩
  intro s t V hv e he
  let Y := fun p : Fin m × Fin 3 =>
    (![C (s p.1),C (t p.1), X p.1] p.2 : MvPolynomial (Fin m) (MvPolynomial (Fin m) ℚ))
  have eq : ∑ b ∈ S, C (monomial b 1) * aeval (fun i => X i + C (V i (I i))) (A b) =
      aeval Y Q := by
    refine (group_chart f g P (fun i => X i + C (V i (I i)))).trans ?_
    unfold Q
    rw [map_sum]
    exact sum_congr rfl fun a _ => substitute_term I J L h y z s t a.val _ hv
  have zero : coeff e (aeval Y Q) = 0 := by
    by_contra hn
    obtain ⟨u,hu,heq⟩ := thin_projection Q s t e hn
    have low := hvan u hu
    simp_rw [heq] at low
    exact he.not_ge low
  rw [← eq,coeff_sum] at zero
  simp_rw [coeff_C_mul] at zero
  exact zero

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1289-L1306 (via LTS Wiki)
lemma normalise (u v z : ℤ) (hu : u ≠ 0) :
    ∃ (d : ℤ) (x t : Fin 3 → ℤ), 0 < d ∧ x ⬝ᵥ t = 1 ∧
      d * x 0 = u ∧ d * x 1 = v ∧ d * x 2 = z := by
  let g : ℤ := Int.gcd u v
  let d : ℤ := Int.gcd g z
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left v hu
  have hd : 0 < d := by unfold d; exact_mod_cast Int.gcd_pos_of_ne_zero_left z hg.ne'
  have hgd : d ∣ g := Int.gcd_dvd_left _ _
  obtain ⟨i,hi⟩ := dvd_trans hgd (Int.gcd_dvd_left u v)
  obtain ⟨j,hj⟩ := dvd_trans hgd (Int.gcd_dvd_right u v)
  obtain ⟨k,hk⟩ := (show d ∣ z from Int.gcd_dvd_right _ _)
  refine ⟨d, ![i,j,k], ![Int.gcdA u v * Int.gcdA g z, Int.gcdB u v * Int.gcdA g z,
    Int.gcdB g z], hd, ?_, hi.symm,hj.symm,hk.symm⟩
  simp [dotProduct,Fin.sum_univ_three]
  apply mul_left_cancel₀ hd.ne'
  calc
    _ = (d*i*Int.gcdA u v+d*j*Int.gcdB u v)*Int.gcdA g z+d*k*Int.gcdB g z := by ring
    _ = d*1 := by rw [← hi, ← hj, ← hk, ← Int.gcd_eq_gcd_ab, mul_one]; exact (Int.gcd_eq_gcd_ab _ _).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1308-L1325 (via LTS Wiki)
lemma frame (x : Fin 3 → ℤ) (hu : x 0 ≠ 0) :
    ∃ y z, crossProduct y z = x := by
  let g : ℤ := Int.gcd (x 0) (x 1)
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left (x 1) hu
  obtain ⟨i,hi⟩ := (show g ∣ x 0 from Int.gcd_dvd_left _ _)
  obtain ⟨j,hj⟩ := (show g ∣ x 1 from Int.gcd_dvd_right _ _)
  let s := Int.gcdA (x 0) (x 1)
  let t := Int.gcdB (x 0) (x 1)
  have h : i*s+j*t = 1 := by
    apply mul_left_cancel₀ hg.ne'
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← hi, ← hj, mul_one]
    exact (Int.gcd_eq_gcd_ab _ _).symm
  refine ⟨![-j,i,0], ![-s*x 2,-t*x 2,g],?_⟩
  funext k
  fin_cases k <;> simp [crossProduct]
  · rw [mul_comm]; exact hi.symm
  · rw [mul_comm]; exact hj.symm
  · linear_combination (x 2) * h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1327-L1338 (via LTS Wiki)
lemma cross_lift (x y z t : Fin 3 → ℤ) (h : crossProduct y z = x)
    (ht : x ⬝ᵥ t = 1) :
    y ⬝ᵥ crossProduct z t = 1 ∧ crossProduct x (crossProduct y t) = y := by
  subst x
  simp [dotProduct, Fin.sum_univ_three,crossProduct] at ht ⊢
  constructor
  · linear_combination ht
  · funext i
    fin_cases i <;> simp
    · linear_combination (y 0)*ht
    · linear_combination (y 1)*ht
    · linear_combination (y 2)*ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1340-L1347 (via LTS Wiki)
lemma small_det (x y : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ k, |crossProduct x y k| ≤ r) (i j : Fin 3) :
    |x i * y j - x j * y i| ≤ r := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [crossProduct] at h0 h1 h2
  fin_cases i <;> fin_cases j <;> simp <;> first | assumption | rw [abs_sub_comm]; assumption

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1349-L1371 (via LTS Wiki)
lemma rounding (x y : Fin 3 → ℝ) (r h : ℝ) (hr : 0 ≤ r)
    (hc : ∀ k, |crossProduct x y k| ≤ r)
    (hp : 0 < h) (hx : ∀ j, |x j| ≤ h) (i : Fin 3) (hi : |x i| = h) :
    ∃ n : ℤ, |y i - n * x i| ≤ h/2 ∧ ∀ j, |y j - n * x j| ≤ h/2 + r/h := by
  have hn : x i ≠ 0 := abs_pos.mp (hi.symm ▸ hp)
  let n := ⌊y i / x i + 1/2⌋
  have he : |y i / x i - n| ≤ 1/2 := by
    apply abs_le.mpr
    unfold n
    constructor <;> linarith [Int.floor_le (y i/x i + 1/2),Int.lt_floor_add_one (y i/x i+1/2)]
  have h0 : |y i - n * x i| ≤ h/2 := by
    rw [← div_mul_cancel₀ (y i) hn, ← sub_mul,abs_mul,hi]
    nlinarith
  refine ⟨n,h0,fun j => ?_⟩
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = |x i * y j - x j * y i + x j * (y i - n * x i)| := by
      rw [← hi, ← abs_mul]; congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_mul]
      have b := mul_le_mul (hx j) h0 (abs_nonneg _) hp.le
      rw [mul_add,mul_div_cancel₀ _ hp.ne']
      linarith [small_det x y r hr hc i j])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1373-L1403 (via LTS Wiki)
lemma dual_basis (a b U V : ℝ) (hU : 0 < U) (hV : 0 < V) :
    let A := fun x : Fin 3 → ℤ =>
      ![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*a+x 1*b-x 2)*(U*V)]
    let B := fun x : Fin 3 → ℤ =>
      ![((x 0:ℝ)+x 2*a)*U, ((x 1:ℝ)+x 2*b)*V, -(x 2:ℝ)/(U*V)]
    (∀ x y, crossProduct (A x) (A y) = - B (crossProduct x y)) ∧
    (∀ x y, crossProduct (B x) (B y) = - A (crossProduct x y)) ∧
    (∀ x y (n : ℤ) i, A (y-n • x) i = A y i - n * A x i) ∧
    (∀ x y (n : ℤ) i, B (y-n • x) i = B y i - n * B x i) ∧
    (∀ x, (∀ i, B x i = 0) → x = 0) := by
  intro A B
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y
    funext i
    fin_cases i <;> simp [A,B,crossProduct] <;> field_simp <;> ring
  · intro x y
    funext i
    fin_cases i <;> simp [A,B,crossProduct] <;> field_simp <;> ring
  · intro x y n i
    fin_cases i <;> simp [A] <;> ring
  · intro x y n i
    fin_cases i <;> simp [B] <;> ring
  · intro x h
    have e := h 2
    have nz := mul_ne_zero hU.ne' hV.ne'
    simp [B,div_eq_zero_iff,nz] at e
    have p := h 0
    have q := h 1
    simp [B,e,hU.ne',hV.ne'] at p q
    funext i
    fin_cases i <;> simp [p,q,e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1405-L1408 (via LTS Wiki)
lemma reduce_pair (x y z : Fin 3 → ℤ) (n : ℤ) (hc : crossProduct y z = x) :
    crossProduct y (z - n • y) = x ∧ crossProduct (z - n • y) (-y) = x := by
  subst x
  constructor <;> funext i <;> fin_cases i <;> simp [crossProduct] <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1411-L1427 (via LTS Wiki)
lemma near_min (x : Fin 3 → ℤ) (hu : x 0 ≠ 0) (B : (Fin 3 → ℤ) → Fin 3 → ℝ)
    (c : ℝ) (hc : 0 < c) :
    ∃ y z i, crossProduct y z = x ∧ (∀ j, |B y j| ≤ |B y i|) ∧
      ∀ w t, crossProduct w t = x → ∀ R : ℝ, (∀ j, |B w j| ≤ R) → |B y i| < R+c := by
  let S := {r : ℝ | ∃ y z, crossProduct y z = x ∧ ∀ j, |B y j| ≤ r}
  have h : S.Nonempty := by
    obtain ⟨y,z,e⟩ := frame x hu
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |B y j|) univ_nonempty
    exact ⟨_,y,z,e,fun j => hi j (mem_univ _)⟩
  have b : BddBelow S := by
    refine ⟨0,?_⟩
    rintro r ⟨y,z,_,k⟩
    exact (abs_nonneg _).trans (k 0)
  obtain ⟨r,⟨y,z,e,k⟩,hr⟩ := exists_lt_of_csInf_lt h (lt_add_of_pos_right (sInf S) hc)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |B y j|) univ_nonempty
  refine ⟨y,z,i,e,fun j => hi j (mem_univ _),fun w t p R hp => ?_⟩
  exact ((k i).trans_lt hr).trans_le (add_le_add_left (csInf_le b ⟨w,t,p,hp⟩) _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1429-L1438 (via LTS Wiki)
lemma approx_size (Q h : ℝ) (hq : 16 ≤ Q) (_hp : 0 < h)
    (hm : h < h/2 + (1/Q^6)/h + 1/Q^2/4) : h ≤ 1/Q^2 := by
  have hQ : 0 < Q := by linarith
  by_contra! ht
  have r : (1/Q^6)/h ≤ (1/Q^6)/(1/Q^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) ht.le
  have t : (1/Q^6)/(1/Q^2) ≤ 1/Q^2/4 := by
    field_simp
    nlinarith
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1442-L1490 (via LTS Wiki)
lemma select_pair (A B : (Fin 3 → ℤ) → Fin 3 → ℝ)
    (ab : ∀ x y, crossProduct (A x) (A y) = - B (crossProduct x y))
    (ba : ∀ x y, crossProduct (B x) (B y) = - A (crossProduct x y))
    (al : ∀ x y (n : ℤ) i, A (y-n • x) i = A y i - n * A x i)
    (bl : ∀ x y (n : ℤ) i, B (y-n • x) i = B y i - n * B x i)
    (bn : ∀ x, (∀ i, B x i = 0) → x = 0)
    (x t : Fin 3 → ℤ) (hu : x 0 ≠ 0) (ht : x ⬝ᵥ t = 1)
    (Q : ℝ) (hq : 16 ≤ Q) (hA : ∀ j, |A x j| ≤ 1/Q^6) (h0 : |A x 0| = 1/Q^6) :
    (∃ y z i, crossProduct y z = x ∧ ∀ j,
      |B y j| ≤ (if j=i then 1/Q^2 else 2) ∧ |B z j| ≤ (if j=i then 1/Q^2 else 2)) ∨
    (∃ y s z, y ⬝ᵥ s = 1 ∧ (∀ j, |B y j| ≤ 1/Q^6) ∧ crossProduct x z = y ∧ ∀ j,
      |A x j| ≤ (if j=0 then 1/Q^2 else 2) ∧ |A z j| ≤ (if j=0 then 1/Q^2 else 2)) := by
  have hQ : 0 < Q := by linarith
  have h1 : 1/Q^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h6 : 1/Q^6 ≤ 1/Q^2 := by gcongr; all_goals norm_num <;> linarith
  obtain ⟨y,z,i,hc,hy,hm⟩ := near_min x hu B (1/Q^2/4) (by positivity)
  have hp : 0 < |B y i| := by
    by_contra! hn
    have h := bn y fun j => abs_nonpos_iff.mp ((hy j).trans hn)
    rw [h,map_zero] at hc
    exact hu (by rw [← hc];rfl)
  have cb : ∀ j, |crossProduct (B y) (B z) j| ≤ 1/Q^6 := by
    intro j
    rw [ba,hc,Pi.neg_apply,abs_neg];exact hA j
  obtain ⟨n,hi,hn⟩ := rounding _ _ _ _ (by positivity) cb hp hy i rfl
  obtain ⟨ha,hb⟩ := reduce_pair x y z n hc
  have hb' (j) : |B (z - n • y) j| ≤ |B y i|/2 + (1/Q^6)/|B y i| := by
    rw [bl];exact hn j
  have hs := approx_size Q _ hq hp (hm _ _ hb _ hb')
  rcases le_total (1/Q^6) |B y i| with h|h
  · left
    refine ⟨y,z-n • y,i,ha,fun j => ?_⟩
    split_ifs with hj
    · subst j; rw [bl];exact ⟨hs,by linarith⟩
    · have hd := (div_le_one hp).mpr h
      exact ⟨by linarith [hy j], by linarith [hb' j]⟩
  right
  obtain ⟨hprim,hlift⟩ := cross_lift x y z t hc ht
  have ca : ∀ j, |crossProduct (A x) (A (crossProduct y t)) j| ≤ |B y i| := by
    intro j
    rw [ab,hlift,Pi.neg_apply,abs_neg]; exact hy j
  obtain ⟨k,hj,hk⟩ := rounding _ _ _ _ hp.le ca (by positivity) hA 0 h0
  refine ⟨y,_,crossProduct y t - k • x,hprim,fun j => (hy j).trans h,
    (reduce_pair _ _ _ k hlift).1,fun j => ?_⟩
  rw [al]
  split_ifs with hj'
  · subst j; exact ⟨(hA 0).trans h6,by linarith⟩
  · have hd := (div_le_one (by positivity : (0:ℝ) < 1/Q^6)).mpr h
    exact ⟨by linarith [hA j],by linarith [hk j]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1493-L1532 (via LTS Wiki)
lemma big_primitive (a b : ℝ) (M : ℝ)
    (hf : ¬ ∃ P : Finset (ℤ × ℤ × ℤ), (0,0,0) ∉ P ∧
      ∀ u v z : ℤ, u ≠ 0 → v ≠ 0 →
        (|(u:ℝ)| * |(v:ℝ)| * |u*a+v*b-z|)^60 *
          max (max |(u:ℝ)| |(v:ℝ)|) |(z:ℝ)| < 1 →
        ∃ p ∈ P, p.1*u + p.2.1*v + p.2.2*z = 0) :
    ∃ x t : Fin 3 → ℤ, x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x ⬝ᵥ t = 1 ∧
      let H := max (max |(x 0:ℝ)| |(x 1:ℝ)|) |(x 2:ℝ)|
      M ≤ H ∧ (|(x 0:ℝ)| * |(x 1:ℝ)| * |x 0*a+x 1*b-x 2|)^60 * H < 1 := by
  by_contra hn
  let S := Icc (-⌈M⌉) ⌈M⌉
  let P := (S ×ˢ S).image (fun p => (p.2,-p.1,(0:ℤ)))
  apply hf
  refine ⟨P.erase (0,0,0),notMem_erase _ _,?_⟩
  intro u v z hu hv h
  obtain ⟨d,x,t,hd,ht,h0,h1,h2⟩ := normalise u v z hu
  have hx : x 0 ≠ 0 := by intro e;rw [e,mul_zero] at h0;exact hu h0.symm
  have hy : x 1 ≠ 0 := by intro e;rw [e,mul_zero] at h1;exact hv h1.symm
  let H := max (max |(x 0:ℝ)| |(x 1:ℝ)|) |(x 2:ℝ)|
  have hl : H < M := by
    by_contra! hM
    apply hn
    refine ⟨x,t,hx,hy,ht,hM,?_⟩
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show (1:ℤ) ≤ d by omega)
    have dn : (0:ℝ) ≤ d := by linarith
    rw [← h0,← h1,← h2] at h
    push_cast at h
    rw [show (d:ℝ)*x 0*a+d*x 1*b-d*x 2 = d*(x 0*a+x 1*b-x 2) by ring] at h
    simp only [abs_mul,abs_of_nonneg dn] at h
    refine lt_of_le_of_lt ?_ h
    gcongr <;> exact le_mul_of_one_le_left (abs_nonneg _) d1
  have mem (i : ℤ) (hi : |(i:ℝ)| ≤ H) : i ∈ S := by
    rw [mem_Icc, ← abs_le]
    exact_mod_cast (hi.trans (hl.le.trans (Int.le_ceil M)))
  have le0 := (le_max_left |(x 0:ℝ)| |(x 1:ℝ)|).trans (le_max_left _ |(x 2:ℝ)|)
  have le1 := (le_max_right |(x 0:ℝ)| |(x 1:ℝ)|).trans (le_max_left _ |(x 2:ℝ)|)
  refine ⟨(x 1,-x 0,0),mem_erase.mpr ⟨by simp [hy],mem_image.mpr
    ⟨(x 0,x 1),mem_product.mpr ⟨mem _ le0,mem _ le1⟩,rfl⟩⟩,?_⟩
  rw [← h0,← h1]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1534-L1547 (via LTS Wiki)
lemma choose_scale (H : ℝ) (N : ℕ) (h : ((2:ℝ)^1080)^(N+4) ≤ H) :
    ∃ n : ℕ, N ≤ n ∧ 16 ≤ (2:ℝ)^n ∧ ((2:ℝ)^n)^1080 ≤ H ∧ H ≤ ((2:ℝ)^n)^2160 := by
  have hb : (1:ℝ) < 2^1080 := one_lt_pow₀ (by norm_num) (by decide)
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near ((one_le_pow₀ hb.le).trans h) hb
  have h3 : N+4 < n+1 := (pow_lt_pow_iff_right₀ hb).mp (h.trans_lt h2)
  refine ⟨n,by omega,?_,?_,?_⟩
  · calc
      _ = (2:ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  · rwa [← pow_mul,Nat.mul_comm,pow_mul]
  · refine h2.le.trans ?_
    rw [← pow_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1549-L1583 (via LTS Wiki)
lemma tall_dual (a b Q U V : ℝ) (hq : 16 ≤ Q) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (sep : ∀ r p : ℤ, r ≠ 0 → 1 ≤ 16 * |(r:ℝ)| * |r*a-p|)
    (y s : Fin 3 → ℤ) (hs : y ⬝ᵥ s = 1)
    (hy : ∀ j : Fin 3, |![((y 0:ℝ)+y 2*a)*U, ((y 1:ℝ)+y 2*b)*V, -(y 2:ℝ)/(U*V)] j| ≤ 1/Q^6) :
    Q ≤ |(y 2:ℝ)| := by
  have hQ : 0 < Q := by linarith
  have h6 : 16*Q < Q^6 := by
    have f : Q^3 ≤ Q^6 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith [show 256 ≤ Q^2 by nlinarith, mul_le_mul_of_nonneg_right
      (show 256 ≤ Q^2 by nlinarith) hQ.le]
  have hlt : 1/Q^6 < 1 := by rw [div_lt_one (by positivity)];linarith
  have hp : |(y 0:ℝ)+y 2*a| ≤ 1/Q^6 := by
    have e := hy 0
    simp only [cons_val_zero,abs_mul,abs_of_pos (show 0 < U by linarith)] at e
    exact (le_mul_of_one_le_right (abs_nonneg _) hu).trans e
  have hn : y 2 ≠ 0 := by
    intro h
    have f := hy 1
    simp [h,abs_mul,abs_of_pos (show 0 < V by linarith)] at f hp
    rw [one_div] at hlt
    have h0 : y 0 = 0 := by
      by_contra hn
      exact hlt.not_ge ((show (1:ℝ) ≤ |(y 0:ℝ)| by exact_mod_cast Int.one_le_abs hn).trans hp)
    have h1 : y 1 = 0 := by
      by_contra hn
      have l : (1:ℝ) ≤ |(y 1:ℝ)| := by exact_mod_cast Int.one_le_abs hn
      exact hlt.not_ge (le_trans (one_le_mul_of_one_le_of_one_le l hv) f)
    simp [dotProduct,Fin.sum_univ_three,h,h0,h1] at hs
  have e := sep (y 2) (-(y 0)) hn
  rw [Int.cast_neg,sub_neg_eq_add,add_comm (_ * a)] at e
  by_contra! h
  have bound : 16 * |(y 2:ℝ)| * |(y 0:ℝ)+y 2*a| ≤ 16*Q*(1/Q^6) := by gcongr
  have bnd := e.trans bound
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul] at bnd
  exact h6.not_ge bnd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1585-L1623 (via LTS Wiki)
set_option maxRecDepth 4096 in
lemma normalize_box (a b Q : ℝ) (x : Fin 3 → ℤ) (hq : 16 ≤ Q)
    (hu : x 0 ≠ 0) (hv : x 1 ≠ 0)
    (H : ℝ) (h0 : |(x 0:ℝ)| ≤ H) (h1 : |(x 1:ℝ)| ≤ H)
    (hs : Q^1080 ≤ H) (hl : H ≤ Q^2160)
    (hit : (|(x 0:ℝ)| * |(x 1:ℝ)| * |x 0*a+x 1*b-x 2|)^60 * H < 1) :
    ∃ U V : ℝ, 1 ≤ U ∧ U ≤ Q^2166 ∧ 1 ≤ V ∧ V ≤ Q^2166 ∧
     (∀ j : Fin 3, |![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*a+x 1*b-x 2)*(U*V)] j| ≤ 1/Q^6) ∧
     |(x 0:ℝ)/U| = 1/Q^6 := by
  have hQ : 0 < Q := by linarith
  have hq' : 1 ≤ Q^6 := one_le_pow₀ (by linarith)
  have hU : 1 ≤ |(x 0:ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hV : 1 ≤ |(x 1:ℝ)| := by exact_mod_cast Int.one_le_abs hv
  have hU' : 0 < |(x 0:ℝ)| := by linarith
  have hV' : 0 < |(x 1:ℝ)| := by linarith
  have e (r : ℝ) (hr : 0 < |r|) : |r/(|r| * Q^6)| = 1/Q^6 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < |r| * Q^6)]
    field_simp
  have hb (r : ℝ) (hr : r ≤ H) : r*Q^6 ≤ Q^2166 := by
    rw [show 2166 = 2160+6 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (hr.trans hl) (by positivity)
  refine ⟨_,_,one_le_mul_of_one_le_of_one_le hU hq',hb _ h0,
    one_le_mul_of_one_le_of_one_le hV hq',hb _ h1,?_,e _ hU'⟩
  intro j
  fin_cases j
  · exact (e _ hU').le
  · exact (e _ hV').le
  change |((x 0:ℝ)*a+x 1*b-x 2)*(_*_)| ≤ 1/Q^6
  rw [abs_mul,abs_of_pos (by positivity : 0 < |(x 0:ℝ)| * Q^6*(|(x 1:ℝ)| * Q^6)),
    le_div_iff₀ (by positivity)]
  let t := |(x 0:ℝ)| * |(x 1:ℝ)| * |x 0*a+x 1*b-x 2|
  have he : (t*Q^18)^60 < 1^60 := by
    rw [one_pow,mul_pow,← pow_mul,show 18*60 = 1080 by decide]
    have htp : 0 ≤ t^60 := Even.pow_nonneg (by decide : Even 60) _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs htp) hit
  have ht : t*Q^18 ≤ 1 := le_of_not_gt fun h =>
    he.not_ge (pow_le_pow_left₀ (by norm_num) h.le _)
  unfold t at ht
  exact le_trans (le_of_eq (by ring)) ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1625-L1664 (via LTS Wiki)
lemma large_plane
    (sep : ∀ r p : ℤ, r ≠ 0 → 1 ≤ 16 * |(r:ℝ)| * |r*(1/√2)-p|)
    (hf : ¬ planes) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      let Q := (2:ℝ)^n
      ∃ (U V : ℝ) (dual : Bool) (k : Fin 3) (y z : Fin 3 → ℤ),
      1 ≤ U ∧ U ≤ Q^2166 ∧ 1 ≤ V ∧ V ≤ Q^2166 ∧
      (∃ t : Fin 3 → ℤ, crossProduct y z ⬝ᵥ t = 1) ∧
      (∃ j, Q ≤ |(crossProduct y z j:ℝ)|) ∧
      let F := fun x : Fin 3 → ℤ =>
        if dual then
          ![((x 0:ℝ)+x 2*(1/√2))*U, ((x 1:ℝ)+x 2*(1/√3))*V, -(x 2:ℝ)/(U*V)]
        else ![(x 0:ℝ)/U, (x 1:ℝ)/V, (x 0*(1/√2)+x 1*(1/√3)-x 2)*(U*V)]
      ∀ j, |F y j| ≤ (if j=k then 1/Q^2 else 2) ∧ |F z j| ≤ (if j=k then 1/Q^2 else 2) := by
  obtain ⟨x,t,hu,hv,ht,hM,hx⟩ :=
    big_primitive (1/√2) (1/√3) (((2:ℝ)^1080)^(N+4)) hf
  let H := max (max |(x 0:ℝ)| |(x 1:ℝ)|) |(x 2:ℝ)|
  obtain ⟨n,hn,hq,hs,hl⟩ := choose_scale H N hM
  let Q := (2:ℝ)^n
  obtain ⟨U,V,hU,hu',hV,hv',ha,ha0⟩ :=
    normalize_box (1/√2) (1/√3) Q x hq hu hv H
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) hs hl hx
  have up : 0 < U := by linarith
  have vp : 0 < V := by linarith
  obtain ⟨ab,ba,al,bl,bn⟩ := dual_basis (1/√2) (1/√3) U V up vp
  refine ⟨n,hn,U,V,?_⟩
  rcases select_pair _ _ ab ba al bl bn x t hu ht Q hq ha ha0 with
    ⟨y,z,i,e,b⟩ | ⟨y,s,z,p,h,e,b⟩
  · refine ⟨true,i,y,z,hU,hu',hV,hv',⟨t,by rw [e];exact ht⟩,?_,b⟩
    rw [e]
    have hQ : Q ≤ H := le_trans (le_self_pow₀ (by unfold Q; linarith) (by decide : 1080 ≠ 0)) hs
    rcases le_max_iff.mp hQ with h|h
    · rcases le_max_iff.mp h with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · refine ⟨false,0,x,z,hU,hu',hV,hv',⟨s,by rw [e];exact p⟩,⟨2,?_⟩,b⟩
    rw [e]
    exact tall_dual _ _ _ _ _ hq hU hV sep y s p h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1666-L1685 (via LTS Wiki)
lemma widely_spaced (G : ℕ → Prop) (h : ∀ N, ∃ n, N ≤ n ∧ G n) (m K : ℕ)
    (hk : 1 ≤ K) :
    ∃ (n d : Fin m → ℕ) (D : ℕ), 0 < D ∧ (∀ i, K ≤ n i) ∧
      (∀ i j, i < j → K*n i ≤ n j) ∧ (∀ i, d i*n i=D) ∧ ∀ i, G (n i) := by
  choose f hf hg using h
  let g := Nat.rec (motive := fun _ => ℕ) (f K) (fun _ x => f (K*x))
  have step (a : ℕ) : K*g a ≤ g (a+1) := hf (K*g a)
  have mon : Monotone g :=
    monotone_nat_of_le_succ fun i => (Nat.le_mul_of_pos_left _ hk).trans (step i)
  have lo (a : ℕ) : K ≤ g a := (hf K).trans (mon (Nat.zero_le a))
  let n := fun i : Fin m => g i.val
  let D := ∏ i, n i
  refine ⟨n,fun i => D / n i,D,prod_pos (fun i _ => hk.trans (lo i.val)),fun i => lo i.val,
    fun i j hij => (step i.val).trans (mon hij),?_,?_⟩
  · exact fun i => Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ i))
  · intro i
    change G (g i.val)
    cases i.val with
    | zero => exact hg K
    | succ a => exact hg (K*g a)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.lean#L1687-L1735 (via LTS Wiki)
theorem cover
    (sep : ∀ r p : ℤ, r ≠ 0 → 1 ≤ 16 * |(r:ℝ)| * |r*(1/√2)-p|) :
    coeffBound → pointBound → planes := by
  intro box roth
  let L : ℕ := 256
  obtain ⟨m,hm,hsize⟩ : ∃ m : ℕ, 0 < m ∧ (8:ℝ)*13004^2 ≤ m :=
    ⟨2^32, by positivity, by norm_num⟩
  by_contra hf
  obtain ⟨B,hB,point⟩ := roth m hm
  let K := max L (2*B*m+1)
  have hL : L ≤ K := le_max_left _ _
  have hK : 2*B*m+1 ≤ K := le_max_right _ _
  have hBK : B ≤ K := by
    have : B ≤ 2*B*m := (show B ≤ 2*B by omega).trans (Nat.le_mul_of_pos_right _ hm)
    omega
  obtain ⟨n,d,D,hD,hn,hgap,hd,hp⟩ :=
    widely_spaced _ (large_plane sep hf) m K (hB.trans_le hBK)
  choose U V dual k y z hU hU' hV hV' hprim htall hpair using hp
  let N := fun i => crossProduct (y i) (z i)
  have coord (i) : ∃ a b, a ≠ b ∧ N i a ≠ 0 ∧ 2^n i ≤ (-(N i b:ℚ)/N i a).den^2 := by
    obtain ⟨t,ht⟩ := hprim i
    exact large_ratio _ t ht _ (hB.trans_le (hBK.trans (hn i))) (htall i)
  choose I J hIJ hI hden using coord
  let p := fun i => -(N i (J i):ℚ)/N i (I i)
  choose l s t q distinct norm sec using
    fun i => graph i (y i) (z i) (I i) (J i) (hIJ i) (hI i)
  choose w hw hsum hwidth using fun i =>
    weights (n i) (U i) (V i) (dual i) (k i) (hU i) (hU' i) (hV i) (hV' i)
  obtain ⟨E,hE,hcount⟩ := count_bad hsize n d D hD hd w hw hsum
  obtain ⟨hdp,hdec,hheight⟩ := balanced n d D B hD (fun i => hK.trans (hn i))
    (fun i j hij => (Nat.mul_le_mul_right _ hBK).trans (hgap i j hij)) hd p hden
  have hs' : 0 < ∑ i, d i := sum_pos (fun i _ => hdp i) ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨P,R,hP,hp',hr',hsupp,heq⟩ := auxiliary d hs' E hE w D dual hcount
  have hthin := small_box box hm n d D hD (fun i => hL.trans (hn i)) hd w E hw hE dual
    P R hr' hsupp heq y z
    (fun i j => ⟨hwidth i _ _ (hpair i j).1,hwidth i _ _ (hpair i j).2⟩) I
  obtain ⟨S,hs,A,ha,hvan⟩ :=
    specialize n d D E hE P hP hp' y z I J l distinct hthin
  have hv := hvan s t norm
  dsimp only at hv
  simp_rw [sec] at hv
  obtain ⟨a,has,hhigh⟩ := low_layer S hs A p q n D hv
  obtain ⟨e,he,hlt⟩ :=
    point (A a) d p (ha a has).1 hdp hdec (ha a has).2 hheight
  exact (low_weight n d D hD hd e hlt).not_ge (hhigh e he)

end ThinBoxes

namespace BoxInterpolation

open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L9-L18 (via LTS Wiki)
lemma fact_pow (n : ℕ) : (n : ℝ)^n ≤ 4^n * n.factorial := by
  have h : n ^ n ≤ 4 ^ n * n.factorial := by
    calc
      n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) _
      _ ≤ (n + 1).ascFactorial n := Nat.pow_succ_le_ascFactorial _ _
      _ = n.centralBinom * n.factorial := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.centralBinom_eq_two_mul_choose,
          two_mul, Nat.mul_comm]
      _ ≤ 4 ^ n * n.factorial := Nat.mul_le_mul_right _ (Nat.centralBinom_le_four_pow n)
  exact_mod_cast h

noncomputable def node (n i : ℕ) : ℝ := 2 * (i:ℝ) / n - 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L23-L33 (via LTS Wiki)
lemma node_abs (n i : ℕ) (hi : i ≤ n) : |node n i| ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    norm_num [node]
  have pos : 0 < (n : ℝ) := by positivity
  have cmp : (i : ℝ) ≤ n := by exact_mod_cast hi
  have bound : 2 * (i : ℝ) / n ≤ 2 :=
    (div_le_iff₀ pos).mpr (mul_le_mul_of_nonneg_left cmp (by norm_num))
  have lo : 0 ≤ 2 * (i : ℝ) / n := by positivity
  unfold node
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L35-L44 (via LTS Wiki)
lemma node_inj (n : ℕ) : Set.InjOn (node n) (↑(range (n+1)) : Set ℕ) := by
  intro i hi j hj he
  by_cases hn : n = 0
  · have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  have pos : (n : ℝ) ≠ 0 := by positivity
  unfold node at he
  have h := (div_left_inj' pos).mp (sub_left_inj.mp he)
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L46-L67 (via LTS Wiki)
private lemma grid_distances (n i : ℕ) (hi : i ≤ n) :
    (∏ j ∈ (range (n+1)).erase i, |(i : ℝ) - j|) =
      (i.factorial : ℝ) * (n-i).factorial := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [range_add_one, erase_insert notMem_range_self, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, mul_one, ← Nat.descFactorial_self i, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod]
    refine prod_congr rfl ?_
    intro j hj
    have h := (mem_range.mp hj).le
    rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  | succ n h ih =>
    have ne : n+1 ≠ i := by omega
    have out : n+1 ∉ (range (n+1)).erase i :=
      fun hm => notMem_range_self (mem_erase.mp hm).2
    have dist : |(i : ℝ) - ↑(n+1)| = ((n+1-i : ℕ) : ℝ) := by
      rw [abs_sub_comm, Nat.cast_sub (by omega), abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast (show i ≤ n+1 by omega))
    rw [range_add_one, erase_insert_of_ne ne, prod_insert out, ih, dist,
      show n + 1 - i = n - i + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L69-L93 (via LTS Wiki)
lemma node_den (n i : ℕ) (hi : i ≤ n) :
    |(∏ j ∈ (range (n+1)).erase i, (node n i - node n j))⁻¹| ≤
      (↑(n.choose i) : ℝ) * 2^n := by
  have hd (j : ℕ) : |node n i - node n j| = 2 * |(i : ℝ) - j| / n := by
    have h : node n i - node n j = 2 * ((i : ℝ) - j) / n := by
      unfold node
      ring
    rw [h, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hc : ((range (n+1)).erase i).card = n := by
    rw [card_erase_of_mem (mem_range.mpr (by omega : i < n+1)), card_range]
    omega
  rw [abs_inv, Finset.abs_prod]
  simp_rw [hd]
  rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const, hc,
    grid_distances n i hi, inv_div]
  have fp : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have gp : (0 : ℝ) < (n-i).factorial := by exact_mod_cast Nat.factorial_pos (n-i)
  apply (div_le_iff₀ (by positivity)).mpr
  refine (fact_pow n).trans_eq ?_
  have eq : (n.factorial : ℝ) =
      (n.choose i : ℝ) * i.factorial * (n-i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  rw [eq, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  ring

open Polynomial
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L96-L115 (via LTS Wiki)
lemma num_bound (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ s, |x i| ≤ 1) (k : ℕ) :
    |(∏ j ∈ s, (X - C (x j))).coeff k| ≤ (2 : ℝ)^s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [prod_empty, coeff_one, card_empty, pow_zero]
    split <;> simp
  | @insert i s hi ih =>
    have prev := ih (fun j hj => hx j (mem_insert_of_mem hj))
    rw [prod_insert hi, sub_mul, coeff_sub, coeff_C_mul, card_insert_of_notMem hi,
      pow_succ, mul_two, sub_eq_add_neg]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · cases k with
      | zero =>
        rw [coeff_X_mul_zero, abs_zero]
        exact pow_nonneg (by exact zero_le_two) _
      | succ k =>
        rw [coeff_X_mul]
        exact prev k
    · rw [abs_neg, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx i (mem_insert_self _ _))).trans (prev k)

noncomputable def weight (n k i : ℕ) : ℝ := (Lagrange.basis (range (n+1)) (node n) i).coeff k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L121-L130 (via LTS Wiki)
lemma extract (n k l : ℕ) (hl : l ≤ n) :
    ∑ i ∈ range (n+1), weight n k i * node n i ^ l = if l = k then 1 else 0 := by
  have hd : (X ^ l : ℝ[X]).degree < ↑(range (n+1)).card := by
    rw [degree_X_pow, card_range]
    exact_mod_cast Nat.lt_succ_of_le hl
  have H := congrArg (fun p : ℝ[X] => p.coeff k) (Lagrange.eq_interpolate (node_inj n) hd)
  simp only [coeff_X_pow, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    eval_pow, eval_X] at H
  simp only [eq_comm (a := l) (b := k), H]
  exact sum_congr rfl fun _ _ => mul_comm _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L132-L146 (via LTS Wiki)
lemma weight_norm (n k : ℕ) : ∑ i ∈ range (n+1), |weight n k i| ≤ 8^n := by
  have aux (i : ℕ) (hi : i ∈ range (n+1)) :
      |weight n k i| ≤ (n.choose i : ℝ) * 2^n * 2^n := by
    unfold weight Lagrange.basis Lagrange.basisDivisor
    rw [prod_mul_distrib, ← map_prod, prod_inv_distrib, coeff_C_mul, abs_mul]
    apply mul_le_mul (node_den n i (Nat.le_of_lt_succ (mem_range.mp hi))) _
      (abs_nonneg _) (by positivity)
    have h := num_bound ((range (n+1)).erase i) (node n)
      (fun j hj => node_abs n j (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2))) k
    rw [card_erase_of_mem hi, card_range, Nat.add_sub_cancel] at h
    exact h
  apply (sum_le_sum aux).trans
  rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow, ← mul_pow]
  norm_num

variable {ι : Type} [Fintype ι] [DecidableEq ι]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L156-L177 (via LTS Wiki)
lemma tensor_id (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ n k l : ℕ, l ≤ n →
    ∑ i ∈ range (n+1), w n k i * node n i ^ l = if l = k then 1 else 0)
    (e d : ι →₀ ℕ) (h : ∑ i, d i = ∑ i, e i) :
    (∑ x ∈ Fintype.piFinset (fun i => range (e i+1)),
      (∏ i, w (e i) (e i) (x i)) * ∏ i, node (e i) (x i) ^ d i) =
    if d = e then 1 else 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← prod_univ_sum (fun i => range (e i+1))
    (fun i j => w (e i) (e i) j * node (e i) j ^ d i)]
  split
  next he =>
    subst d
    exact prod_eq_one fun i _ => by rw [hw _ _ _ le_rfl, if_pos rfl]
  next he =>
    have : ∃ i, d i < e i := by
      by_contra! hle
      have hh : ∃ i, e i < d i := by
        by_contra! hge
        exact he (Finsupp.ext fun i => le_antisymm (hge i) (hle i))
      obtain ⟨i, hi⟩ := hh
      exact (sum_lt_sum (fun j (_ : j ∈ univ) => hle j) ⟨i, mem_univ i, hi⟩).ne h.symm
    obtain ⟨i, hi⟩ := this
    exact prod_eq_zero (mem_univ i) (by rw [hw _ _ _ hi.le, if_neg hi.ne])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L179-L186 (via LTS Wiki)
lemma tensor_norm (w : ℕ → ℕ → ℕ → ℝ)
    (hb : ∀ n k : ℕ, ∑ i ∈ range (n+1), |w n k i| ≤ 8^n)
    (e : ι →₀ ℕ) :
    (∑ x ∈ Fintype.piFinset (fun i => range (e i+1)),
      |∏ i, w (e i) (e i) (x i)|) ≤ 8 ^ (∑ i, e i) := by
  simp_rw [abs_prod]
  rw [← prod_univ_sum (fun i => range (e i+1)) (fun i j => |w (e i) (e i) j|),
      ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun _ _ => hb _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L188-L194 (via LTS Wiki)
lemma weighted {α : Type} (s : Finset α) (a f : α → ℝ) {B C : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, |f i| ≤ B) (hc : ∑ i ∈ s, |a i| ≤ C) :
    |∑ i ∈ s, a i * f i| ≤ C * B := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hB)
  rw [sum_mul]
  exact sum_le_sum fun i hi => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L196-L251 (via LTS Wiki)
lemma box (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ n k l : ℕ, l ≤ n →
    ∑ i ∈ range (n+1), w n k i * node n i ^ l = if l = k then 1 else 0)
    (hb : ∀ n k : ℕ, ∑ i ∈ range (n+1), |w n k i| ≤ 8^n)
    (ha : ∀ n i : ℕ, i ≤ n → |node n i| ≤ 1)
    (S : ℕ) (D : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → ℝ)
    (hd : ∀ d ∈ D, ∑ i, d i ≤ S) (B : ℝ) (hp : 0 ≤ B)
    (H : ∀ z : ι → ℝ, (∀ i, |z i| ≤ 1) → |∑ d ∈ D, a d * ∏ i, z i ^ d i| ≤ B)
    (e : ι →₀ ℕ) (he : e ∈ D) : |a e| ≤ 2^(6*S)*B := by
  let k := ∑ i, e i
  let A := D.filter (fun d => ∑ i, d i = k)
  have heA : e ∈ A := mem_filter.mpr ⟨he, rfl⟩
  have hom (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) :
      |∑ d ∈ A, a d * ∏ i, z i ^ d i| ≤ 8^S * B := by
    let g := fun j => ∑ d ∈ D, a d * ∏ i, (node S j * z i) ^ d i
    have hg : ∀ j ∈ range (S+1), |g j| ≤ B := by
      intro j hj
      apply H
      intro i
      rw [abs_mul]
      exact mul_le_one₀ (ha _ _ (Nat.le_of_lt_succ (mem_range.mp hj))) (abs_nonneg _) (hz i)
    have h := weighted _ (w S k) g hp hg (hb _ _)
    unfold g at h
    simp_rw [mul_sum] at h
    rw [sum_comm] at h
    suffices hEq : (∑ d ∈ D, ∑ j ∈ range (S+1),
        w S k j * (a d * ∏ i, (node S j * z i) ^ d i)) =
        ∑ d ∈ A, a d * ∏ i, z i ^ d i by rw [← hEq]; exact h
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun d hd' => ?_
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← show (∑ j ∈ range (S+1), w S k j * node S j ^ (∑ i, d i)) *
        (a d * ∏ i, z i ^ d i) = (if ∑ i, d i = k then a d * ∏ i, z i ^ d i else 0) by
          rw [hw _ _ _ (hd d hd'), ite_mul, one_mul, zero_mul], sum_mul]
    exact sum_congr rfl fun j _ => by ring
  let grid := Fintype.piFinset (fun i => range (e i+1))
  let wt := fun x : ι → ℕ => ∏ i, w (e i) (e i) (x i)
  let g := fun x : ι → ℕ => ∑ d ∈ A, a d * ∏ i, node (e i) (x i) ^ d i
  have hg : ∀ x ∈ grid, |g x| ≤ 8^S * B :=
    fun x hx => hom _ fun i => ha _ _ (Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hx i)))
  have h := weighted grid wt g (by positivity) hg (tensor_norm w hb e)
  have hEq : (∑ x ∈ grid, wt x * g x) = a e := by
    unfold g
    simp_rw [mul_sum]
    rw [sum_comm]
    have aux (d) (hd' : d ∈ A) :
        (∑ x ∈ grid, wt x * (a d * ∏ i, node (e i) (x i) ^ d i)) =
        (if d = e then 1 else 0) * a d := by
      rw [← tensor_id w hw e d (mem_filter.mp hd').2, sum_mul]
      exact sum_congr rfl fun x _ => by unfold wt; ring
    rw [sum_congr rfl aux]
    simp [ite_mul, heA]
  rw [hEq] at h
  apply h.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp
  calc
    _ ≤ (8:ℝ)^S * 8^S := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd e he)) (by positivity)
    _ = _ := by rw [← mul_pow, pow_mul]; norm_num

open MvPolynomial
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H1.R1.H1.R1.H1.lean#L254-L289 (via LTS Wiki)
lemma scaled (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ n k l : ℕ, l ≤ n →
    ∑ i ∈ range (n+1), w n k i * node n i ^ l = if l = k then 1 else 0)
    (hb : ∀ n k : ℕ, ∑ i ∈ range (n+1), |w n k i| ≤ 8^n)
    (ha : ∀ n i : ℕ, i ≤ n → |node n i| ≤ 1)
    : ThinBoxes.coeffBound := by
  intro m S P r B hd hr h e he
  let R := fun i : Fin m × Fin 3 => if i.2 = 2 then r i.1 else (1:ℝ)
  let a := fun d : (Fin m × Fin 3) →₀ ℕ => (↑(P.coeff d : ℤ) : ℝ) * ∏ i, R i ^ d i
  have hp : 0 ≤ B := (abs_nonneg _).trans (h (fun _ => 0) fun i => by simp [(hr i).le])
  have deg : ∀ d ∈ P.support, ∑ i, d i ≤ S := by
    intro d hmem
    have H := (le_totalDegree hmem).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp)] at H
    exact H
  have bound : ∀ z : Fin m × Fin 3 → ℝ, (∀ i, |z i| ≤ 1) →
      |∑ d ∈ P.support, a d * ∏ i, z i ^ d i| ≤ B := by
    intro z hz
    have hz' : ∀ i, |R (i,0) * z (i,0)| ≤ 1 ∧ |R (i,1) * z (i,1)| ≤ 1 ∧
        |R (i,2) * z (i,2)| ≤ r i := by
      intro i
      simp only [R, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        if_false, if_true, one_mul]
      refine ⟨hz _, hz _, ?_⟩
      rw [abs_mul, abs_of_pos (hr i)]
      exact mul_le_of_le_one_right (hr i).le (hz _)
    have H := h (fun i => R i * z i) hz'
    change |P.eval₂ (algebraMap ℤ ℝ) (fun i => R i * z i)| ≤ B at H
    rw [eval₂_eq'] at H
    simpa only [a, mul_pow, prod_mul_distrib, mul_assoc, algebraMap_int_eq, Int.coe_castRingHom] using H
  have H := box w hw hb ha S P.support a deg B hp bound e he
  apply le_trans _ H
  unfold a
  rw [abs_mul, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, R, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, if_false, if_true, one_pow, one_mul]
  have hc : 1 ≤ |(↑(P.coeff e : ℤ) : ℝ)| := by
    have hi := MvPolynomial.mem_support_iff.mp he
    exact_mod_cast (show (1:ℤ) ≤ |P.coeff e| by have := abs_pos.mpr hi; omega)
  exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hc)

lemma bound : ThinBoxes.coeffBound := scaled weight extract weight_norm node_abs
end BoxInterpolation

open Real Finset OMA.R_oeis_a346308_R2_H3_R1 OMA.R_oeis_a346308_R2_H3_R1_H2_R1
open scoped Classical

namespace CommonJumps

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L33-L39 (via LTS Wiki)
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  ∃ S : Finset (ℤ × ℤ × ℤ), (∀ v ∈ S, v ≠ 0) ∧
    ∀ h k z : ℤ, h ≠ 0 → k ≠ 0 →
      (|(h:ℝ)| + |(k:ℝ)|) * (|(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z|)^32 < 1 →
      ∃ v ∈ S, v.1*h + v.2.1*k + v.2.2*z = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L45-L50 (via LTS Wiki)
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let F := {x : ℝ | ∃ u v w : ℤ, u*v*w = 0 ∧ x = u + v*a + w*b}
  ∀ x ∈ F, ∀ y ∈ F, ∃ C : ℝ, 1 ≤ C ∧
    ∀ i j : ℤ, i ≠ 0 → i*x+j*y ≠ 0 → 1 ≤ |(i:ℝ)| * (C * |(i:ℝ)|^2 * |i*x+j*y|)^32

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L53-L72 (via LTS Wiki)
lemma mixed_ne (h k z : ℤ) (hh : h ≠ 0) (hk : k ≠ 0) :
    (h:ℝ)*(1/√2)+k*(1/√3)-z ≠ 0 := by
  let a := (1:ℝ)/√2
  let b := (1:ℝ)/√3
  have ha : a^2 = 1/2 := by unfold a; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hb : b^2 = 1/3 := by unfold b; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hab : 6*(a*b) = √6 := by
    apply (pow_left_inj₀ (by unfold a b; positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow,mul_pow,ha,hb,Real.sq_sqrt (by norm_num)]
    norm_num
  intro eq
  change (h:ℝ)*a+k*b-z = 0 at eq
  have hsq := congrArg (fun x : ℝ => x^2) (sub_eq_zero.mp eq)
  have he : ((2*h*k:ℤ):ℝ)*√6 = ((6*z^2-3*h^2-2*k^2:ℤ):ℝ) := by
    rw [← hab]
    push_cast
    linear_combination 6*hsq - 6*(h:ℝ)^2*ha - 6*(k:ℝ)^2*hb
  have hi : Irrational (√6) := by
    simpa using irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (6:ℕ) by decide +kernel)
  exact (hi.intCast_mul (show 2*h*k ≠ 0 by exact mul_ne_zero (mul_ne_zero (by decide) hh) hk)).ne_int _ he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L74-L86 (via LTS Wiki)
lemma square_est {x y c d L : ℝ} (h : 1 ≤ c * x^2 * |L|) (g : 1 ≤ d * y^2 * |L|)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    1 ≤ max c d * x * y * |L| := by
  rw [mul_assoc (max c d) x y]
  rcases le_total x y with e|e
  · rw [sq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left c d) (mul_le_mul_of_nonneg_left e hx) (by positivity)
        (hc.trans (le_max_left _ _))) (abs_nonneg _))
  · rw [sq] at g
    exact g.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right c d) (mul_le_mul_of_nonneg_right e hy) (by positivity)
        (hd.trans (le_max_right _ _))) (abs_nonneg _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L88-L92 (via LTS Wiki)
lemma unsqueeze {M P T : ℝ} (ht : 0 < T) (hp : 0 ≤ P)
    (hm : M ≤ T^32) (hb : 1 ≤ M*P^32) : 1 ≤ T*P := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg ht.le hp) (by decide : 32 ≠ 0)).mp
  rw [one_pow,mul_pow]
  exact hb.trans (mul_le_mul_of_nonneg_right hm (by positivity))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L94-L109 (via LTS Wiki)
lemma binary_scale (h2 : H2) :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    let F := {x : ℝ | ∃ u v w : ℤ, u*v*w = 0 ∧ x = u + v*a + w*b}
    ∀ x ∈ F, ∀ y ∈ F, ∀ w : ℤ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (i j : ℤ) (L T : ℝ), i ≠ 0 → w ≠ 0 → L ≠ 0 →
      0 < T → |(i:ℝ)| ≤ T^32 → i*x+j*y = w*L → 1 ≤ C*T * |(i:ℝ)|^2 * |L| := by
  intro a b F x hx y hy w
  obtain ⟨c,hc,e⟩ := h2 x hx y hy
  have hc' : 0 ≤ c := by linarith
  refine ⟨c*|(w:ℝ)|,by positivity,?_⟩
  intro i j L T hi hw hL hT hb he
  have ne : i*x+j*y ≠ 0 := by rw [he]; exact mul_ne_zero (by exact_mod_cast hw) hL
  have g := unsqueeze hT (by positivity) hb (e i j hi ne)
  rw [he,abs_mul] at g
  linarith only [g]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L114-L158 (via LTS Wiki)
set_option maxHeartbeats 1100000 in
lemma on_plane (h2 : H2) (u v w : ℤ) (hn : (u,v,w) ≠ (0 : ℤ × ℤ × ℤ)) :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h k z : ℤ) (T : ℝ), h ≠ 0 → k ≠ 0 →
      0 < T → |(h:ℝ)| ≤ T^32 → |(k:ℝ)| ≤ T^32 → u*h+v*k+w*z = 0 →
      1 ≤ C*T * |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z| := by
  intro a b
  let F := {x : ℝ | ∃ i j l : ℤ, i*j*l = 0 ∧ x = i + j*a + l*b}
  by_cases hw : w = 0
  · subst w
    have fx : v*a-u*b ∈ F := ⟨0,v,-u,by simp,by push_cast;ring⟩
    have fy : u*b-v*a ∈ F := ⟨0,-v,u,by simp,by push_cast;ring⟩
    have fi (d : ℤ) : -(d:ℝ) ∈ F := ⟨-d,0,0,by simp,by simp⟩
    obtain ⟨c,hc,ec⟩ := binary_scale h2 _ fx _ (fi v) v
    obtain ⟨d,hd,ed⟩ := binary_scale h2 _ fy _ (fi u) u
    refine ⟨max c d, hc.trans (le_max_left _ _),?_⟩
    intro h k z T hh hk ht hx hy e
    have hu : u ≠ 0 := by
      intro hu
      have hv : v = 0 := by simpa [hu,hk] using e
      exact hn (by simp [hu,hv])
    have hv : v ≠ 0 := by intro hv; simp [hv,hh,hu] at e
    have re : (u:ℝ)*h+v*k = 0 := by exact_mod_cast (show u*h+v*k = 0 by simpa using e)
    have he : (h:ℝ)*a+k*b-z ≠ 0 := mixed_ne h k z hh hk
    rw [mul_comm (max c d), mul_max_of_nonneg _ _ ht.le]
    apply square_est _ _ (abs_nonneg _) (abs_nonneg _) (by positivity) (by positivity)
    · rw [mul_comm T c]
      exact ec h z _ T hh hv he ht hx (by linear_combination -b*re)
    · rw [mul_comm T d]
      exact ed k z _ T hk hu he ht hy (by linear_combination -a*re)
  · have fx : (u:ℝ)+w*a ∈ F := ⟨u,w,0,by simp,by simp⟩
    have fy : (v:ℝ)+w*b ∈ F := ⟨v,0,w,by simp,by simp⟩
    obtain ⟨c,hc,ec⟩ := binary_scale h2 _ fx _ fy w
    obtain ⟨d,hd,ed⟩ := binary_scale h2 _ fy _ fx w
    refine ⟨max c d, hc.trans (le_max_left _ _),?_⟩
    intro h k z T hh hk ht hx hy e
    have re : (u:ℝ)*h+v*k+w*z = 0 := by exact_mod_cast e
    have he : (h:ℝ)*a+k*b-z ≠ 0 := mixed_ne h k z hh hk
    rw [mul_comm (max c d), mul_max_of_nonneg _ _ ht.le]
    apply square_est _ _ (abs_nonneg _) (abs_nonneg _) (by positivity) (by positivity)
    · rw [mul_comm T c]
      exact ec h k _ T hh hw he ht hx (by linear_combination re)
    · rw [mul_comm T d]
      exact ed k h _ T hk hw he ht hy (by linear_combination re)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L160-L188 (via LTS Wiki)
lemma mixed_bound (h1 : H1) (h2 : H2) :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    ∃ C : ℝ, 8 ≤ C ∧ ∀ (T : ℝ), 0 < T → ∀ h k z : ℤ, h ≠ 0 → k ≠ 0 →
      |(h:ℝ)| + |(k:ℝ)| ≤ T^32 →
      1 ≤ C*T * |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z| := by
  intro a b
  obtain ⟨S,hn,hs⟩ := h1
  have one (p : ℤ × ℤ × ℤ) (hp : p ∈ S) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (h k z : ℤ) (T : ℝ), h ≠ 0 → k ≠ 0 →
        0 < T → |(h:ℝ)| ≤ T^32 → |(k:ℝ)| ≤ T^32 → p.1*h+p.2.1*k+p.2.2*z = 0 →
        1 ≤ C*T * |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z| :=
    on_plane h2 _ _ _ (hn p hp)
  choose! c hc he using one
  obtain ⟨M,hM⟩ := (S.image c).exists_le
  refine ⟨max 8 M,le_max_left _ _,?_⟩
  intro T ht h k z hh hk hb
  let P := |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z|
  by_cases bad : (|(h:ℝ)| + |(k:ℝ)|) * P^32 < 1
  · obtain ⟨p,hp,hrel⟩ := hs h k z hh hk bad
    have hl := he p hp h k z T hh hk ht
      (by linarith [abs_nonneg (k:ℝ)]) (by linarith [abs_nonneg (h:ℝ)]) hrel
    have hm : c p ≤ max 8 M := (hM _ (mem_image_of_mem c hp)).trans (le_max_right _ _)
    exact hl.trans (by gcongr)
  · have e := unsqueeze ht (by unfold P; positivity) hb (le_of_not_gt bad)
    have hM' : (1:ℝ) ≤ max 8 M := (by norm_num : (1:ℝ) ≤ 8).trans (le_max_left _ _)
    have hge := le_mul_of_one_le_left (zero_le_one.trans e) hM'
    unfold P at *
    exact (e.trans hge).trans_eq (by ring)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L190-L213 (via LTS Wiki)
lemma axis_sep {a : ℝ}
    (sep : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*a-z|)
    {D : ℝ} (hD : 8 ≤ D) (i z : ℤ) (hi : i ≠ 0) :
    1 ≤ D * max 1 |(i:ℝ)| * |i*a-z| := by
  have large : (1:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hp := Int.natAbs_pos.mpr hi
  have hn : (i.natAbs:ℝ) = |(i:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs,Int.cast_abs]
  have h (w : ℤ) : 1 ≤ 8 * |(i:ℝ)| * (|i.natAbs*a-w|) := by
    have e := sep i.natAbs hp i.natAbs hp le_rfl w
    rw [div_le_iff₀ (by positivity)] at e
    rw [← hn]
    linarith only [e]
  have hh : 1 ≤ 8 * |(i:ℝ)| * |i*a-z| := by
    rcases le_total 0 (i:ℝ) with hi|hi
    · have e := h z
      rw [hn, abs_of_nonneg hi] at e
      rwa [abs_of_nonneg hi]
    · have e := h (-z)
      rw [hn, Int.cast_neg,abs_of_nonpos hi,neg_mul,neg_sub_neg,abs_sub_comm (z:ℝ)] at e
      rwa [abs_of_nonpos hi]
  rw [max_eq_right large]
  exact hh.trans (by gcongr)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L215-L235 (via LTS Wiki)
lemma all_forms {a b C T : ℝ} {m : ℕ} (hc : 8 ≤ C) (ht : 1 ≤ T)
    (hm : 2*(m:ℝ) ≤ T^32)
    (mx : ∀ h k z : ℤ, h ≠ 0 → k ≠ 0 →
      |(h:ℝ)|+|(k:ℝ)| ≤ T^32 → 1 ≤ C*T * |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z|)
    (sa : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*a-z|)
    (sb : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*b-z|) :
    ∀ h k z : ℤ, h ≠ 0 ∨ k ≠ 0 → |(h:ℝ)| ≤ m → |(k:ℝ)| ≤ m →
      1 ≤ C*T * max 1 |(h:ℝ)| * max 1 |(k:ℝ)| * |h*a+k*b-z| := by
  have hct := hc.trans (le_mul_of_one_le_right (by linarith) ht)
  intro h k z ne hh hk
  by_cases hz : h = 0
  · subst h
    simpa using axis_sep sb hct k z (ne.resolve_left (by simp))
  by_cases kz : k = 0
  · subst k
    simpa using axis_sep sa hct h z hz
  rw [max_eq_right (by exact_mod_cast Int.one_le_abs hz : (1:ℝ) ≤ |(h:ℝ)|),
    max_eq_right (by exact_mod_cast Int.one_le_abs kz : (1:ℝ) ≤ |(k:ℝ)|)]
  exact mx h k z hz kz (by linarith)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L238-L266 (via LTS Wiki)
lemma spaced_card {α : Type} (s : Finset α) (x : α → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i ∈ s, 1 ≤ |x i| ∧ |x i| ≤ u)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j|) :
    (s.card:ℝ) ≤ 4*u := by
  rcases s.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp only [e,card_empty,Nat.cast_zero]; positivity
  have hu' := (h a ha).1.trans (h a ha).2
  have inj : Set.InjOn (fun i => ⌊x i⌋) ↑s := by
    intro i hi j hj he
    by_contra ne
    have se := sep i hi j hj ne
    change ⌊x i⌋ = ⌊x j⌋ at he
    have e : (⌊x i⌋:ℝ) = ⌊x j⌋ := by rw [he]
    apply se.not_gt
    rw [abs_lt]
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i),
      Int.floor_le (x j), Int.lt_floor_add_one (x j)]
  have maps : Set.MapsTo (fun i => ⌊x i⌋) ↑s ↑(Icc ⌊-u⌋ ⌊u⌋) := by
    intro i hi
    obtain ⟨l,r⟩ := abs_le.mp (h i hi).2
    exact mem_Icc.mpr ⟨Int.floor_mono l,Int.floor_mono r⟩
  have hc := card_le_card_of_injOn _ maps inj
  rw [Int.card_Icc] at hc
  have hh : 0 ≤ ⌊u⌋ + 1 - ⌊-u⌋ := by
    have := Int.floor_mono (show -u ≤ u by linarith)
    omega
  have hc' : (s.card:ℤ) ≤ ⌊u⌋ + 1 - ⌊-u⌋ := by omega
  have hc'' : (s.card:ℝ) ≤ (⌊u⌋:ℝ) + 1 - ⌊-u⌋ := by exact_mod_cast hc'
  linarith [Int.floor_le u, Int.lt_floor_add_one (-u)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L268-L276 (via LTS Wiki)
lemma two_bin (K : ℕ) (x : ℝ) (hx : 1 ≤ x) (hk : x ≤ 2^K) :
    ∃ i ∈ range (K+1), (2:ℝ)^i ≤ x ∧ x ≤ 2 * 2^i := by
  induction K with
  | zero => exact ⟨0,by simp,by simpa,by norm_num at hk ⊢;linarith⟩
  | succ K ih =>
    by_cases h : x ≤ 2^K
    · obtain ⟨i,hi,l,r⟩ := ih h
      exact ⟨i,mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)),l,r⟩
    · exact ⟨K,mem_range.mpr (by omega),le_of_not_ge h,by rw [pow_succ,mul_comm] at hk; exact hk⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L278-L297 (via LTS Wiki)
lemma collect {α : Type} (s : Finset α) (v f : α → ℝ) {K : ℕ} {B : ℝ}
    (bounds : ∀ p ∈ s, 1 ≤ v p ∧ v p ≤ 2^K)
    (box : ∀ (X : ℝ), 0 < X → ∀ t ⊆ s, (∀ p ∈ t, X ≤ v p ∧ v p ≤ 2*X) →
        ∑ p ∈ t, f p ≤ B) :
    ∑ p ∈ s, f p ≤ ((K:ℝ)+1)*B := by
  have h (p : α) : ∃ i ∈ range (K+1), p ∈ s → (2:ℝ)^i ≤ v p ∧ v p ≤ 2*2^i := by
    by_cases hp : p ∈ s
    · obtain ⟨i,hi,e⟩ := two_bin K _ (bounds p hp).1 (bounds p hp).2
      exact ⟨i,hi,fun _ => e⟩
    · exact ⟨0,by simp,by simp [hp]⟩
  choose g hg ge using h
  rw [← sum_fiberwise_of_maps_to (s:=s) (t:=range (K+1)) (g:=g) (fun i _ => hg i) f]
  have hle (i : ℕ) (_ : i ∈ range (K+1)) :
      ∑ p ∈ s with g p = i, f p ≤ B := by
    apply box (2^i) (by positivity) _ (filter_subset _ _)
    intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    rw [← he]
    exact ge p hs
  exact (sum_le_sum hle).trans_eq (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L301-L709 (via LTS Wiki)
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4000 in
lemma grid_bound {m n K : ℕ} {a b D : ℝ} (hn : 0 < n) (hnm : n < m)
    (hmK : (m:ℝ) ≤ 2^K) (hD : 0 < D)
    (guard : ∀ h k z : ℤ, h ≠ 0 ∨ k ≠ 0 → |(h:ℝ)| ≤ m → |(k:ℝ)| ≤ m →
      1 ≤ D * max 1 |(h:ℝ)| * max 1 |(k:ℝ)| * |h*a + k*b - z|)
    (A B : ℤ) (hx : m*|a-(A:ℝ)/m| * n ≤ 1/16) (hy : m*|b-(B:ℝ)/m| * n ≤ 1/16) :
    let delta (x : ℝ) (i : ℕ) : ℝ :=
      Int.fract ((i+1:ℕ) * x) - Int.fract (i*x)
    let x := (A:ℝ)/m
    let y := (B:ℝ)/m
    |∑ i ∈ range n, delta x i * delta y i| ≤ ((K:ℝ)+1)^3 * (256*D) := by
  intro delta x y
  let wave (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

  have wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
    simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]

  have wave_int (x : ℤ) : wave x = 1 := by
    simpa only [wave, Complex.ofReal_intCast] using Complex.exp_int_mul_two_pi_mul_I x

  have wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
    simp [wave, Complex.norm_exp]

  have wave_pow (x : ℝ) (i : ℕ) : wave (i*x) = wave x ^ i := by
    simp only [wave, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

  have wave_sub_int (x : ℝ) (z : ℤ) : wave (x-z) = wave x := by
    rw [sub_eq_add_neg, ← Int.cast_neg, wave_add, wave_int, mul_one]
  have wave_chord (x : ℝ) : ‖wave x - 1‖ = 2 * |Real.sin (π*x)| := by
    let z := ((π*x:ℝ):ℂ) * Complex.I
    have e : wave x - 1 = 2 * Complex.I * (Real.sin (π*x):ℂ) * Complex.exp z := by
      have ee : wave x = Complex.exp (z+z) := by
        unfold wave z
        push_cast
        congr 1
        ring
      rw [ee, Complex.ofReal_sin, Complex.sin, Complex.exp_add, neg_mul]
      change _ = 2 * Complex.I * ((Complex.exp (-z) - Complex.exp z) * Complex.I / 2) * Complex.exp z
      rw [Complex.exp_neg]
      have h := Complex.exp_ne_zero z
      field_simp
      linear_combination (Complex.exp z ^ 2 - 1) * Complex.I_sq
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    simp [z,Complex.norm_exp]

  have wave_lower (x : ℝ) (hx : |x| ≤ 1/2) : 4 * |x| ≤ ‖wave x - 1‖ := by
    rw [wave_chord]
    have hp := Real.pi_pos
    have h := Real.mul_le_sin (x:=π*|x|) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hx hp.le])
    rw [show 2 / π * (π * |x|) = 2 * |x| by field_simp] at h
    rcases le_total 0 x with h'|h'
    · rw [abs_of_nonneg h'] at h ⊢
      linarith [le_abs_self (Real.sin (π*x))]
    · rw [abs_of_nonpos h',mul_neg π,Real.sin_neg] at h
      rw [abs_of_nonpos h']
      linarith [neg_le_abs (Real.sin (π*x))]

  let modes (m : ℕ) : Finset ℤ :=
    ((range m).image (fun i : ℕ => (i:ℤ) - ↑(m/2))).erase 0

  have mode_bounds {m : ℕ} {h : ℤ} (hh : h ∈ modes m) :
      h ≠ 0 ∧ 2*|h| ≤ (m:ℤ) := by
    obtain ⟨hn,hs⟩ := mem_erase.mp hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [mem_range] at hi
    exact ⟨hn,by rw [abs_eq_max_neg]; simp only [max_def]; split <;> omega⟩

  have wave_ne {x : ℝ} (hl : 0 < x) (hr : x < 1) : wave x ≠ 1 := by
    intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
    have hn' : (x:ℂ) = n := mul_right_cancel₀ (by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) hn
    have hx : x = n := by exact_mod_cast hn'
    have : (0:ℤ) < n := by exact_mod_cast hl.trans_eq hx
    have : n < (1:ℤ) := by exact_mod_cast hx.symm.trans_lt hr
    omega

  -- Summing the nonconstant characters at a nonzero residue gives minus one.
  have wave_ortho {m j : ℕ} (hj : 0 < j) (hjm : j < m) :
      (∑ h ∈ modes m, wave (h * ((j:ℝ)/m))) = -1 := by
    let f (i : ℕ) : ℤ := i - ↑(m/2)
    let x := (j:ℝ)/m
    have hm : 0 < (m:ℝ) := by exact_mod_cast (hj.trans hjm)
    have hx : wave x ≠ 1 := wave_ne (by unfold x; positivity) ((div_lt_one hm).mpr
      (by exact_mod_cast hjm))
    have he : wave x ^ m = 1 := by
      rw [← wave_pow,show (m:ℝ)*x = j by unfold x; field_simp]
      exact_mod_cast wave_int (j:ℤ)
    have hz : (∑ i ∈ range m, wave x ^ i) = 0 := by
      have H := geom_sum_mul (wave x) m
      rw [he, sub_self] at H
      exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hx)
    have hi : Set.InjOn f ↑(range m) := by
      intro i _ k _ h
      unfold f at h
      omega
    have h0 : (0:ℤ) ∈ (range m).image f := mem_image.mpr
      ⟨m/2,mem_range.mpr (by omega),sub_self _⟩
    have ht := add_sum_erase ((range m).image f) (fun h : ℤ => wave (h*x)) h0
    rw [sum_image hi] at ht
    have e (i : ℕ) : wave (f i * x) = wave x ^ i * wave (-((m/2:ℕ):ℝ)*x) := by
      unfold f
      simp only [Int.cast_sub,Int.cast_natCast]
      rw [sub_eq_add_neg,add_mul,wave_add,wave_pow]
    simp_rw [e] at ht
    rw [← Finset.sum_mul, hz, zero_mul, Int.cast_zero,zero_mul] at ht
    have h1 : wave 0 = 1 := by simp [wave]
    rw [h1] at ht
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ht)

  have mode_lower {m : ℕ} {h : ℤ} (hm : 0 < m) (hh : h ∈ modes m) :
      4 * |(h:ℝ)| ≤ (m:ℝ) * ‖wave (h/m) - 1‖ := by
    have hu : 2 * |(h:ℝ)| ≤ m := by exact_mod_cast (mode_bounds hh).2
    have hp : (0:ℝ) < m := by positivity
    have h' := wave_lower ((h:ℝ)/m) (by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]; linarith)
    rw [abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp,mul_comm _ (m:ℝ)] at h'
    exact h'

  let coef (m : ℕ) (h : ℤ) : ℂ :=
    -wave (h/m) / ((m:ℂ) * (wave (h/m)-1))

  have coef_bound {m : ℕ} {h : ℤ} (hm : 0 < m) (hh : h ∈ modes m) :
      ‖coef m h‖ * (4 * |(h:ℝ)|) ≤ 1 := by
    have hh' : (0:ℝ) < |(h:ℝ)| := abs_pos.mpr (by exact_mod_cast (mode_bounds hh).1)
    have hl := mode_lower hm hh
    unfold coef
    rw [norm_div,norm_mul,norm_neg,wave_norm,Complex.norm_natCast]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by linarith : 0 < (m:ℝ)*‖wave (h/m)-1‖)).mpr (by linarith)

  have coef_eval {m : ℕ} {h : ℤ} (hm : 0 < m) (hh : h ∈ modes m) (j : ℕ) :
      (m:ℂ) * (coef m h * (wave (h*((j:ℝ)/m))-1)) =
      -(∑ i ∈ range j, wave (h*(((i+1:ℕ):ℝ)/m))) := by
    let z := wave (h/m)
    have hz : z-1 ≠ 0 := by
      have hl := mode_lower hm hh
      have hh' : (0:ℝ) < |(h:ℝ)| := abs_pos.mpr (by exact_mod_cast (mode_bounds hh).1)
      intro eq
      change wave (h/m) - 1 = 0 at eq
      rw [eq,norm_zero, mul_zero] at hl
      linarith
    have e (i : ℕ) : wave (h*((i:ℝ)/m)) = z^i := by
      unfold z
      rw [← wave_pow]; congr 1; ring
    simp_rw [e, pow_succ]
    rw [← Finset.sum_mul]
    change (m:ℂ) * (-z / ((m:ℂ)*(z-1)) * (z^j-1)) = _
    rw [← geom_sum_mul z j]
    have hp : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp

  -- Reduce z to its representative j in [0,m). Sum orthogonality from 1 to j,
  -- using coef_eval for the geometric progression along each mode.
  have frac_dft {m : ℕ} (hm : 0 < m) (z : ℤ) :
      Complex.ofReal (Int.fract ((z:ℝ)/m)) =
        ∑ h ∈ modes m, coef m h * (wave (h*((z:ℝ)/m))-1) := by
    let t := (z:ℝ)/m
    let l := ⌊t⌋
    let v := z-(m:ℤ)*l
    have hp : (0:ℝ) < m := by positivity
    have hv : (v:ℝ) = m * Int.fract t := by
      unfold v l Int.fract
      push_cast
      unfold t
      field_simp
    have hv' : 0 ≤ v := by
      have h : 0 ≤ (v:ℝ) := hv.symm ▸ mul_nonneg hp.le (Int.fract_nonneg _)
      exact_mod_cast h
    let j := v.toNat
    have hj : (j:ℝ) = m * Int.fract t := by
      rw [← hv]
      exact_mod_cast Int.toNat_of_nonneg hv'
    have hj' : j < m := by
      have h : (j:ℝ) < m := by rw [hj]; exact mul_lt_of_lt_one_right hp (Int.fract_lt_one _)
      exact_mod_cast h
    have hfrac : (j:ℝ)/m = Int.fract t := (div_eq_iff hp.ne').mpr (by rw [hj,mul_comm])
    have e (h : ℤ) : wave (h*((z:ℝ)/m)) = wave (h*((j:ℝ)/m)) := by
      rw [hfrac, Int.fract, mul_sub, ← Int.cast_mul, wave_sub_int]
    apply mul_left_cancel₀ (show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne')
    rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,hj.symm,Complex.ofReal_natCast,
      Complex.ofReal_natCast, mul_sum]
    simp_rw [e]
    rw [sum_congr rfl (fun h hh => coef_eval hm hh j),sum_neg_distrib,sum_comm]
    rw [sum_congr rfl (fun i hi => wave_ortho (Nat.succ_pos i)
      (lt_of_le_of_lt (mem_range.mp hi) hj'))]
    simp

  let weight (m : ℕ) (x : ℝ) (h : ℤ) := coef m h * (wave (h*x) - 1)

  have weight_bound {m : ℕ} (hm : 0 < m) {h : ℤ} (hh : h ∈ modes m) (x : ℝ) :
      ‖weight m x h‖ * |(h:ℝ)| ≤ 1 := by
    have e : ‖wave (h*x)-1‖ ≤ 2 := by
      exact (norm_sub_le _ _).trans (by rw [wave_norm,norm_one];norm_num)
    unfold weight
    rw [norm_mul]
    have l := coef_bound hm hh
    calc
      _ ≤ ‖coef m h‖ * 2 * |(h:ℝ)| := by gcongr
      _ ≤ 1 := by linarith [mul_nonneg (norm_nonneg (coef m h)) (abs_nonneg (h:ℝ))]

  have delta_dft {m : ℕ} (hm : 0 < m) (z : ℤ) (i : ℕ) :
      let x := (z:ℝ)/m
      (delta x i : ℂ) = ∑ h ∈ modes m, weight m x h * wave (i*(h*x)) := by
    intro x
    have e (j : ℕ) : Complex.ofReal (Int.fract (j*x)) =
        ∑ h ∈ modes m, coef m h * (wave (j*(h*x))-1) := by
      have eq : (((j:ℤ)*z:ℤ):ℝ)/m = j*x := by unfold x; push_cast; ring
      rw [← eq, frac_dft hm,eq]
      simp_rw [mul_left_comm (_:ℝ) (j:ℝ) x]
    unfold delta
    rw [Complex.ofReal_sub, e, e, ← sum_sub_distrib]
    apply sum_congr rfl
    intro h _
    rw [Nat.cast_succ,add_mul,one_mul,wave_add]
    unfold weight
    ring

  let mix (x y : ℝ) (p : ℤ × ℤ) : ℝ := p.1*x + p.2*y

  let waves (n : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range n, wave (i*x)

  let mass (m n : ℕ) (x y : ℝ) (p : ℤ × ℤ) : ℝ :=
    ‖weight m x p.1‖ * ‖weight m y p.2‖ * ‖waves n (mix x y p)‖

  have mass_sum {m : ℕ} (hm : 0 < m) (A B : ℤ) (n : ℕ) :
      let x := (A:ℝ)/m
      let y := (B:ℝ)/m
      |∑ i ∈ range n, delta x i * delta y i| ≤
        ∑ p ∈ modes m ×ˢ modes m, mass m n x y p := by
    intro x y
    let f := fun (p : ℤ × ℤ) (i : ℕ) =>
      weight m x p.1 * weight m y p.2 * wave (i * mix x y p)
    have h (i : ℕ) : Complex.ofReal (delta x i * delta y i) =
        ∑ p ∈ modes m ×ˢ modes m, f p i := by
      rw [Complex.ofReal_mul, delta_dft hm A i, delta_dft hm B i, sum_product, sum_mul]
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      dsimp only [f,mix,x,y]
      rw [mul_add,wave_add]
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real,Complex.ofReal_sum]
    simp_rw [h]
    rw [sum_comm]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
    unfold f
    rw [← mul_sum,norm_mul,norm_mul]

  have waves_le (x : ℝ) (n : ℕ) : ‖waves n x‖ ≤ n := by
    exact (norm_sum_le _ _).trans (by simp [wave_norm])

  have waves_near (x : ℝ) (n : ℕ) :
      let z := ⌊x+1/2⌋
      |x-z| ≤ 1/2 ∧ 2*|x-z| * ‖waves n x‖ ≤ 1 := by
    intro z
    have hz : |x-z| ≤ 1/2 := by
      apply abs_le.mpr
      unfold z
      constructor <;> linarith [Int.floor_le (x+1/2), Int.lt_floor_add_one (x+1/2)]
    have ge : waves n x * (wave x - 1) = wave x ^ n - 1 := by
      unfold waves
      simp_rw [wave_pow]
      exact geom_sum_mul _ _
    have h := norm_sub_le (wave x ^ n) 1
    rw [← ge,norm_mul,norm_pow,wave_norm,one_pow,norm_one] at h
    have l := wave_lower _ hz
    rw [wave_sub_int] at l
    exact ⟨hz,by linarith [mul_le_mul_of_nonneg_left l (norm_nonneg (waves n x))]⟩

  -- Round the rational phase x but keep the irrational phase t in the residual.
  -- The factor 1 + norm also covers a zero sum and an exact grid resonance.
  have waves_est {x t : ℝ} {n : ℕ} (hn : 0 < n) (h : |t-x| * n ≤ 1/4) :
      |t-⌊x+1/2⌋| * (1+‖waves n x‖) ≤ 2 := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have d := abs_sub_le t x (⌊x+1/2⌋:ℝ)
    obtain ⟨e,g⟩ := waves_near x n
    have h2 := mul_le_mul_of_nonneg_left (waves_le x n) (abs_nonneg (t-x))
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (t-x))
    linarith only [h,h2,h3,e,g,mul_le_mul_of_nonneg_right d
      (show 0 ≤ 1+‖waves n x‖ by positivity)]

  have mode_lim {m : ℕ} {h : ℤ} (hh : h ∈ modes m) :
      1 ≤ |(h:ℝ)| ∧ 2 * |(h:ℝ)| ≤ m := by
    obtain ⟨hn,hu⟩ := mode_bounds hh
    exact ⟨by exact_mod_cast Int.one_le_abs hn, by exact_mod_cast hu⟩

  have pair_lim {m : ℕ} {h k : ℤ} {X : ℝ}
      (hh : h ∈ modes m) (hk : k ∈ modes m)
      (hx : |(h:ℝ)| ≤ 2*X) (hy : |(k:ℝ)| ≤ 2*X) :
      |((h-k:ℤ):ℝ)| ≤ m ∧ max 1 |((h-k:ℤ):ℝ)| ≤ 4*X := by
    rw [Int.cast_sub]
    obtain ⟨l,r⟩ := mode_lim hh
    obtain ⟨_,t⟩ := mode_lim hk
    have d : |(h:ℝ)-k| ≤ |(h:ℝ)|+|(k:ℝ)| := abs_sub _ _
    exact ⟨by linarith, max_le (by linarith) (by linarith)⟩

  have point_lim {m : ℕ} {h : ℤ} {X : ℝ} (hh : h ∈ modes m)
      (hx : |(h:ℝ)| ≤ 2*X) :
      |(h:ℝ)| ≤ m ∧ max 1 |(h:ℝ)| ≤ 4*X := by
    obtain ⟨l,r⟩ := mode_lim hh
    exact ⟨by linarith, max_le (by linarith) (by linarith)⟩

  -- Within one group, scale true residuals by U = 16 D X Y. The hypothesis on
  -- linear forms applies to both a single mode and the difference of two modes.
  -- The count is at most 8 U / L and each summand is at most 2 L / (X Y).
  have box_mass {a b x y D X Y L : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (hD : 0 < D) (hX : 0 < X) (hY : 0 < Y) (hL : 0 < L)
      (guard : ∀ h k z : ℤ, h ≠ 0 ∨ k ≠ 0 → |(h:ℝ)| ≤ m → |(k:ℝ)| ≤ m →
        1 ≤ D * max 1 |(h:ℝ)| * max 1 |(k:ℝ)| * |h*a + k*b - z|)
      (s : Finset (ℤ × ℤ)) (hs : s ⊆ modes m ×ˢ modes m)
      (hx : ∀ p ∈ s, X ≤ |(p.1:ℝ)| ∧ |(p.1:ℝ)| ≤ 2*X)
      (hy : ∀ p ∈ s, Y ≤ |(p.2:ℝ)| ∧ |(p.2:ℝ)| ≤ 2*Y)
      (hl : ∀ p ∈ s, L ≤ 1+‖waves n (mix x y p)‖ ∧ 1+‖waves n (mix x y p)‖ ≤ 2*L)
      (near : ∀ p ∈ s, |mix a b p - mix x y p| * n ≤ 1/4) :
      ∑ p ∈ s, mass m n x y p ≤ 256*D := by
    let U := D * (4*X) * (4*Y)
    have hu : 0 < U := by unfold U; positivity
    let z (p : ℤ × ℤ) := ⌊mix x y p+1/2⌋
    let f (p : ℤ × ℤ) := U * (mix a b p - z p)
    have sep (h k w : ℤ) (hne : h ≠ 0 ∨ k ≠ 0)
        (hh : |(h:ℝ)| ≤ m ∧ max 1 |(h:ℝ)| ≤ 4*X)
        (hk : |(k:ℝ)| ≤ m ∧ max 1 |(k:ℝ)| ≤ 4*Y) :
        1 ≤ |U * (h*a + k*b - w)| := by
      rw [abs_mul,abs_of_pos hu]
      refine (guard h k w hne hh.1 hk.1).trans ?_
      unfold U
      gcongr
      · exact hh.2
      · exact hk.2
    have modes_mem (p : ℤ × ℤ) (hp : p ∈ s) := mem_product.mp (hs hp)
    have point (p : ℤ × ℤ) (hp : p ∈ s) : 1 ≤ |f p| ∧ |f p| ≤ 2*U/L := by
      obtain ⟨ha,hb⟩ := modes_mem p hp
      refine ⟨sep p.1 p.2 (z p) (.inl (mode_bounds ha).1)
        (point_lim ha (hx p hp).2) (point_lim hb (hy p hp).2),?_⟩
      have ew := waves_est hn (near p hp)
      have dw := mul_le_mul_of_nonneg_left (hl p hp).1 (abs_nonneg (mix a b p - z p))
      unfold f
      rw [abs_mul,abs_of_pos hu,le_div_iff₀ hL]
      have he : |mix a b p - z p| * L ≤ 2 := dw.trans ew
      linarith only [mul_le_mul_of_nonneg_left he hu.le]
    have apart (p : ℤ × ℤ) (hp : p ∈ s) (q : ℤ × ℤ) (hq : q ∈ s) (hne : p ≠ q) :
        1 ≤ |f p - f q| := by
      obtain ⟨pa,pb⟩ := modes_mem p hp
      obtain ⟨qa,qb⟩ := modes_mem q hq
      have ne : p.1-q.1 ≠ 0 ∨ p.2-q.2 ≠ 0 := by
        by_contra! eh
        exact hne (Prod.ext (sub_eq_zero.mp eh.1) (sub_eq_zero.mp eh.2))
      rw [show f p - f q =
          U * (((p.1-q.1:ℤ):ℝ)*a + ((p.2-q.2:ℤ):ℝ)*b - ((z p-z q:ℤ):ℝ)) by
            unfold f mix; push_cast; ring]
      exact sep _ _ _ ne (pair_lim pa qa (hx p hp).2 (hx q hq).2)
        (pair_lim pb qb (hy p hp).2 (hy q hq).2)
    have count := spaced_card s f (by positivity : 0 ≤ 2*U/L) point apart
    have term (p : ℤ × ℤ) (hp : p ∈ s) : mass m n x y p ≤ 2*L/(X*Y) := by
      obtain ⟨ha,hb⟩ := modes_mem p hp
      have e1 := (mul_le_mul_of_nonneg_left (hx p hp).1 (norm_nonneg _)).trans (weight_bound hm ha x)
      have e2 := (mul_le_mul_of_nonneg_left (hy p hp).1 (norm_nonneg _)).trans (weight_bound hm hb y)
      have e3 : ‖waves n (mix x y p)‖ ≤ 2*L := by linarith [(hl p hp).2]
      unfold mass
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = (‖weight m x p.1‖*X)*(‖weight m y p.2‖*Y)*‖waves n (mix x y p)‖ := by ring
        _ ≤ 1*1*(2*L) := by gcongr
        _ = _ := by ring
    refine (sum_le_sum term).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 2*L/(X*Y))).trans_eq ?_
    unfold U
    field_simp
    ring

  have mix_error {m n : ℕ} {a b x y : ℝ}
      (hx : m*|a-x| * n ≤ 1/16) (hy : m*|b-y| * n ≤ 1/16)
      (p : ℤ × ℤ) (hp : p ∈ modes m ×ˢ modes m) :
      |mix a b p - mix x y p| * n ≤ 1/4 := by
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    have e : mix a b p - mix x y p = p.1*(a-x) + p.2*(b-y) := by unfold mix; ring
    have h1 : |(p.1:ℝ)| ≤ m := by linarith [(mode_lim hs).1,(mode_lim hs).2]
    have h2 : |(p.2:ℝ)| ≤ m := by linarith [(mode_lim ht).1,(mode_lim ht).2]
    rw [e]
    calc
      _ ≤ (|p.1*(a-x)| + |p.2*(b-y)|) * n := by gcongr; exact abs_add_le _ _
      _ ≤ (m*|a-x| + m*|b-y|) * n := by rw [abs_mul,abs_mul];gcongr
      _ ≤ 1/4 := by linarith

  have hm := hn.trans hnm
  refine (mass_sum hm A B n).trans ?_
  have bounds (h : ℤ) (hh : h ∈ modes m) : 1 ≤ |(h:ℝ)| ∧ |(h:ℝ)| ≤ 2^K :=
    ⟨(mode_lim hh).1, by linarith [(mode_lim hh).1,(mode_lim hh).2]⟩
  rw [show ((K:ℝ)+1)^3 * (256*D) =
    ((K:ℝ)+1)*(((K:ℝ)+1)*(((K:ℝ)+1)*(256*D))) by ring]
  apply collect _ (fun p : ℤ × ℤ => |(p.1:ℝ)|) _ (fun p hp => bounds _ (mem_product.mp hp).1)
  intro X hX s hs sx
  apply collect _ (fun p : ℤ × ℤ => |(p.2:ℝ)|) _ (fun p hp => bounds _ (mem_product.mp (hs hp)).2)
  intro Y hY t ht ty
  apply collect _ (fun p => 1+‖waves n (mix x y p)‖)
  · intro p _
    have : (n:ℝ) + 1 ≤ m := by exact_mod_cast hnm
    exact ⟨by simp, by linarith [waves_le (mix x y p) n]⟩
  intro L hL u hu ul
  have sub : u ⊆ modes m ×ˢ modes m := hu.trans (ht.trans hs)
  exact box_mass hn hm hD hX hY hL guard u sub (fun p hp => sx p (ht (hu hp)))
    (fun p hp => ty p (hu hp)) ul (fun p hp => mix_error hx hy p (sub hp))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L712-L753 (via LTS Wiki)
lemma rational_match {n m : ℕ} {a : ℝ} {A : ℤ}
    (hn : 0 < n) (hnm : n < m)
    (hA : |(m:ℝ)*a-A| < 1/(16*(n:ℝ)))
    (sep : ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ, 2/(16*(n:ℝ)) ≤ |i*a-z|) :
    let x := (A:ℝ)/m
    let d (t : ℝ) (i : ℕ) := Int.fract ((i+1:ℕ)*t) - Int.fract (i*t)
    m*|a-x| * n ≤ 1/16 ∧ |a-x| * n ≤ 1/16 ∧
    ∀ i < n, d a i = d x i + (a-x) := by
  intro x d
  have hp : (0:ℝ) < n := by positivity
  have hm : (0:ℝ) < m := by exact_mod_cast hn.trans hnm
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hn.trans hnm
  have e : (m:ℝ) * |a-x| < 1/(16*(n:ℝ)) := by
    have aux : (m:ℝ) * (a-x) = m*a-A := by unfold x; field_simp
    rw [← aux, abs_mul, abs_of_pos hm] at hA
    exact hA
  have h2 : (m:ℝ)*|a-x| * n ≤ 1/16 := by
    rw [lt_div_iff₀ (by positivity)] at e
    linarith
  refine ⟨h2,(mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) h1) hp.le).trans h2,?_⟩
  have floors (j : ℕ) (hj : j ≤ n) : ⌊j*x⌋ = ⌊j*a⌋ := by
    by_cases h0 : j = 0
    · simp [h0]
    have h' : (j:ℝ) ≤ m := by exact_mod_cast hj.trans hnm.le
    have h : |j*a - j*x| < 1/(16*(n:ℝ)) := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right h' (abs_nonneg _)).trans_lt e
    have hl := sep j (Nat.pos_of_ne_zero h0) hj ⌊j*a⌋
    have hu := sep j (Nat.pos_of_ne_zero h0) hj (⌊j*a⌋+1)
    rw [abs_of_nonneg (Int.fract_nonneg _)] at hl
    rw [Int.cast_add,Int.cast_one,abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one _))] at hu
    rw [abs_lt] at h
    rw [Int.floor_eq_iff]
    have de : 1/(16*(n:ℝ)) ≤ 2/(16*(n:ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    constructor <;> linarith
  intro i hi
  unfold d Int.fract
  rw [floors _ hi, floors i hi.le]
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L755-L778 (via LTS Wiki)
lemma transfer_grid {n : ℕ} {a b x y : ℝ}
    (ha : |a-x| * n ≤ 1/16) (hb : |b-y| * n ≤ 1/16) :
    let d (t : ℝ) (i : ℕ) := Int.fract ((i+1:ℕ)*t) - Int.fract (i*t)
    (∀ i < n, d a i = d x i + (a-x)) →
    (∀ i < n, d b i = d y i + (b-y)) →
    |∑ i ∈ range n, d a i * d b i| ≤ |∑ i ∈ range n, d x i * d y i| + 1 := by
  intro d ea eb
  have le (t : ℝ) (i : ℕ) : |d t i| ≤ 1 := by
    unfold d
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg ((i:ℝ)*t),Int.fract_lt_one ((i:ℝ)*t),
      Int.fract_nonneg ((i+1:ℕ)*t),Int.fract_lt_one ((i+1:ℕ)*t)]
  have point (i : ℕ) (hi : i ∈ range n) :
      |d a i*d b i-d x i*d y i| ≤ |a-x|+|b-y| := by
    rw [show d a i*d b i-d x i*d y i = (a-x)*d b i + d x i*(b-y) by
      rw [ea _ (mem_range.mp hi),eb _ (mem_range.mp hi)]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (le _ _))
      (mul_le_of_le_one_left (abs_nonneg _) (le _ _))
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum point)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
  linarith [abs_sub_abs_le_abs_sub (∑ i ∈ range n, d a i * d b i)
    (∑ i ∈ range n, d x i * d y i)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L810-L833 (via LTS Wiki)
lemma vanishes (C : ℝ) (hc : 8 ≤ C) :
    ∃ B : ℕ, ∀ s : ℕ, B ≤ s →
      ((↑(32*s:ℕ):ℝ)+1)^3 * (256*(C*2^s)) + 1 ≤ (4:ℝ)^s/3 := by
  let M := 3*(33^3*256*C+1)
  have hM : 0 < M := by unfold M; linarith
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (h.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/M)))
  refine ⟨max B 1,?_⟩
  intro s hs
  have h1 : (1:ℝ) ≤ s := by exact_mod_cast (le_max_right B 1).trans hs
  have e : (s:ℝ)^3*(1/2)^s < 1/M := hB s ((le_max_left B 1).trans hs)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) hM,one_mul] at e
  have h2 : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have h3 : (1:ℝ) ≤ (s:ℝ)^3 := one_le_pow₀ h1
  have h4 := one_le_mul_of_one_le_of_one_le h3 h2
  have hc' : 0 < C := by linarith
  push_cast
  calc
    _ ≤ (33*(s:ℝ))^3 * (256*(C*2^s)) + (s:ℝ)^3*2^s := by gcongr;linarith
    _ = ((s:ℝ)^3*M)*2^s/3 := by unfold M; ring
    _ ≤ (2:ℝ)^s*2^s/3 := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L835-L840 (via LTS Wiki)
lemma quadratic_spacing {d : ℕ} (hi : Irrational (√(d:ℝ)))
    (hd : 0 < √(d:ℝ)) (hd' : √(d:ℝ) ≤ 2) :
    ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*(1/√(d:ℝ))-z| := by
  intro n hn i hp hl z
  exact le_of_not_gt fun h => hl.not_gt (obstruct hi hd hd' hp hn h)

-- The endpoint convention agrees with box_hit of @MonMothma1ABY in the parent.
private lemma box_iff_jump (t : ℝ) (i : ℕ) :
    1-t ≤ Int.fract (i*t) ↔ ⌊i*t⌋ < ⌊(i+1:ℕ)*t⌋ := by
  rw [← Int.add_one_le_iff, Int.le_floor]
  push_cast
  unfold Int.fract
  constructor <;> intro h <;> linarith

private lemma error_bound {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (n : ℕ) :
    let box := fun i : ℕ => 1-a ≤ Int.fract (i*a) ∧ 1-b ≤ Int.fract (i*b)
    let d := fun (t : ℝ) (i : ℕ) => Int.fract ((i+1:ℕ)*t) - Int.fract (i*t)
    |(Nat.count box n:ℝ) - n*a*b| ≤ |∑ i ∈ range n, d a i * d b i| + 2 := by
  intro box d
  let hit := fun i : ℕ => ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  have eqc : Nat.count box n = Nat.count hit n := by
    simp only [box, hit, box_iff_jump]
  let X := ∑ i ∈ range n, d a i * d b i
  have e : (Nat.count hit n:ℝ) = X + n*a*b - a*Int.fract (n*b) - b*Int.fract (n*a) :=
    centered_count ha ha' hb hb' n
  rw [eqc, e]
  change |X + _ - _ - _ - _| ≤ |X| + 2
  have ef (x y : ℝ) (hx : 0 < x) (hx' : x < 1) :
      0 ≤ x * Int.fract y ∧ x * Int.fract y ≤ 1 :=
    ⟨mul_nonneg hx.le (Int.fract_nonneg _),
      mul_le_one₀ hx'.le (Int.fract_nonneg _) (Int.fract_lt_one _).le⟩
  obtain ⟨p,q⟩ := ef a (n*b) ha ha'
  obtain ⟨u,v⟩ := ef b (n*a) hb hb'
  exact abs_le.mpr ⟨by linarith [neg_abs_le X], by linarith [le_abs_self X]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L792-L808 (via LTS Wiki)
private lemma sixth_scale {s n m : ℕ} (hs : 5 ≤ s) (hn : n < 4096^(s+1))
    (hm : m ≤ (16*n)*(16*n)) :
    2*(m:ℝ) ≤ ((2:ℝ)^s)^32 ∧ (m:ℝ) ≤ 2^(32*s) := by
  have h : 2*m ≤ 2^(32*s) := by
    calc
      2*m ≤ 2*((16*n)*(16*n)) := by gcongr
      _ ≤ 2*((16*(4096^(s+1)))*(16*(4096^(s+1)))) := by gcongr
      _ = 2^(33+24*s) := by
        rw [show (4096:ℕ) = 2^12 by decide, ← pow_mul, pow_add (2:ℕ) 33,
          show 12*(s+1) = 12+12*s by omega, pow_add, show 24*s = 12*s + 12*s by omega, pow_add]
        ring
      _ ≤ 2^(32*s) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← pow_mul, Nat.mul_comm s 32]
  exact ⟨by exact_mod_cast h, by exact_mod_cast (show m ≤ 2^(32*s) by omega)⟩

private lemma from_scales {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (B : ℕ)
    (h : ∀ s : ℕ, B ≤ s → ∀ n : ℕ, 0 < n → n < 4096^(s+1) →
      let d := fun (t : ℝ) (i : ℕ) => Int.fract ((i+1:ℕ)*t) - Int.fract (i*t)
      |∑ i ∈ range n, d a i * d b i| ≤ (4:ℝ)^s/3) :
    let box := fun i : ℕ => 1-a ≤ Int.fract (i*a) ∧ 1-b ≤ Int.fract (i*b)
    ∃ K : ℕ, ∀ m : ℕ, |(Nat.count box m:ℝ) - m*a*b|^6 ≤ (K:ℝ)*m := by
  intro box
  refine ⟨(3*4^B)^6, fun m => ?_⟩
  by_cases hz : m = 0
  · simp [hz]
  let l := Nat.log 4096 m
  have hm : m < 4096^(B+l+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 4096) m).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold l; omega))
  have he : |(Nat.count box m:ℝ) - m*a*b| ≤ 3*4^(B+l) := by
    apply (error_bound ha ha' hb hb' m).trans
    apply (add_le_add_left (h (B+l) (by omega) m (Nat.pos_of_ne_zero hz) hm) 2).trans
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=B+l)]
  have hp : (4^l:ℝ)^6 ≤ m := by
    rw [← pow_mul, Nat.mul_comm l 6, pow_mul, show (4:ℝ)^6 = 4096 by norm_num]
    exact_mod_cast Nat.pow_log_le_self 4096 hz
  apply (pow_le_pow_left₀ (abs_nonneg _) he 6).trans
  rw [pow_add, ← mul_assoc, mul_pow]
  push_cast
  gcongr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/reductions/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.lean#L843-L880 (via LTS Wiki)
set_option maxHeartbeats 1700000 in
lemma uniform_tail (h1 : H1) (h2 : H2) :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    let d (t : ℝ) (i : ℕ) := Int.fract ((i+1:ℕ)*t) - Int.fract (i*t)
    ∃ B : ℕ, ∀ s : ℕ, B ≤ s → ∀ n : ℕ, 0 < n → n < 4096^(s+1) →
      |∑ i ∈ range n, d a i*d b i| ≤ (4:ℝ)^s/3 := by
  intro a b d
  have sa : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*a-z| := by
    have hi := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)
    simpa [a] using quadratic_spacing hi (by positivity) (by norm_num)
  have sb : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*b-z| := by
    have hi := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3:ℕ) by decide +kernel)
    simpa [b] using quadratic_spacing hi (by positivity)
      (by norm_num; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  obtain ⟨C,hc,hforms⟩ := mixed_bound h1 h2
  obtain ⟨B,he⟩ := vanishes C hc
  refine ⟨max 5 B,?_⟩
  intro s hs n hn hnr
  obtain ⟨m,hnm,hm,⟨u,hu⟩,⟨v,hv⟩⟩ := joint_large n hn
  obtain ⟨hmt,hmK⟩ := sixth_scale ((le_max_left _ _).trans hs) hnr hm
  have ht : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have ht' := lt_of_lt_of_le zero_lt_one ht
  have guard := all_forms hc ht hmt (hforms _ ht') sa sb
  obtain ⟨ea,fa,ga⟩ := rational_match hn hnm hu (sa n hn)
  obtain ⟨eb,fb,gb⟩ := rational_match hn hnm hv (sb n hn)
  have hC : 0 < C := by linarith
  have eg := grid_bound hn hnm hmK (mul_pos hC ht') guard u v ea eb
  refine (transfer_grid fa fb ga gb).trans ((add_le_add eg (le_refl (1:ℝ))).trans ?_)
  exact he s ((le_max_right _ _).trans hs)

lemma conditional (h1 : H1) (h2 : H2) : OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  obtain ⟨B,h⟩ := uniform_tail h1 h2
  exact from_scales (a:=1/√2) (b:=1/√3) (by positivity)
    (by rw [div_lt_iff₀ (by positivity), one_mul]; exact Real.lt_sqrt_of_sq_lt (by norm_num))
    (by positivity) (by rw [div_lt_iff₀ (by positivity), one_mul]; exact Real.lt_sqrt_of_sq_lt (by norm_num)) B h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d186ab299c81b5951fdecd465f73622eb45dbbab/proofs/oeis-a346308.R2.H3.R1.H2.R1.H3.R1.H1.lean#L4776-L4820 (via LTS Wiki)
private theorem transfer (planes : ThinBoxes.planes) :
    H1 := by
  obtain ⟨S,hS,hcov⟩ := planes
  refine ⟨S, fun v hv he => hS (by subst v; exact hv), ?_⟩
  intro h k z hh hk hsmall
  apply hcov h k z hh hk
  let L := (h:ℝ)*(1/√2) + k*(1/√3)
  let t := |(h:ℝ)| * |(k:ℝ)| * |L-z|
  let R := |(h:ℝ)| + |(k:ℝ)|
  change R * t^32 < 1 at hsmall
  have hh' : 1 ≤ |(h:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |h| by have := abs_pos.mpr hh; omega)
  have hk' : 1 ≤ |(k:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
  have hr : 1 ≤ R := by unfold R; linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t < 1 := by
    by_contra! hge
    exact hsmall.not_ge (one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hge))
  have hl : |L-z| < 1 := lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le hh' hk')) ht1
  have hL : |L| ≤ R := by
    unfold L R
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1/√2),
      abs_of_pos (by positivity : 0 < 1/√3)]
    apply add_le_add
    · exact mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact Real.le_sqrt_of_sq_le (by norm_num)))
    · exact mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact Real.le_sqrt_of_sq_le (by norm_num)))
  have hz : |(z:ℝ)| ≤ R := by
    have hu : |(z:ℝ)| < R + 1 := by
      have ha := abs_sub_le L 0 (L-z)
      rw [sub_zero, zero_sub, abs_neg, sub_sub_cancel] at ha
      linarith
    have hi : |z| < |h| + |k| + 1 := by unfold R at hu; exact_mod_cast hu
    unfold R
    exact_mod_cast (show |z| ≤ |h| + |k| by omega)
  have hm : max (max |(h:ℝ)| |(k:ℝ)|) |(z:ℝ)| ≤ R :=
    max_le (max_le (by unfold R; linarith) (by unfold R; linarith)) hz
  change t^60 * _ < 1
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul hm (pow_le_pow_of_le_one ht ht1.le (by decide : 32 ≤ 60))
    (by positivity) (by linarith)) hsmall

private lemma plane_input : H1 := by
  have sep : ∀ r p : ℤ, r ≠ 0 → 1 ≤ 16 * |(r:ℝ)| * |r*(1/√2)-p| := by
    intro r p hr
    have ha : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
        2/(16*(n:ℝ)) ≤ |i*(1/√2)-z| := by
      simpa using quadratic_spacing (d:=2) (by simpa using irrational_sqrt_two)
        (by positivity) (by norm_num)
    have h := axis_sep ha (by norm_num : (8:ℝ) ≤ 16) r p hr
    rwa [max_eq_right (show 1 ≤ |(r:ℝ)| by exact_mod_cast Int.one_le_abs hr)] at h
  exact transfer (ThinBoxes.cover sep BoxInterpolation.bound RothPart2.point)
end CommonJumps

theorem OMA.solution : OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact CommonJumps.conditional CommonJumps.plane_input LinearRoth.binary
