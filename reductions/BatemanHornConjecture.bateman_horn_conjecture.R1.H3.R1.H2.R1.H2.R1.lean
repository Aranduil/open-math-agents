import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic

/-
Exact prime-vs-semiprime parity simplification and moment-order decomposition of
`BatemanHornConjecture.bateman_horn_conjecture.R1.H3.R1.H2.R1.H2`
(signed cube-root sifted moment asymptotic for Bateman-Horn).

Author: Xavier Butler (with AI research assistance).

Unconditionally proves:
1. Exact parity weight collapse on cube-root sifted integers: for every `m : ℕ`
   with `2 ≤ m` and `m < m.minFac ^ 3`,
   `(-1 : ℝ) ^ (m.primeFactorsList.length + 1) = if m.Prime then (1 : ℝ) else -1`,
   completely eliminating `primeFactorsList.length` from all signed sums over `A N`.
2. Exact local admissibility (`∀ p : ℕ, p.Prime → OmegaP S p < p`) from
   `SchinzelCondition S` via `ZMod p` cardinality.

Splits the signed moment asymptotic cleanly by moment order `T.card` into:
- `H1`: first-order single-polynomial parity correlation (`T = {g}`, collapsing the
  inner product to a single prime-vs-semiprime sign `if (m n g).Prime then 1 else -1`),
- `H2`: top-order full-family parity correlation (`2 ≤ S.card ∧ T = S`, collapsing
  the limit to `(1 - Real.log 2) ^ S.card`),
- `H3`: strict intermediate-order parity correlation (`2 ≤ T.card ∧ T ⊂ S`).
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1_H2_R1

open Polynomial Finset Filter Topology BatemanHornConjecture

private lemma omegaP_lt_prime_of_schinzel {S : Finset ℤ[X]}
    (hs : SchinzelCondition S) {p : ℕ} (hp : p.Prime) :
    OmegaP S p < p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hs p hp
  let Rset : Set (ZMod p) :=
    {r : ZMod p | ∃ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval r = 0}
  have hnotmem : ((n : ℤ) : ZMod p) ∉ Rset := by
    rintro ⟨f, hfS, hev⟩
    have h1 : ((f.eval (n : ℤ) : ℤ) : ZMod p) = 0 := by
      simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using hev
    have hdvd : (p : ℤ) ∣ f.eval (n : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    exact hn f hfS hdvd
  have hss : Rset ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun htop =>
    hnotmem (htop.symm ▸ Set.mem_univ _)
  have hlt : Rset.ncard < (Set.univ : Set (ZMod p)).ncard :=
    Set.ncard_lt_ncard hss Set.finite_univ
  simpa [OmegaP, Rset, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] using hlt

private lemma sign_eq_ite_prime_of_cube_minFac {m : ℕ} (hm : 2 ≤ m) (hs : m < m.minFac ^ 3) :
    (-1 : ℝ) ^ (m.primeFactorsList.length + 1) = if m.Prime then (1 : ℝ) else -1 := by
  have h1 := OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1.sign_test hm hs
  by_cases hp : m.Prime
  · rw [if_pos hp] at h1 ⊢
    linarith
  · rw [if_neg hp] at h1 ⊢
    linarith

/-- First-order parity correlation (`T = {g}`, `g ∈ S`), with the Liouville sign
simplified to the prime-vs-semiprime indicator `if (m n g).Prime then 1 else -1`. -/
def H1 : Prop :=
  ∀ S : Finset ℤ[X], S.Nonempty → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S → 0 < DegreesProduct S →
    (2 ≤ S.card ∨ ∃ f : ℤ[X], S = {f} ∧ 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0) →
    (∀ p : ℕ, p.Prime → OmegaP S p < p) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      ∀ g ∈ S,
      let m := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
      let A := fun N : ℕ => (range (N + 1)).filter fun n =>
        ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
      Tendsto (fun N => (∑ n ∈ A N, if (m n g).Prime then (1 : ℝ) else -1) /
        (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card))
        atTop (𝓝 ((1 - Real.log 2) * (1 + Real.log 2) ^ (S.card - 1)))

/-- Top-order full-family parity correlation (`2 ≤ S.card`, `T = S`), with the
target limit simplified to `(1 - Real.log 2) ^ S.card` and prime-vs-semiprime signs. -/
def H2 : Prop :=
  ∀ S : Finset ℤ[X], 2 ≤ S.card → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S → 0 < DegreesProduct S →
    (∀ p : ℕ, p.Prime → OmegaP S p < p) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      let m := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
      let A := fun N : ℕ => (range (N + 1)).filter fun n =>
        ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
      Tendsto (fun N => (∑ n ∈ A N, ∏ f ∈ S, if (m n f).Prime then (1 : ℝ) else -1) /
        (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card))
        atTop (𝓝 ((1 - Real.log 2) ^ S.card))

/-- Strict intermediate-order subset parity correlation (`2 ≤ T.card`, `T ⊂ S`),
with prime-vs-semiprime indicator signs. -/
def H3 : Prop :=
  ∀ S : Finset ℤ[X], 3 ≤ S.card → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S → 0 < DegreesProduct S →
    (∀ p : ℕ, p.Prime → OmegaP S p < p) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      ∀ T : Finset ℤ[X], T ⊂ S → 2 ≤ T.card →
      let m := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
      let A := fun N : ℕ => (range (N + 1)).filter fun n =>
        ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
      Tendsto (fun N => (∑ n ∈ A N, ∏ f ∈ T, if (m n f).Prime then (1 : ℝ) else -1) /
        (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card))
        atTop (𝓝 ((1 - Real.log 2) ^ T.card * (1 + Real.log 2) ^ (S.card - T.card)))

theorem main : H1 → H2 → H3 →
    OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 S hne hb hs hdegpos hcase C hC hprod T hTS hTne
  have hadm : ∀ p : ℕ, p.Prime → OmegaP S p < p := fun p hp =>
    omegaP_lt_prime_of_schinzel hs hp
  let m := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
  let A := fun N : ℕ => (range (N + 1)).filter fun n =>
    ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
  have hsum_eq : ∀ N : ℕ,
      (∑ n ∈ A N, ∏ f ∈ T, (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) =
        ∑ n ∈ A N, ∏ f ∈ T, if (m n f).Prime then (1 : ℝ) else -1 := by
    intro N
    refine Finset.sum_congr rfl fun n hn => ?_
    refine Finset.prod_congr rfl fun f hfT => ?_
    have hcond := (Finset.mem_filter.mp hn).2 f (hTS hfT)
    exact sign_eq_ite_prime_of_cube_minFac hcond.1 hcond.2
  have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr hTne
  by_cases hT1 : T.card = 1
  · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hT1
    have hgS : g ∈ S := hTS (Finset.mem_singleton_self g)
    have hres := h1 S hne hb hs hdegpos hcase hadm C hC hprod g hgS
    have hcongr : (fun N : ℕ =>
        (∑ n ∈ A N, ∏ f ∈ ({g} : Finset ℤ[X]), (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) /
          (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card)) =
        fun N : ℕ => (∑ n ∈ A N, if (m n g).Prime then (1 : ℝ) else -1) /
          (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card) := by
      ext N
      rw [hsum_eq N]
      simp only [Finset.prod_singleton]
    have hlim : (1 - Real.log 2) ^ ({g} : Finset ℤ[X]).card *
        (1 + Real.log 2) ^ (S.card - ({g} : Finset ℤ[X]).card) =
        (1 - Real.log 2) * (1 + Real.log 2) ^ (S.card - 1) := by
      simp only [Finset.card_singleton, pow_one]
    change Tendsto (fun N : ℕ =>
        (∑ n ∈ A N, ∏ f ∈ ({g} : Finset ℤ[X]), (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) /
          (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card))
        atTop (𝓝 ((1 - Real.log 2) ^ ({g} : Finset ℤ[X]).card *
          (1 + Real.log 2) ^ (S.card - ({g} : Finset ℤ[X]).card)))
    rw [hcongr, hlim]
    exact hres
  · have hT2 : 2 ≤ T.card := by omega
    by_cases hTeq : T = S
    · subst hTeq
      have hres := h2 T hT2 hb hs hdegpos hadm C hC hprod
      have hcongr : (fun N : ℕ =>
          (∑ n ∈ A N, ∏ f ∈ T, (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) /
            (C / (DegreesProduct T : ℝ) * N / (Real.log N) ^ T.card)) =
          fun N : ℕ => (∑ n ∈ A N, ∏ f ∈ T, if (m n f).Prime then (1 : ℝ) else -1) /
            (C / (DegreesProduct T : ℝ) * N / (Real.log N) ^ T.card) := by
        ext N
        rw [hsum_eq N]
      have hlim : (1 - Real.log 2) ^ T.card * (1 + Real.log 2) ^ (T.card - T.card) =
          (1 - Real.log 2) ^ T.card := by
        simp only [Nat.sub_self, pow_zero, mul_one]
      change Tendsto (fun N : ℕ =>
          (∑ n ∈ A N, ∏ f ∈ T, (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) /
            (C / (DegreesProduct T : ℝ) * N / (Real.log N) ^ T.card))
          atTop (𝓝 ((1 - Real.log 2) ^ T.card * (1 + Real.log 2) ^ (T.card - T.card)))
      rw [hcongr, hlim]
      exact hres
    · have hss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hTeq⟩
      have hlt : T.card < S.card := Finset.card_lt_card hss
      have hS3 : 3 ≤ S.card := by omega
      have hres := h3 S hS3 hb hs hdegpos hadm C hC hprod T hss hT2
      have hcongr : (fun N : ℕ =>
          (∑ n ∈ A N, ∏ f ∈ T, (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) /
            (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card)) =
          fun N : ℕ => (∑ n ∈ A N, ∏ f ∈ T, if (m n f).Prime then (1 : ℝ) else -1) /
            (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card) := by
        ext N
        rw [hsum_eq N]
      change Tendsto (fun N : ℕ =>
          (∑ n ∈ A N, ∏ f ∈ T, (-1 : ℝ) ^ ((m n f).primeFactorsList.length + 1)) /
            (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card))
          atTop (𝓝 ((1 - Real.log 2) ^ T.card * (1 + Real.log 2) ^ (S.card - T.card)))
      rw [hcongr]
      exact hres

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1_H2_R1
