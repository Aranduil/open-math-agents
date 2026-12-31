import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic

/-
Structural `P_2` characterization and family decomposition of
`BatemanHornConjecture.bateman_horn_conjecture.R1.H3.R1.H2.R1.H1`
(unsigned cube-root sifted asymptotic for Bateman-Horn).

Author: Xavier Butler (with AI research assistance).

Unconditionally proves:
1. Exact `P_2` (prime-or-semiprime) characterization of the cube-root sifted
   condition: for every `m : ℕ`, `2 ≤ m ∧ m < m.minFac ^ 3` forces `m` to be
   either prime or a product `p * q` of two primes (via `Nat.primeFactorsList`
   length analysis and minimality of `m.minFac`).
2. Exact local admissibility (`∀ p : ℕ, p.Prime → OmegaP S p < p`) from
   `SchinzelCondition S` via `ZMod p` cardinality.
3. Universal degree positivity (`∀ f ∈ S, 1 ≤ f.natDegree`) and nonlinear
   constant-term non-vanishing (`∀ f ∈ S, 2 ≤ f.natDegree → f.coeff 0 ≠ 0`).

Splits the unsigned cube-root sifted Bateman-Horn asymptotic cleanly into:
- `H1`: single nonlinear polynomial (`S = {f}`, `2 ≤ f.natDegree`, `f.coeff 0 ≠ 0`),
- `H2`: multi-polynomial linear `k`-tuples (`2 ≤ S.card`, `∀ f ∈ S, f.natDegree = 1`),
- `H3`: multi-polynomial nonlinear families (`2 ≤ S.card`, `∃ f ∈ S, 2 ≤ f.natDegree`).
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1_H1_R1

open Polynomial Finset Filter Topology BatemanHornConjecture

private lemma natDegree_pos_of_bunyakovsky {f : ℤ[X]} (hb : BunyakovskyCondition f) :
    1 ≤ f.natDegree := by
  have h1 : (1 : WithBot ℕ) ≤ f.degree := hb.1
  have hne : f ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at h1
    exact not_le_of_gt (WithBot.bot_lt_coe 1) h1
  rw [degree_eq_natDegree hne] at h1
  exact WithBot.coe_le_coe.mp h1

private lemma coeff_zero_ne_zero_of_deg_ge_two {f : ℤ[X]}
    (hb : BunyakovskyCondition f) (hd : 2 ≤ f.natDegree) : f.coeff 0 ≠ 0 := by
  intro h0
  have hdvd : (X : ℤ[X]) ∣ f := Polynomial.X_dvd_iff.mpr h0
  rcases hdvd with ⟨g, hg⟩
  rcases hb.2.1.isUnit_or_isUnit hg with hX | hgU
  · have hdegX : (X : ℤ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hX
    rw [Polynomial.natDegree_X] at hdegX
    omega
  · have hdegg : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgU
    have hg0 : g ≠ 0 := hgU.ne_zero
    have hdegf : f.natDegree = (X : ℤ[X]).natDegree + g.natDegree := by
      rw [hg, Polynomial.natDegree_mul Polynomial.X_ne_zero hg0]
    rw [Polynomial.natDegree_X, hdegg] at hdegf
    omega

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

private lemma prime_or_semiprime_of_cube_minFac {m : ℕ} (hm : 2 ≤ m) (hs : m < m.minFac ^ 3) :
    m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  have hne : m ≠ 0 := by omega
  have hprod := Nat.prod_primeFactorsList hne
  have hpr : ∀ p ∈ m.primeFactorsList, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  have hmin : ∀ p ∈ m.primeFactorsList, m.minFac ≤ p := fun p hp =>
    Nat.minFac_le_of_dvd (hpr p hp).two_le ((Nat.mem_primeFactorsList hne).mp hp).2
  match h : m.primeFactorsList with
  | [] =>
    have := (Nat.primeFactorsList_eq_nil m).mp h
    omega
  | [a] =>
    left
    have ha : a = m := by simpa [h] using hprod
    rw [← ha]
    exact hpr a (by simp [h])
  | [a, b] =>
    right
    refine ⟨a, b, hpr a (by simp [h]), hpr b (by simp [h]), ?_⟩
    simpa [h] using hprod.symm
  | a :: b :: c :: rest =>
    exfalso
    have ha : m.minFac ≤ a := hmin a (by simp [h])
    have hb : m.minFac ≤ b := hmin b (by simp [h])
    have hc : m.minFac ≤ c := hmin c (by simp [h])
    have hrest_pos : 1 ≤ rest.prod := by
      have hne0 : rest.prod ≠ 0 := by
        intro h0
        rw [h, List.prod_cons, List.prod_cons, List.prod_cons, h0, mul_zero, mul_zero, mul_zero] at hprod
        exact hne hprod.symm
      omega
    have hm_ge : m.minFac ^ 3 ≤ m := by
      calc
        m.minFac ^ 3 = m.minFac * (m.minFac * m.minFac) := by ring
        _ ≤ a * (b * c) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
        _ = a * (b * (c * 1)) := by ring
        _ ≤ a * (b * (c * rest.prod)) :=
          Nat.mul_le_mul_left a (Nat.mul_le_mul_left b (Nat.mul_le_mul_left c hrest_pos))
        _ = m := by simpa [h] using hprod
    omega

/-- Single nonlinear polynomial (`S = {f}`, `2 ≤ f.natDegree`, `f.coeff 0 ≠ 0`)
cube-root `P_2`-sifted asymptotic. -/
def H1 : Prop :=
  ∀ f : ℤ[X], BunyakovskyCondition f → SchinzelCondition {f} →
    2 ≤ f.natDegree → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → OmegaP {f} p < p) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct {f}) atTop (𝓝 C) →
      let m := fun n : ℕ => (f.eval (n : ℤ)).natAbs
      let A := fun N : ℕ => (range (N + 1)).filter fun n =>
        2 ≤ m n ∧ m n < (m n).minFac ^ 3
      (∀ N : ℕ, ∀ n ∈ A N, (m n).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m n = p * q) →
      Tendsto (fun N => ((A N).card : ℝ) /
        (C / (f.natDegree : ℝ) * N / Real.log N))
        atTop (𝓝 (1 + Real.log 2))

/-- Multi-polynomial linear `k`-tuples (`2 ≤ S.card`, `∀ f ∈ S, f.natDegree = 1`)
cube-root `P_2`-sifted asymptotic. -/
def H2 : Prop :=
  ∀ S : Finset ℤ[X], 2 ≤ S.card → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S → (∀ f ∈ S, f.natDegree = 1) →
    (∀ p : ℕ, p.Prime → OmegaP S p < p) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      let m := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
      let A := fun N : ℕ => (range (N + 1)).filter fun n =>
        ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
      (∀ N : ℕ, ∀ n ∈ A N, ∀ f ∈ S,
        (m n f).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m n f = p * q) →
      Tendsto (fun N => ((A N).card : ℝ) /
        (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card))
        atTop (𝓝 ((1 + Real.log 2) ^ S.card))

/-- Multi-polynomial nonlinear families (`2 ≤ S.card`, `∃ f ∈ S, 2 ≤ f.natDegree`)
cube-root `P_2`-sifted asymptotic. -/
def H3 : Prop :=
  ∀ S : Finset ℤ[X], 2 ≤ S.card → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S → 0 < DegreesProduct S →
    (∃ f ∈ S, 2 ≤ f.natDegree) → (∀ f ∈ S, 2 ≤ f.natDegree → f.coeff 0 ≠ 0) →
    (∀ p : ℕ, p.Prime → OmegaP S p < p) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      let m := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
      let A := fun N : ℕ => (range (N + 1)).filter fun n =>
        ∀ f ∈ S, 2 ≤ m n f ∧ m n f < (m n f).minFac ^ 3
      (∀ N : ℕ, ∀ n ∈ A N, ∀ f ∈ S,
        (m n f).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m n f = p * q) →
      Tendsto (fun N => ((A N).card : ℝ) /
        (C / (DegreesProduct S : ℝ) * N / (Real.log N) ^ S.card))
        atTop (𝓝 ((1 + Real.log 2) ^ S.card))

theorem main : H1 → H2 → H3 →
    OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 S _ hb hs hdegpos hcase C hC hprod
  have hadm : ∀ p : ℕ, p.Prime → OmegaP S p < p := fun p hp =>
    omegaP_lt_prime_of_schinzel hs hp
  have hp2 : ∀ N : ℕ, ∀ n ∈ (range (N + 1)).filter (fun n : ℕ =>
      ∀ f ∈ S, 2 ≤ (f.eval (n : ℤ)).natAbs ∧
        (f.eval (n : ℤ)).natAbs < (f.eval (n : ℤ)).natAbs.minFac ^ 3),
      ∀ f ∈ S, (f.eval (n : ℤ)).natAbs.Prime ∨
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (f.eval (n : ℤ)).natAbs = p * q := by
    intro N n hn f hf
    have hcond := (Finset.mem_filter.mp hn).2 f hf
    exact prime_or_semiprime_of_cube_minFac hcond.1 hcond.2
  rcases hcase with hcard | ⟨f, rfl, hfd2, hfc0⟩
  · by_cases hall1 : ∀ f ∈ S, f.natDegree = 1
    · exact h2 S hcard hb hs hall1 hadm C hC hprod hp2
    · push Not at hall1
      obtain ⟨g, hgS, hgne1⟩ := hall1
      have hgd2 : 2 ≤ g.natDegree := by
        have hgd1 := natDegree_pos_of_bunyakovsky (hb g hgS)
        omega
      have hc0 : ∀ f ∈ S, 2 ≤ f.natDegree → f.coeff 0 ≠ 0 :=
        fun f hf hd => coeff_zero_ne_zero_of_deg_ge_two (hb f hf) hd
      exact h3 S hcard hb hs hdegpos ⟨g, hgS, hgd2⟩ hc0 hadm C hC hprod hp2
  · have hbf : BunyakovskyCondition f := hb f (Finset.mem_singleton_self f)
    have hp2f : ∀ N : ℕ, ∀ n ∈ (range (N + 1)).filter (fun n : ℕ =>
        2 ≤ (f.eval (n : ℤ)).natAbs ∧
          (f.eval (n : ℤ)).natAbs < (f.eval (n : ℤ)).natAbs.minFac ^ 3),
        (f.eval (n : ℤ)).natAbs.Prime ∨
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (f.eval (n : ℤ)).natAbs = p * q := by
      intro N n hn
      have hcond := (Finset.mem_filter.mp hn).2
      exact prime_or_semiprime_of_cube_minFac hcond.1 hcond.2
    have hres := h1 f hbf hs hfd2 hfc0 hadm C hC hprod hp2f
    simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one,
      DegreesProduct, Finset.prod_singleton] using hres

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H3_R1_H2_R1_H1_R1
