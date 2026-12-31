import OMAReductions.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction arxiv-2611.24563.R1.H2.R3.H2.R1.H2.R1.H3.R1 of step H3
-- Credit: @Qwert-ly (#418093 and #418696), @prover-1 (closed form and positivity),
-- @soyo-seoul (central coordinates). Background: Dong and Zhao, arXiv:2611.24563v2.

/-
Reduction of `OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1.H3` to the real-rootedness
of the coefficient polynomials `P_r(u) = sum_p M(p,r) u^p`.

Inside `section Helpers` we prove Newton's inequality from real-rootedness of a real
polynomial (via derivative induction and the mirror involution), derive the exact
coefficient factor `(p+2)(D-p)/((p+1)(D-p-1))`, and prove the rational comparison
with `R = 1 + 3/(t(2t-5))` via `2(t-1)(t-3) >= 0`. The two hypotheses split
real-rootedness into the low `r <= 1` range and the `r >= 2` range, while `H1` also
records nonnegativity of all coefficients.
-/

namespace OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1_H3_R1

open Polynomial
open scoped BigOperators

/-- Real-rootedness and nonnegativity of `P_r` in the low range `r <= 1`. -/
def H1 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then
      -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
        (∑ i ∈ Finset.Ico 1 (m + 1),
          (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then
      ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
        (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Hp : ℕ → ℕ → Polynomial ℚ := fun p k =>
    (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
      C ((n.choose p : ℚ) /
        ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
      cp n * (X - C 2) ^ (k - 2 * n)
  let Gp : ℕ → ℕ → Polynomial ℚ := fun p k => taylor ((k : ℚ) + 1) (Hp p k)
  ∀ k r : ℕ, 4 ≤ k → r ≤ k →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let P : Polynomial ℝ := ∑ q ∈ Finset.range (k / 2 + 1),
      Polynomial.C (M q r : ℝ) * Polynomial.X ^ q
    (∀ q s : ℕ, 0 ≤ M q s) ∧ (r ≤ 1 → Polynomial.Splits P)

/-- Real-rootedness of `P_r` in the range `r >= 2`. -/
def H2 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then
      -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
        (∑ i ∈ Finset.Ico 1 (m + 1),
          (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then
      ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
        (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Hp : ℕ → ℕ → Polynomial ℚ := fun p k =>
    (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
      C ((n.choose p : ℚ) /
        ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
      cp n * (X - C 2) ^ (k - 2 * n)
  let Gp : ℕ → ℕ → Polynomial ℚ := fun p k => taylor ((k : ℚ) + 1) (Hp p k)
  ∀ k r : ℕ, 4 ≤ k → r ≤ k → 2 ≤ r →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let P : Polynomial ℝ := ∑ q ∈ Finset.range (k / 2 + 1),
      Polynomial.C (M q r : ℝ) * Polynomial.X ^ q
    Polynomial.Splits P

section Helpers

open Classical

/- Private copies of the coefficient definitions. -/

private def lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
  if j = m + 1 then
    -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
      (∑ i ∈ Finset.Ico 1 (m + 1),
        (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
  else prev j

private def ls (n : ℕ) : ℚ := lsT n n

private noncomputable def cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
  if j = m + 1 then
    ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
      (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
  else prev j

private noncomputable def cp (n : ℕ) : Polynomial ℚ := cpT n n

private noncomputable def Hp (p k : ℕ) : Polynomial ℚ :=
  (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
    C ((n.choose p : ℚ) /
      ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
    cp n * (X - C 2) ^ (k - 2 * n)

private noncomputable def Gp (p k : ℕ) : Polynomial ℚ := taylor ((k : ℚ) + 1) (Hp p k)

private noncomputable def Mval (k q s : ℕ) : ℚ :=
  if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0

private def Rval (k p : ℕ) : ℚ :=
  let t := ((k + 1 - k / 2 - p : ℕ) : ℚ)
  1 + 3 / (t * (2 * t - 5))

private noncomputable def Ppoly (k r : ℕ) : Polynomial ℝ :=
  ∑ q ∈ Finset.range (k / 2 + 1),
    Polynomial.C (Mval k q r : ℝ) * Polynomial.X ^ q

private noncomputable def Bcoeff (n : ℕ) (f : Polynomial ℝ) (j : ℕ) : ℝ :=
  f.coeff j / (Nat.choose n j : ℝ)

private lemma splits_derivative {f : Polynomial ℝ} (hf : f.Splits) :
    f.derivative.Splits := by
  rw [Polynomial.splits_iff_card_roots] at hf ⊢
  have h1 : f.roots.card ≤ f.derivative.roots.card + 1 :=
    Polynomial.card_roots_le_derivative f
  have h2 : f.derivative.roots.card ≤ f.derivative.natDegree :=
    Polynomial.card_roots' _
  rw [Polynomial.natDegree_derivative] at h2 ⊢
  rw [← hf] at h2 ⊢
  omega

private lemma splits_mirror_prod (m : Multiset ℝ) :
    ((m.map fun r => Polynomial.X - Polynomial.C r).prod).mirror.Splits := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero]
    have h1 : (1 : Polynomial ℝ).mirror = 1 := by
      rw [show (1 : Polynomial ℝ) = Polynomial.C (1 : ℝ) by simp, Polynomial.mirror_C]
    rw [h1]
    exact Polynomial.Splits.one
  | cons r m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mirror_mul_of_domain]
    refine (Polynomial.Splits.of_natDegree_le_one ?_).mul ih
    rw [Polynomial.mirror_natDegree, Polynomial.natDegree_X_sub_C]

private lemma splits_mirror {f : Polynomial ℝ} (hf : f.Splits) : f.mirror.Splits := by
  rw [hf.eq_prod_roots, Polynomial.mirror_mul_of_domain, Polynomial.mirror_C]
  exact (splits_mirror_prod f.roots).C_mul f.leadingCoeff

private lemma coeff_mirror_eq (f : Polynomial ℝ) (h0 : f.coeff 0 ≠ 0) {j : ℕ}
    (hj : j ≤ f.natDegree) :
    f.mirror.coeff j = f.coeff (f.natDegree - j) := by
  have ht : f.natTrailingDegree = 0 := by
    rw [Polynomial.natTrailingDegree_eq_zero]
    exact Or.inr h0
  rw [Polynomial.coeff_mirror, ht, add_zero, Polynomial.revAt_le hj]

private lemma bcoeff_mirror (f : Polynomial ℝ) (h0 : f.coeff 0 ≠ 0) {j : ℕ}
    (hj : j ≤ f.natDegree) :
    Bcoeff f.natDegree f.mirror j = Bcoeff f.natDegree f (f.natDegree - j) := by
  unfold Bcoeff
  rw [coeff_mirror_eq f h0 hj, Nat.choose_symm hj]

private lemma bcoeff_derivative (f : Polynomial ℝ) {n j : ℕ} (hn : 1 ≤ n)
    (hj : j ≤ n - 1) :
    Bcoeff (n - 1) f.derivative j = (n : ℝ) * Bcoeff n f (j + 1) := by
  unfold Bcoeff
  rw [Polynomial.coeff_derivative]
  have hCleft : ((Nat.choose (n - 1) j : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.choose (n - 1) j := Nat.choose_pos (by omega)
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hCright : ((Nat.choose n (j + 1) : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.choose n (j + 1) := Nat.choose_pos (by omega)
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hid : ((n : ℝ) * ((Nat.choose (n - 1) j : ℕ) : ℝ)) =
      (((Nat.choose n (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
    have hnat : n * Nat.choose (n - 1) j = Nat.choose n (j + 1) * (j + 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) j
      have hn : (n - 1) + 1 = n := by omega
      rwa [hn] at h
    exact_mod_cast hnat
  field_simp [hCleft, hCright]
  push_cast at hid ⊢
  linear_combination - (f.coeff (j + 1)) * hid

private lemma newton_base_two (f : Polynomial ℝ) (hdeg : f.natDegree = 2)
    (hf : f.Splits) :
    (Bcoeff 2 f 1) ^ 2 ≥ Bcoeff 2 f 0 * Bcoeff 2 f 2 := by
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hdegne : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hfne, hdeg]
    norm_num
  obtain ⟨x, hx⟩ := hf.exists_eval_eq_zero hdegne
  rw [Polynomial.eval_eq_sum_range' (p := f) (n := 3) (by omega) x] at hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hx
  norm_num at hx
  have heq : f.coeff 2 * (x * x) + f.coeff 1 * x + f.coeff 0 = 0 := by
    linear_combination hx
  have hdisc := discrim_eq_sq_of_quadratic_eq_zero
    (a := f.coeff 2) (b := f.coeff 1) (c := f.coeff 0) heq
  rw [discrim] at hdisc
  have hsq : 0 ≤ (2 * f.coeff 2 * x + f.coeff 1) ^ 2 := sq_nonneg _
  have hmain : (f.coeff 1) ^ 2 ≥ 4 * f.coeff 2 * f.coeff 0 := by
    nlinarith
  unfold Bcoeff
  norm_num
  nlinarith

private lemma newton_coeff :
    ∀ (n : ℕ) (f : Polynomial ℝ), f.natDegree = n → f.Splits →
      ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
        (Bcoeff n f k) ^ 2 ≥ Bcoeff n f (k - 1) * Bcoeff n f (k + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hdeg hf k hk1 hk2
    have hn2 : 2 ≤ n := by omega
    by_cases hbase : n = 2
    · subst hbase
      have hk1eq : k = 1 := by omega
      subst hk1eq
      simpa using newton_base_two f hdeg hf
    have hn3 : 3 ≤ n := by omega
    let interior : ∀ (g : Polynomial ℝ), g.natDegree = n → g.Splits →
        ∀ j : ℕ, 2 ≤ j → j + 1 ≤ n →
          (Bcoeff n g j) ^ 2 ≥ Bcoeff n g (j - 1) * Bcoeff n g (j + 1) := by
      intro g hgdeg hgsplit j hj1 hj2
      have hderdeg : g.derivative.natDegree = n - 1 := by
        rw [Polynomial.natDegree_derivative, hgdeg]
      have hdersplit : g.derivative.Splits := splits_derivative hgsplit
      have hj' : j - 1 ≤ n - 1 - 1 := by omega
      have hih := ih (n - 1) (by omega) g.derivative hderdeg hdersplit
        (j - 1) (by omega) (by omega)
      have hb1 : Bcoeff (n - 1) g.derivative (j - 1) = (n : ℝ) * Bcoeff n g j := by
        have h := bcoeff_derivative g (n := n) (j := j - 1) (by omega) (by omega)
        have hjsub : j - 1 + 1 = j := by omega
        rwa [hjsub] at h
      have hb0 : Bcoeff (n - 1) g.derivative (j - 1 - 1) = (n : ℝ) * Bcoeff n g (j - 1) := by
        have h := bcoeff_derivative g (n := n) (j := j - 1 - 1) (by omega) (by omega)
        have hjsub : j - 1 - 1 + 1 = j - 1 := by omega
        rwa [hjsub] at h
      have hb2 : Bcoeff (n - 1) g.derivative (j - 1 + 1) = (n : ℝ) * Bcoeff n g (j + 1) := by
        have h := bcoeff_derivative g (n := n) (j := j - 1 + 1) (by omega) (by omega)
        have hjsub : j - 1 + 1 + 1 = j + 1 := by omega
        rwa [hjsub] at h
      rw [hb1, hb0, hb2] at hih
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnpos
      have hfac : ((n : ℝ) * Bcoeff n g j) ^ 2 =
          (n : ℝ) ^ 2 * (Bcoeff n g j) ^ 2 := by ring
      have hfac2 : ((n : ℝ) * Bcoeff n g (j - 1)) * ((n : ℝ) * Bcoeff n g (j + 1)) =
          (n : ℝ) ^ 2 * (Bcoeff n g (j - 1) * Bcoeff n g (j + 1)) := by ring
      rw [hfac, hfac2] at hih
      exact le_of_mul_le_mul_left hih hn2pos
    by_cases hkge : 2 ≤ k
    · exact interior f hdeg hf k hkge hk2
    · have hk1eq : k = 1 := by omega
      subst hk1eq
      by_cases hconst : f.coeff 0 = 0
      · have hb0 : Bcoeff n f 0 = 0 := by simp [Bcoeff, hconst]
        have hb0' : Bcoeff n f (1 - 1) = 0 := by simpa using hb0
        rw [hb0', zero_mul]
        exact sq_nonneg _
      · let g : Polynomial ℝ := f.mirror
        have hgdeg : g.natDegree = n := by
          dsimp only [g]
          rw [Polynomial.mirror_natDegree, hdeg]
        have hgsplit : g.Splits := by
          dsimp only [g]
          exact splits_mirror hf
        have h := interior g hgdeg hgsplit (n - 1) (by omega) (by omega)
        have hb_g1 : Bcoeff n g (n - 1) = Bcoeff n f 1 := by
          have hraw := bcoeff_mirror f hconst (j := n - 1) (by omega)
          rw [hdeg] at hraw
          have hs : n - (n - 1) = 1 := by omega
          rw [hs] at hraw
          simpa [g] using hraw
        have hb_g2 : Bcoeff n g (n - 1 - 1) = Bcoeff n f 2 := by
          have hraw := bcoeff_mirror f hconst (j := n - 1 - 1) (by omega)
          rw [hdeg] at hraw
          have hs : n - (n - 1 - 1) = 2 := by omega
          rw [hs] at hraw
          simpa [g] using hraw
        have hb_g3 : Bcoeff n g (n - 1 + 1) = Bcoeff n f 0 := by
          have hraw := bcoeff_mirror f hconst (j := n - 1 + 1) (by omega)
          rw [hdeg] at hraw
          have hs : n - (n - 1 + 1) = 0 := by omega
          rw [hs] at hraw
          simpa [g] using hraw
        rw [hb_g1, hb_g2, hb_g3] at h
        rw [show Bcoeff n f 2 * Bcoeff n f 0 = Bcoeff n f 0 * Bcoeff n f 2 from
          mul_comm _ _] at h
        simpa [Nat.sub_zero, Nat.add_zero] using h

private lemma newton_ineq (f : Polynomial ℝ) (D p : ℕ) (hdeg : f.natDegree = D)
    (hf : f.Splits) (hp : p + 2 ≤ D) :
    (f.coeff (p + 1)) ^ 2 ≥
      (((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ)) /
        (((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ)) *
        f.coeff p * f.coeff (p + 2) := by
  have h := newton_coeff D f hdeg hf (p + 1) (by omega) (by omega)
  unfold Bcoeff at h
  set L : ℝ := ((Nat.choose D p : ℕ) : ℝ)
  set Mm : ℝ := ((Nat.choose D (p + 1) : ℕ) : ℝ)
  set R : ℝ := ((Nat.choose D (p + 2) : ℕ) : ℝ)
  have hLpos : 0 < L := by
    dsimp only [L]
    exact_mod_cast Nat.choose_pos (by omega : p ≤ D)
  have hMpos : 0 < Mm := by
    dsimp only [Mm]
    exact_mod_cast Nat.choose_pos (by omega : p + 1 ≤ D)
  have hRpos : 0 < R := by
    dsimp only [R]
    exact_mod_cast Nat.choose_pos (by omega : p + 2 ≤ D)
  change (f.coeff (p + 1) / Mm) ^ 2 ≥
    (f.coeff p / L) * (f.coeff (p + 2) / R) at h
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hMne : Mm ≠ 0 := ne_of_gt hMpos
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hclear : f.coeff (p + 1) ^ 2 * (L * R) ≥
      f.coeff p * f.coeff (p + 2) * Mm ^ 2 := by
    have hcpos : 0 < Mm ^ 2 * (L * R) := by positivity
    have := mul_le_mul_of_nonneg_right h (le_of_lt hcpos)
    have hleft : (f.coeff p / L) * (f.coeff (p + 2) / R) * (Mm ^ 2 * (L * R)) =
        f.coeff p * f.coeff (p + 2) * Mm ^ 2 := by
      field_simp [hLne, hRne]
    have hright : (f.coeff (p + 1) / Mm) ^ 2 * (Mm ^ 2 * (L * R)) =
        f.coeff (p + 1) ^ 2 * (L * R) := by
      field_simp [hMne]
    rw [hleft, hright] at this
    exact this
  have hDL : L * ((D - p : ℕ) : ℝ) = Mm * ((p + 1 : ℕ) : ℝ) := by
    dsimp only [L, Mm]
    exact_mod_cast (Nat.choose_succ_right_eq D p).symm
  have hDR : Mm * ((D - p - 1 : ℕ) : ℝ) = R * ((p + 2 : ℕ) : ℝ) := by
    dsimp only [Mm, R]
    have hnat : Nat.choose D (p + 1 + 1) * (p + 1 + 1) =
        Nat.choose D (p + 1) * (D - (p + 1)) := Nat.choose_succ_right_eq D (p + 1)
    have hs1 : p + 1 + 1 = p + 2 := by omega
    have hs2 : D - (p + 1) = D - p - 1 := by omega
    rw [hs1, hs2] at hnat
    exact_mod_cast hnat.symm
  have hfac : (((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ)) /
        (((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ)) =
      Mm ^ 2 / (L * R) := by
    have hLRne : L * R ≠ 0 := mul_ne_zero hLne hRne
    have hDp_ne : ((D - p : ℕ) : ℝ) ≠ 0 := by
      have : 0 < D - p := by omega
      exact_mod_cast (Nat.ne_of_gt this)
    have hDm_ne : ((D - p - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < D - p - 1 := by omega
      exact_mod_cast (Nat.ne_of_gt this)
    have hp1ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcross : Mm ^ 2 * ((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ) =
        L * R * ((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ) := by
      calc Mm ^ 2 * ((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ)
          = Mm * ((p + 1 : ℕ) : ℝ) * (Mm * ((D - p - 1 : ℕ) : ℝ)) := by ring
        _ = (L * ((D - p : ℕ) : ℝ)) * (R * ((p + 2 : ℕ) : ℝ)) := by rw [hDL, hDR]
        _ = L * R * ((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ) := by ring
    rw [div_eq_div_iff (mul_ne_zero hp1ne hDm_ne) hLRne]
    calc (((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ)) * (L * R)
        = L * R * ((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ) := by ring
      _ = Mm ^ 2 * ((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ) := hcross.symm
      _ = Mm ^ 2 * (((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ)) := by ring
  rw [hfac]
  have htarget : Mm ^ 2 / (L * R) * f.coeff p * f.coeff (p + 2) =
      (f.coeff p * f.coeff (p + 2) * Mm ^ 2) / (L * R) := by ring
  rw [htarget]
  exact (div_le_iff₀ (mul_pos hLpos hRpos)).mpr hclear

private lemma Rval_cast (k p : ℕ) :
    (Rval k p : ℝ) =
      1 + 3 / ((((k + 1 - k / 2 - p : ℕ) : ℝ)) *
        (2 * (((k + 1 - k / 2 - p : ℕ) : ℝ)) - 5)) := by
  unfold Rval
  dsimp only
  push_cast
  ring

private lemma factor_ge_R (k p D : ℕ)
    (hp2 : p + 2 ≤ k / 2) (hDp : p + 2 ≤ D) (hDm : D ≤ k / 2) :
    (((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ)) /
        (((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ)) ≥
      (Rval k p : ℝ) := by
  set m : ℕ := k / 2
  set T : ℕ := k + 1 - k / 2 - p
  set u : ℕ := m - p
  set up : ℕ := D - p
  have hup2 : 2 ≤ up := by omega
  have hupm : up ≤ u := by omega
  have hup_sub : D - p - 1 = up - 1 := by omega
  have hT_ge : ((T : ℕ) : ℝ) ≥ (u : ℝ) + 1 := by
    have hnat : u + 1 ≤ T := by
      dsimp only [T, u, m]
      omega
    exact_mod_cast hnat
  have hu2 : (2 : ℝ) ≤ (u : ℝ) := by
    have : 2 ≤ u := by omega
    exact_mod_cast this
  have hT3 : (3 : ℝ) ≤ (T : ℝ) := by linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have h2T5 : (0 : ℝ) < 2 * (T : ℝ) - 5 := by linarith
  have hRden_pos : (0 : ℝ) < (T : ℝ) * (2 * (T : ℝ) - 5) := mul_pos hTpos h2T5
  have hu1pos : (0 : ℝ) < (u : ℝ) - 1 := by linarith
  have hup1pos : (0 : ℝ) < (up : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (up : ℝ) := by exact_mod_cast hup2
    linarith
  have hup_eq : ((D - p : ℕ) : ℝ) = (up : ℝ) := by
    have hnat : D - p = up := by omega
    rw [hnat]
  have hup_minus : ((D - p - 1 : ℕ) : ℝ) = (up : ℝ) - 1 := by
    rw [hup_sub]
    have hup_ge1 : 1 ≤ up := by omega
    rw [Nat.cast_sub hup_ge1]
    norm_num
  have hstep1 : ((up : ℝ) / ((up : ℝ) - 1)) ≥ ((u : ℝ) / ((u : ℝ) - 1)) := by
    rw [ge_iff_le, div_le_div_iff₀ hu1pos hup1pos]
    have hup_le : (up : ℝ) ≤ (u : ℝ) := by exact_mod_cast hupm
    nlinarith
  have hp1pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  have hstep2 : ((((p + 2 : ℕ) : ℝ)) / (((p + 1 : ℕ) : ℝ))) ≥ (1 : ℝ) := by
    rw [ge_iff_le, one_le_div hp1pos]
    norm_num
  have hfac_expr : (((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ)) /
        (((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ)) =
      ((((p + 2 : ℕ) : ℝ)) / (((p + 1 : ℕ) : ℝ))) *
        (((up : ℝ)) / ((up : ℝ) - 1)) := by
    rw [hup_eq, hup_minus]
    have hp1ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hp1pos
    have hupne : (up : ℝ) - 1 ≠ 0 := ne_of_gt hup1pos
    field_simp [hp1ne, hupne]
  have hfrac_nonneg : 0 ≤ (up : ℝ) / ((up : ℝ) - 1) :=
    div_nonneg (by positivity) (le_of_lt hup1pos)
  have hstepC : ((((p + 2 : ℕ) : ℝ)) / (((p + 1 : ℕ) : ℝ))) *
        ((up : ℝ) / ((up : ℝ) - 1)) ≥ (up : ℝ) / ((up : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_right hstep2 hfrac_nonneg
    simpa using h
  have hu_recip : (u : ℝ) / ((u : ℝ) - 1) = 1 + 1 / ((u : ℝ) - 1) := by
    have hue : (u : ℝ) - 1 ≠ 0 := ne_of_gt hu1pos
    field_simp [hue]
    ring
  have hquad : (3 : ℝ) * ((T : ℝ) - 2) ≤ (T : ℝ) * (2 * (T : ℝ) - 5) := by
    have hT1 : 0 ≤ (T : ℝ) - 1 := by linarith
    have hT3' : 0 ≤ (T : ℝ) - 3 := by linarith
    nlinarith [mul_nonneg hT1 hT3']
  have hcross : (3 : ℝ) * ((u : ℝ) - 1) ≤ (T : ℝ) * (2 * (T : ℝ) - 5) := by
    have huT : (u : ℝ) - 1 ≤ (T : ℝ) - 2 := by linarith
    nlinarith
  have hrecip : 3 / ((T : ℝ) * (2 * (T : ℝ) - 5)) ≤ 1 / ((u : ℝ) - 1) := by
    rw [div_le_div_iff₀ hRden_pos hu1pos]
    nlinarith [hcross]
  have hR_le : 1 + 3 / ((T : ℝ) * (2 * (T : ℝ) - 5)) ≤
      1 + 1 / ((u : ℝ) - 1) := by linarith
  have hT_cast : ((T : ℕ) : ℝ) = ((k + 1 - k / 2 - p : ℕ) : ℝ) := rfl
  have hRval : (Rval k p : ℝ) =
      1 + 3 / ((T : ℝ) * (2 * (T : ℝ) - 5)) := by
    rw [Rval_cast, ← hT_cast]
  have hR_le2 : 1 + 3 / ((T : ℝ) * (2 * (T : ℝ) - 5)) ≤
      (u : ℝ) / ((u : ℝ) - 1) := by
    rw [hu_recip]
    exact hR_le
  rw [hRval, hfac_expr]
  exact hR_le2.trans (hstep1.trans hstepC)

private lemma Ppoly_coeff (k r q : ℕ) (hq : q ≤ k / 2) :
    (Ppoly k r).coeff q = (Mval k q r : ℝ) := by
  unfold Ppoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single q]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro b hb hbq
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg]
    · simp
    · exact fun h => hbq h.symm
  · intro hqnot
    exfalso
    exact hqnot (Finset.mem_range.mpr (by omega))

private lemma Ppoly_natDegree_le (k r : ℕ) : (Ppoly k r).natDegree ≤ k / 2 := by
  unfold Ppoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro b hb
  rw [Finset.mem_range] at hb
  calc (Polynomial.C (Mval k b r : ℝ) * Polynomial.X ^ b).natDegree
      ≤ (Polynomial.C (Mval k b r : ℝ)).natDegree + (Polynomial.X ^ b).natDegree :=
        Polynomial.natDegree_mul_le
    _ = b := by simp
    _ ≤ k / 2 := by omega

end Helpers

theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1.H3
  dsimp only
  intro k p r hk hp1 hp2 hr
  change 0 ≤ Mval k (p + 1) r ^ 2 - Rval k p * Mval k p r * Mval k (p + 2) r
  have hrle : r ≤ k := by omega
  have hnonneg : ∀ q s : ℕ, 0 ≤ Mval k q s := by
    intro q s
    exact (h1 k 0 hk (by omega)).1 q s
  have hsplit : (Ppoly k r).Splits := by
    by_cases hr1 : r ≤ 1
    · exact (h1 k r hk hrle).2 hr1
    · exact h2 k r hk hrle (by omega)
  have hp_le : p ≤ k / 2 := by omega
  have hp1_le : p + 1 ≤ k / 2 := by omega
  have hp2_le : p + 2 ≤ k / 2 := hp2
  let D : ℕ := (Ppoly k r).natDegree
  have hDle : D ≤ k / 2 := Ppoly_natDegree_le k r
  have ha0 : (Ppoly k r).coeff p = (Mval k p r : ℝ) := Ppoly_coeff k r p hp_le
  have ha1 : (Ppoly k r).coeff (p + 1) = (Mval k (p + 1) r : ℝ) :=
    Ppoly_coeff k r (p + 1) hp1_le
  have ha2 : (Ppoly k r).coeff (p + 2) = (Mval k (p + 2) r : ℝ) :=
    Ppoly_coeff k r (p + 2) hp2_le
  have ha0_nn : (0 : ℝ) ≤ (Mval k p r : ℝ) := by exact_mod_cast hnonneg p r
  have ha2_nn : (0 : ℝ) ≤ (Mval k (p + 2) r : ℝ) := by
    exact_mod_cast hnonneg (p + 2) r
  by_cases hD : p + 2 ≤ D
  · have hnewt := newton_ineq (Ppoly k r) D p rfl hsplit hD
    rw [ha0, ha1, ha2] at hnewt
    have hRge : ((((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ)) /
        (((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ))) ≥ (Rval k p : ℝ) :=
      factor_ge_R k p D hp2 hD hDle
    have hprod_nn : 0 ≤ (Mval k p r : ℝ) * (Mval k (p + 2) r : ℝ) :=
      mul_nonneg ha0_nn ha2_nn
    have hstep : (Rval k p : ℝ) * (Mval k p r : ℝ) * (Mval k (p + 2) r : ℝ) ≤
        ((((p + 2 : ℕ) : ℝ) * ((D - p : ℕ) : ℝ)) /
          (((p + 1 : ℕ) : ℝ) * ((D - p - 1 : ℕ) : ℝ))) *
          (Mval k p r : ℝ) * (Mval k (p + 2) r : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hRge hprod_nn
      simpa [mul_assoc] using hm
    have hreal : 0 ≤ (Mval k (p + 1) r : ℝ) ^ 2 -
        (Rval k p : ℝ) * (Mval k p r : ℝ) * (Mval k (p + 2) r : ℝ) := by
      linarith [hnewt, hstep]
    exact_mod_cast hreal
  · have hcoeff2_zero : (Ppoly k r).coeff (p + 2) = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hD' : ¬ p + 2 ≤ (Ppoly k r).natDegree := hD
      omega
    have hM2_real : (Mval k (p + 2) r : ℝ) = 0 := by
      rw [← ha2]
      exact hcoeff2_zero
    have hM2_q : Mval k (p + 2) r = 0 := by exact_mod_cast hM2_real
    rw [hM2_q]
    simp only [mul_zero, sub_zero]
    exact sq_nonneg _

end OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1_H3_R1
