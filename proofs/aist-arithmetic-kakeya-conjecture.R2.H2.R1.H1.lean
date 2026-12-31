import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R2_H2_R1

/-!
# Functional representation and concavity bound for arithmetic Kakeya entropy

We prove hypothesis `H1` of `aist-arithmetic-kakeya-conjecture.R2.H2.R1`:
for any finite weighted sample `(w, x, y)` on `Fin n` with nonnegative weights summing to `1`,
there is a finite convex combination `(c_u, f_u)` of deterministic functions `f_u : ℝ → ℝ`
such that for every rational slope `r : ℚ`,
`∑ u, c u * entropy w (fun j => (x j - y j) + (1 + r) * f u (x j - y j)) ≤ entropy w (fun j => x j + r * y j)`.

## Proof overview
1. Restrict to the nonempty finite set `S` of values `δ` of `d j = x j - y j` carrying strictly
   positive total mass `P δ > 0`, and define the conditional distribution `p δ a` of `y j`
   given `d j = δ` supported on `A = Finset.univ.image y`.
2. By induction on the number of strictly positive entries `(δ, a) ∈ S ×ˢ A` (`peel_decomp`),
   peel off the minimum positive probability mass across `δ ∈ S` at each step to express
   `(p δ ·)` simultaneously as a finite convex combination of deterministic selectors `f u`.
3. For every `r : ℚ` and every `z : ℝ`, because `x j + r * y j = d j + (1 + r) * y j`,
   the probability mass of `x + r * y` at `z` equals the convex combination of the
   probability masses of `d + (1 + r) * f u ∘ d` (`pmf_convex_comb`).
4. Applying `Real.convexOn_mul_log.map_sum_le` pointwise over a common finite superset `Z`
   of all output images yields the desired entropy inequality (`entropy_le_of_pmf_convex_comb`).
-/

-- Step aist-arithmetic-kakeya-conjecture.R2.H2.R1.H1: hypothesis H1 of reduction aist-arithmetic-kakeya-conjecture.R2.H2.R1
-- Credit: @josephabickel

namespace OMA.P_aist_arithmetic_kakeya_conjecture_R2_H2_R1_H1

open scoped BigOperators Classical
open OMA.S_aist_arithmetic_kakeya_conjecture

/-- Probability mass of `out` at value `z`, written without `Finset.filter` to avoid
`DecidablePred` instance unification. -/
private noncomputable def massOf {n : ℕ} (w out : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ i : Fin n, if out i = z then w i else 0

private lemma filter_sum_eq_massOf {n : ℕ} (w out : Fin n → ℝ) (z : ℝ)
    (inst : DecidablePred (fun i : Fin n => out i = z)) :
    @Finset.sum (Fin n) ℝ _ (@Finset.filter (Fin n) (fun i => out i = z) inst Finset.univ) w =
      massOf w out z := by
  rw [Finset.sum_filter]
  unfold massOf
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : out i = z <;> simp [h]

private lemma massOf_nonneg {n : ℕ} (w out : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (z : ℝ) :
    0 ≤ massOf w out z := by
  unfold massOf
  refine Finset.sum_nonneg (fun i _ => ?_)
  split_ifs
  · exact hw i
  · exact le_rfl

/-- Simultaneous finite peeling decomposition: any family of nonnegative distributions `p δ ·`
on a finite set `A`, indexed by a nonempty finite set `S` and all having the same total mass `M`,
is a finite nonnegative linear combination of deterministic selectors `f u : ℝ → ℝ` taking values
in `A` on `S`. -/
private lemma peel_decomp (S A : Finset ℝ) (hS : S.Nonempty) :
    ∀ (k : ℕ) (p : ℝ → ℝ → ℝ) (M : ℝ),
      ((S ×ˢ A).filter (fun da => 0 < p da.1 da.2)).card ≤ k →
      0 ≤ M →
      (∀ δ ∈ S, ∀ a ∈ A, 0 ≤ p δ a) →
      (∀ δ ∈ S, ∑ a ∈ A, p δ a = M) →
      ∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → ℝ → ℝ),
        (∀ u, 0 ≤ c u) ∧
        (∑ u, c u = M) ∧
        (∀ u, ∀ δ ∈ S, f u δ ∈ A) ∧
        (∀ δ ∈ S, ∀ a ∈ A, ∑ u : Fin m, (if f u δ = a then c u else 0) = p δ a) := by
  intro k
  induction k with
  | zero =>
    intro p M hk hM hp hsum
    have hzero : ∀ δ ∈ S, ∀ a ∈ A, p δ a = 0 := by
      intro δ hδ a ha
      have hnot : ¬ (0 < p δ a) := by
        intro hpos
        have hmem : (δ, a) ∈ (S ×ˢ A).filter (fun da => 0 < p da.1 da.2) := by
          simp [hδ, ha, hpos]
        have hcard := Finset.card_pos.mpr ⟨(δ, a), hmem⟩
        omega
      linarith [hp δ hδ a ha]
    have hM0 : M = 0 := by
      obtain ⟨δ₀, hδ₀⟩ := hS
      rw [← hsum δ₀ hδ₀]
      exact Finset.sum_eq_zero (fun a ha => hzero δ₀ hδ₀ a ha)
    refine ⟨0, Fin.elim0, Fin.elim0, fun u => Fin.elim0 u, ?_, fun u => Fin.elim0 u, ?_⟩
    · simp [hM0]
    · intro δ hδ a ha
      simp [hzero δ hδ a ha]
  | succ k ih =>
    intro p M hk hM hp hsum
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · have hzero : ∀ δ ∈ S, ∀ a ∈ A, p δ a = 0 := by
        intro δ hδ a ha
        have hs0 : ∑ b ∈ A, p δ b = 0 := hsum δ hδ
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun b hb => hp δ hδ b hb)).mp hs0 a ha
      refine ⟨0, Fin.elim0, Fin.elim0, fun u => Fin.elim0 u, by simp, fun u => Fin.elim0 u, ?_⟩
      intro δ hδ a ha
      simp [hzero δ hδ a ha]
    · have hex : ∀ δ ∈ S, ∃ a ∈ A, 0 < p δ a := by
        intro δ hδ
        by_contra hnone
        push Not at hnone
        have hs0 : ∑ a ∈ A, p δ a ≤ 0 := Finset.sum_nonpos (fun a ha => hnone a ha)
        linarith [hsum δ hδ]
      let g : ℝ → ℝ := fun δ =>
        if hδ : δ ∈ S then Classical.choose (hex δ hδ) else 0
      have hgA : ∀ δ ∈ S, g δ ∈ A := by
        intro δ hδ
        simpa [g, hδ] using (Classical.choose_spec (hex δ hδ)).1
      have hgpos : ∀ δ ∈ S, 0 < p δ (g δ) := by
        intro δ hδ
        simpa [g, hδ] using (Classical.choose_spec (hex δ hδ)).2
      let imgs : Finset ℝ := S.image (fun δ => p δ (g δ))
      have himgs : imgs.Nonempty := hS.image _
      let c0 : ℝ := imgs.min' himgs
      have hc0_mem : c0 ∈ imgs := Finset.min'_mem imgs himgs
      obtain ⟨δstar, hδstar, hc0_eq⟩ := Finset.mem_image.mp hc0_mem
      have hc0_pos : 0 < c0 := hc0_eq ▸ hgpos δstar hδstar
      have hc0_le : ∀ δ ∈ S, c0 ≤ p δ (g δ) := by
        intro δ hδ
        exact Finset.min'_le imgs _ (Finset.mem_image_of_mem _ hδ)
      have hc0_le_M : c0 ≤ M := by
        have h1 : p δstar (g δstar) ≤ ∑ a ∈ A, p δstar a :=
          Finset.single_le_sum (fun a ha => hp δstar hδstar a ha) (hgA δstar hδstar)
        linarith [hsum δstar hδstar]
      let p' : ℝ → ℝ → ℝ := fun δ a => if a = g δ then p δ a - c0 else p δ a
      have hp' : ∀ δ ∈ S, ∀ a ∈ A, 0 ≤ p' δ a := by
        intro δ hδ a ha
        dsimp [p']
        split_ifs with h
        · subst h
          linarith [hc0_le δ hδ]
        · exact hp δ hδ a ha
      have hsum' : ∀ δ ∈ S, ∑ a ∈ A, p' δ a = M - c0 := by
        intro δ hδ
        have hrewrite :
            ∑ a ∈ A, p' δ a = (∑ a ∈ A, p δ a) - ∑ a ∈ A, (if a = g δ then c0 else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          dsimp [p']
          split_ifs <;> ring
        rw [hrewrite, hsum δ hδ, Finset.sum_ite_eq' A (g δ) (fun _ => c0), if_pos (hgA δ hδ)]
      have hcard_lt :
          ((S ×ˢ A).filter (fun da => 0 < p' da.1 da.2)).card <
            ((S ×ˢ A).filter (fun da => 0 < p da.1 da.2)).card := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro da hda
          simp only [Finset.mem_filter, Finset.mem_product] at hda ⊢
          refine ⟨hda.1, ?_⟩
          have hle : p' da.1 da.2 ≤ p da.1 da.2 := by
            dsimp [p']
            split_ifs <;> linarith
          linarith [hda.2]
        · intro heq
          have hmem : (δstar, g δstar) ∈ (S ×ˢ A).filter (fun da => 0 < p da.1 da.2) := by
            simp [hδstar, hgA δstar hδstar, hc0_eq, hc0_pos]
          rw [← heq] at hmem
          simp only [Finset.mem_filter, p', ite_true] at hmem
          linarith [hmem.2]
      obtain ⟨m', c', f', hc', hc'sum, hf'A, hf'p⟩ :=
        ih p' (M - c0) (by omega) (by linarith) hp' hsum'
      refine ⟨m' + 1, Fin.cons c0 c', Fin.cons g f', ?_, ?_, ?_, ?_⟩
      · intro u
        refine Fin.cases ?_ ?_ u
        · simp [le_of_lt hc0_pos]
        · intro i
          simp [hc' i]
      · rw [Fin.sum_univ_succ]
        simp [hc'sum]
      · intro u δ hδ
        refine Fin.cases ?_ ?_ u
        · simp [hgA δ hδ]
        · intro i
          simp [hf'A i δ hδ]
      · intro δ hδ a ha
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hf'p δ hδ a ha]
        dsimp [p']
        by_cases hga : g δ = a
        · rw [if_pos hga, if_pos hga.symm]
          ring
        · rw [if_neg hga, if_neg (Ne.symm hga)]
          ring

/-- Extending the outer sum of `entropy` to any finite superset `Z` containing all output values
`out i` does not change its value. -/
private lemma entropy_eq_sum_superset {n : ℕ} (w out : Fin n → ℝ) (Z : Finset ℝ)
    (hZ : ∀ i : Fin n, out i ∈ Z) :
    entropy w out = -∑ z ∈ Z, massOf w out z * Real.log (massOf w out z) := by
  unfold entropy
  congr 1
  have hsub : @Finset.image (Fin n) ℝ _ out Finset.univ ⊆ Z := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hZ i
  have hcongr :
      ∑ z ∈ @Finset.image (Fin n) ℝ _ out Finset.univ,
        (∑ i ∈ Finset.univ.filter (fun i => out i = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => out i = z), w i) =
      ∑ z ∈ @Finset.image (Fin n) ℝ _ out Finset.univ,
        massOf w out z * Real.log (massOf w out z) := by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [filter_sum_eq_massOf]
  rw [hcongr]
  refine Finset.sum_subset hsub ?_
  intro z _ hznot
  have hzero : massOf w out z = 0 := by
    unfold massOf
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hne : out i ≠ z := fun heq => hznot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    simp [hne]
  simp [hzero]

/-- Pointwise PMF convex combination identity using `massOf`. -/
private lemma pmf_convex_comb {n m : ℕ} (w d y : Fin n → ℝ)
    (S A : Finset ℝ) (P : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (c : Fin m → ℝ) (f : Fin m → ℝ → ℝ) (t z : ℝ)
    (hP_def : ∀ δ, P δ = massOf w d δ)
    (hyA : ∀ j, y j ∈ A)
    (hw_zero : ∀ j, d j ∉ S → w j = 0)
    (hp_mul : ∀ δ ∈ S, ∀ a ∈ A,
      P δ * p δ a = ∑ j : Fin n, if d j = δ ∧ y j = a then w j else 0)
    (hfA : ∀ u, ∀ δ ∈ S, f u δ ∈ A)
    (hfp : ∀ δ ∈ S, ∀ a ∈ A, ∑ u : Fin m, (if f u δ = a then c u else 0) = p δ a) :
    ∑ u : Fin m, c u * massOf w (fun j => d j + t * f u (d j)) z =
      massOf w (fun j => d j + t * y j) z := by
  have hmass_u_S : ∀ u : Fin m,
      massOf w (fun j => d j + t * f u (d j)) z =
        ∑ δ ∈ S, (if δ + t * f u δ = z then P δ else 0) := by
    intro u
    unfold massOf
    have hsplit :
        (∑ j : Fin n, if d j + t * f u (d j) = z then w j else 0) =
          ∑ j : Fin n, ∑ δ ∈ S,
            if d j = δ then (if d j + t * f u (d j) = z then w j else 0) else 0 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_ite_eq S (d j)]
      by_cases hmem : d j ∈ S
      · simp [hmem]
      · simp [hmem, hw_zero j hmem]
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    by_cases hz : δ + t * f u δ = z
    · rw [if_pos hz, hP_def δ]
      unfold massOf
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hdj : d j = δ
      · simp [hdj, hz]
      · simp [hdj]
    · rw [if_neg hz]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases hdj : d j = δ
      · simp [hdj, hz]
      · simp [hdj]
  have hstep1 :
      ∑ u : Fin m, c u * massOf w (fun j => d j + t * f u (d j)) z =
        ∑ δ ∈ S, P δ * ∑ u : Fin m, (if δ + t * f u δ = z then c u else 0) := by
    calc
      ∑ u : Fin m, c u * massOf w (fun j => d j + t * f u (d j)) z
          = ∑ u : Fin m, ∑ δ ∈ S, (if δ + t * f u δ = z then c u * P δ else 0) := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [hmass_u_S u, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun δ _ => ?_)
            split_ifs <;> ring
      _ = ∑ δ ∈ S, ∑ u : Fin m, (if δ + t * f u δ = z then c u * P δ else 0) :=
            Finset.sum_comm
      _ = ∑ δ ∈ S, P δ * ∑ u : Fin m, (if δ + t * f u δ = z then c u else 0) := by
            refine Finset.sum_congr rfl (fun δ _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            split_ifs <;> ring
  have hstep2 : ∀ δ ∈ S,
      ∑ u : Fin m, (if δ + t * f u δ = z then c u else 0) =
        ∑ a ∈ A, (if δ + t * a = z then p δ a else 0) := by
    intro δ hδ
    have hsplit :
        ∑ u : Fin m, (if δ + t * f u δ = z then c u else 0) =
          ∑ u : Fin m, ∑ a ∈ A,
            if f u δ = a then (if δ + t * f u δ = z then c u else 0) else 0 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_ite_eq A (f u δ), if_pos (hfA u δ hδ)]
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    by_cases hz : δ + t * a = z
    · rw [if_pos hz, ← hfp δ hδ a ha]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hf : f u δ = a
      · simp [hf, hz]
      · simp [hf]
    · rw [if_neg hz]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hf : f u δ = a
      · simp [hf, hz]
      · simp [hf]
  rw [hstep1]
  have hstep3 :
      ∑ δ ∈ S, P δ * ∑ u : Fin m, (if δ + t * f u δ = z then c u else 0) =
        ∑ δ ∈ S, ∑ a ∈ A,
          ∑ j : Fin n, (if d j = δ ∧ y j = a ∧ d j + t * y j = z then w j else 0) := by
    refine Finset.sum_congr rfl (fun δ hδ => ?_)
    rw [hstep2 δ hδ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    by_cases hz : δ + t * a = z
    · rw [if_pos hz, hp_mul δ hδ a ha]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h1 : d j = δ <;> by_cases h2 : y j = a
      · simp [h1, h2, hz]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · rw [if_neg hz, mul_zero]
      symm
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases h1 : d j = δ <;> by_cases h2 : y j = a
      · simp [h1, h2, hz]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  rw [hstep3]
  have hstep4 :
      ∑ δ ∈ S, ∑ a ∈ A,
        ∑ j : Fin n, (if d j = δ ∧ y j = a ∧ d j + t * y j = z then w j else 0) =
        ∑ δ ∈ S, ∑ j : Fin n, (if d j = δ ∧ d j + t * y j = z then w j else 0) := by
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hite :
        (∑ a ∈ A, if d j = δ ∧ y j = a ∧ d j + t * y j = z then w j else 0) =
          ∑ a ∈ A, if y j = a then (if d j = δ ∧ d j + t * y j = z then w j else 0) else 0 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases h1 : d j = δ <;> by_cases h2 : y j = a <;>
        by_cases h3 : d j + t * y j = z <;> simp [h1, h2, h3]
    rw [hite, Finset.sum_ite_eq A (y j), if_pos (hyA j)]
  rw [hstep4, Finset.sum_comm]
  unfold massOf
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hite :
      (∑ δ ∈ S, if d j = δ ∧ d j + t * y j = z then w j else 0) =
        ∑ δ ∈ S, if d j = δ then (if d j + t * y j = z then w j else 0) else 0 := by
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    by_cases h1 : d j = δ <;> by_cases h2 : d j + t * y j = z <;> simp [h1, h2]
  rw [hite, Finset.sum_ite_eq S (d j)]
  by_cases hmem : d j ∈ S
  · simp [hmem]
  · simp [hmem, hw_zero j hmem]

/-- Concavity of Shannon entropy under convex combinations of PMFs. -/
private lemma entropy_le_of_pmf_convex_comb {n m : ℕ} (w : Fin n → ℝ)
    (out : Fin n → ℝ) (out_u : Fin m → Fin n → ℝ) (c : Fin m → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hc : ∀ u, 0 ≤ c u) (hcsum : ∑ u, c u = 1)
    (hmass : ∀ z : ℝ, ∑ u : Fin m, c u * massOf w (out_u u) z = massOf w out z) :
    ∑ u : Fin m, c u * entropy w (out_u u) ≤ entropy w out := by
  let Z : Finset ℝ :=
    (Finset.univ.image out) ∪ Finset.univ.biUnion (fun u : Fin m => Finset.univ.image (out_u u))
  have hZ_out : ∀ i : Fin n, out i ∈ Z := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem out (Finset.mem_univ i))
  have hZ_u : ∀ u : Fin m, ∀ i : Fin n, out_u u i ∈ Z := fun u i =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_univ u, Finset.mem_image_of_mem (out_u u) (Finset.mem_univ i)⟩)
  rw [entropy_eq_sum_superset w out Z hZ_out]
  have hent_u : ∀ u : Fin m, entropy w (out_u u) =
      -∑ z ∈ Z, massOf w (out_u u) z * Real.log (massOf w (out_u u) z) :=
    fun u => entropy_eq_sum_superset w (out_u u) Z (hZ_u u)
  simp_rw [hent_u, mul_neg, Finset.sum_neg_distrib]
  rw [neg_le_neg_iff]
  have hswap :
      ∑ u : Fin m, c u * ∑ z ∈ Z, massOf w (out_u u) z * Real.log (massOf w (out_u u) z) =
        ∑ z ∈ Z, ∑ u : Fin m, c u * (massOf w (out_u u) z * Real.log (massOf w (out_u u) z)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum (fun z _ => ?_)
  have hjensen :=
    Real.convexOn_mul_log.map_sum_le
      (t := (Finset.univ : Finset (Fin m)))
      (w := c) (p := fun u => massOf w (out_u u) z)
      (fun u _ => hc u) hcsum
      (fun u _ => Set.mem_Ici.mpr (massOf_nonneg w (out_u u) hw z))
  simpa only [smul_eq_mul, hmass z] using hjensen

private noncomputable def supportPos {n : ℕ} (w d : Fin n → ℝ) : Finset ℝ :=
  (Finset.univ.image d).filter (fun δ => 0 < massOf w d δ)

private noncomputable def condProb {n : ℕ} (w d y : Fin n → ℝ) (δ a : ℝ) : ℝ :=
  (∑ j : Fin n, if d j = δ ∧ y j = a then w j else 0) / massOf w d δ

private lemma supportPos_nonempty {n : ℕ} (w d : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j, w j = 1) :
    (supportPos w d).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hP0 : ∀ δ ∈ Finset.univ.image d, massOf w d δ = 0 := by
    intro δ hδ
    have hnot : δ ∉ supportPos w d := by simp [hne]
    simp only [supportPos, Finset.mem_filter, hδ, true_and, not_lt] at hnot
    linarith [massOf_nonneg w d hw δ]
  have htot : ∑ δ ∈ Finset.univ.image d, massOf w d δ = 1 := by
    have h1 :
        ∑ δ ∈ Finset.univ.image d, massOf w d δ =
          ∑ j : Fin n, ∑ δ ∈ Finset.univ.image d, if d j = δ then w j else 0 := by
      unfold massOf
      exact Finset.sum_comm
    rw [h1]
    have h2 :
        ∑ j : Fin n, ∑ δ ∈ Finset.univ.image d, (if d j = δ then w j else 0) =
          ∑ j : Fin n, w j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_ite_eq (Finset.univ.image d) (d j) (fun _ => w j)]
      exact if_pos (Finset.mem_image_of_mem d (Finset.mem_univ j))
    rw [h2, hwsum]
  have hzero : ∑ δ ∈ Finset.univ.image d, massOf w d δ = 0 := Finset.sum_eq_zero hP0
  linarith

private lemma weight_zero_of_not_mem_supportPos {n : ℕ} (w d : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (j : Fin n) (hj : d j ∉ supportPos w d) :
    w j = 0 := by
  have himg : d j ∈ Finset.univ.image d := Finset.mem_image_of_mem d (Finset.mem_univ j)
  simp only [supportPos, Finset.mem_filter, himg, true_and, not_lt] at hj
  have hPj0 : ∑ i : Fin n, (if d i = d j then w i else 0) = 0 :=
    le_antisymm hj (massOf_nonneg w d hw (d j))
  have hterm : (if d j = d j then w j else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs; exact hw i; exact le_rfl)).mp
      hPj0 j (Finset.mem_univ j)
  simpa using hterm

private lemma condProb_sum_one {n : ℕ} (w d y : Fin n → ℝ)
    (δ : ℝ) (hδ : δ ∈ supportPos w d) :
    ∑ a ∈ Finset.univ.image y, condProb w d y δ a = 1 := by
  have hpos : 0 < massOf w d δ := (Finset.mem_filter.mp hδ).2
  have hnum :
      ∑ a ∈ Finset.univ.image y, (∑ j : Fin n, if d j = δ ∧ y j = a then w j else 0) =
        massOf w d δ := by
    have h1 :
        ∑ a ∈ Finset.univ.image y, (∑ j : Fin n, if d j = δ ∧ y j = a then w j else 0) =
          ∑ a ∈ Finset.univ.image y, ∑ j : Fin n,
            if y j = a then (if d j = δ then w j else 0) else 0 := by
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => ?_))
      by_cases h1 : d j = δ <;> by_cases h2 : y j = a <;> simp [h1, h2]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_ite_eq (Finset.univ.image y) (y j) (fun _ => if d j = δ then w j else 0)]
    exact if_pos (Finset.mem_image_of_mem y (Finset.mem_univ j))
  unfold condProb
  rw [← Finset.sum_div, hnum, div_self (ne_of_gt hpos)]

end OMA.P_aist_arithmetic_kakeya_conjecture_R2_H2_R1_H1

open scoped BigOperators Classical
open OMA.S_aist_arithmetic_kakeya_conjecture
open OMA.P_aist_arithmetic_kakeya_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R1.H1 := by
  intro n w x y hw hwsum
  have hS : (supportPos w (fun j => x j - y j)).Nonempty :=
    supportPos_nonempty w (fun j => x j - y j) hw hwsum
  have hp_nonneg : ∀ δ ∈ supportPos w (fun j => x j - y j), ∀ a ∈ Finset.univ.image y,
      0 ≤ condProb w (fun j => x j - y j) y δ a := by
    intro δ hδ _ _
    have hpos : 0 < massOf w (fun j => x j - y j) δ := (Finset.mem_filter.mp hδ).2
    refine div_nonneg ?_ (le_of_lt hpos)
    refine Finset.sum_nonneg (fun j _ => ?_)
    split_ifs
    · exact hw j
    · exact le_rfl
  have hp_mul : ∀ δ ∈ supportPos w (fun j => x j - y j), ∀ a ∈ Finset.univ.image y,
      massOf w (fun j => x j - y j) δ * condProb w (fun j => x j - y j) y δ a =
        ∑ j : Fin n, if x j - y j = δ ∧ y j = a then w j else 0 := by
    intro δ hδ _ _
    have hpos : 0 < massOf w (fun j => x j - y j) δ := (Finset.mem_filter.mp hδ).2
    exact mul_div_cancel₀ _ (ne_of_gt hpos)
  obtain ⟨m, c, f, hc, hcsum, hfA, hfp⟩ :=
    peel_decomp (supportPos w (fun j => x j - y j)) (Finset.univ.image y) hS
      (((supportPos w (fun j => x j - y j)) ×ˢ Finset.univ.image y).filter
        (fun da => 0 < condProb w (fun j => x j - y j) y da.1 da.2)).card
      (condProb w (fun j => x j - y j) y) 1
      le_rfl (by norm_num) hp_nonneg
      (fun δ hδ => condProb_sum_one w (fun j => x j - y j) y δ hδ)
  refine ⟨m, c, f, hc, hcsum, fun r => ?_⟩
  have hfun_eq : (fun j : Fin n => x j + (r : ℝ) * y j) =
      (fun j : Fin n => (x j - y j) + (1 + (r : ℝ)) * y j) := by
    funext j
    ring
  rw [hfun_eq]
  exact entropy_le_of_pmf_convex_comb w
    (fun j => (x j - y j) + (1 + (r : ℝ)) * y j)
    (fun u j => (x j - y j) + (1 + (r : ℝ)) * f u (x j - y j))
    c hw hc hcsum
    (fun z => pmf_convex_comb w (fun j => x j - y j) y
      (supportPos w (fun j => x j - y j)) (Finset.univ.image y)
      (massOf w (fun j => x j - y j)) (condProb w (fun j => x j - y j) y)
      c f (1 + (r : ℝ)) z
      (fun _ => rfl) (fun j => Finset.mem_image_of_mem y (Finset.mem_univ j))
      (fun j hj => weight_zero_of_not_mem_supportPos w (fun j => x j - y j) hw j hj)
      hp_mul hfA hfp)
