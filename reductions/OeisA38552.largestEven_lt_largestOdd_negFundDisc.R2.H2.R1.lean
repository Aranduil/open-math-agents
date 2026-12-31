import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2
import Mathlib.NumberTheory.NumberField.DedekindZeta

-- Reduction OeisA38552.largestEven_lt_largestOdd_negFundDisc.R2.H2.R1 of step OeisA38552.largestEven_lt_largestOdd_negFundDisc.R2.H2
-- Credit: @kumagi

/-!
# Detecting a larger radicand by counting bounded-norm ideals

Instead of comparing maxima we ask whether a collision between t and r
in the window t < r < 4t forces a later occurrence. A common norm cutoff
can test all radicands in a given finite range. The cutoff need only work
along an unbounded subsequence, but the bound on the later radicands
must be fixed before varying that cutoff.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H2_R1

open NumberField OeisA38552 Polynomial Filter Topology
open scoped nonZeroDivisors

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∀ᶠ X : ℕ in atTop,
    ⌊(Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} : ℝ) /
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X ∧
        Submodule.IsPrincipal (I : Ideal (𝓞 K))} + 1/2⌋₊ = classNumber K

open NumberField.InfinitePlace NumberField.Units in
theorem rounding : H1 := by
  intro K _ _
  let c := 2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K
  let d := (torsionOrder K : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|
  have hc : 0 < c := mul_pos (by positivity) (regulator_pos K)
  have hd : 0 < d := mul_pos (Nat.cast_pos.mpr (torsionOrder_pos K))
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))))
  let A := fun s : ℝ =>
    (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s} : ℝ)
  let P := fun s : ℝ =>
    (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
      Submodule.IsPrincipal (I : Ideal (𝓞 K))} : ℝ)
  have pa : Tendsto (fun s => P s / s) atTop (𝓝 (c/d)) := by
    have h (I : (Ideal (𝓞 K))⁰) :
        ClassGroup.mk0 I = 1 ↔ Submodule.IsPrincipal (I : Ideal (𝓞 K)) :=
      ClassGroup.mk0_eq_one_iff I.2
    simpa only [h] using NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K 1
  have aa : Tendsto (fun s => A s / s) atTop (𝓝 (c * classNumber K / d)) :=
    NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  have ratio : Tendsto (fun s => A s / P s) atTop (𝓝 (classNumber K : ℝ)) := by
    have lim := aa.div pa (div_pos hc hd).ne'
    rw [div_div_div_cancel_right₀ hd.ne', mul_comm c, mul_div_cancel_right₀ _ hc.ne'] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact div_div_div_cancel_right₀ hs.ne' _ _
  have band := (ratio.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (Ioo_mem_nhds (show (classNumber K : ℝ) - 1/2 < classNumber K by linarith)
      (show (classNumber K : ℝ) < classNumber K + 1/2 by linarith))
  filter_upwards [band] with X hx
  change ⌊A X / P X + 1/2⌋₊ = classNumber K
  change A X / P X ∈ Set.Ioo _ _ at hx
  rw [Nat.floor_eq_iff' (classNumber_pos K).ne']
  constructor <;> linarith [hx.1, hx.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA38552.largestEven_lt_largestOdd_negFundDisc.R2.lean
-- Scaling lemmas by @perturbedmuffin, private in the parent.
private theorem classNum_of_poly (d : ℤ) (f : ℚ[X]) (he : X ^ 2 - C (d : ℚ) = f)
    (hi : Irreducible f) :
    classNumberOfDiscriminant d = (letI := Fact.mk hi; classNumber (AdjoinRoot f)) := by
  subst f
  unfold classNumberOfDiscriminant
  split
  · rfl
  · contradiction

private theorem rootEq (q : ℚ) :
    (AdjoinRoot.root (X ^ 2 + C q)) ^ 2 = -algebraMap ℚ _ q := by
  apply eq_neg_of_add_eq_zero_left
  have h := AdjoinRoot.eval₂_root (X ^ 2 + C q)
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at h
  exact h

private theorem scaleRootEquiv (q : ℚ) :
    Nonempty (AdjoinRoot (X ^ 2 + C (4*q)) ≃ₐ[ℚ] AdjoinRoot (X ^ 2 + C q)) := by
  refine ⟨?_⟩
  let f := X ^ 2 + C q
  let g := X ^ 2 + C (4 * q)
  let fwd : AdjoinRoot g →ₐ[ℚ] AdjoinRoot f :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId ℚ _) ((2:ℚ) • AdjoinRoot.root f) (by
      simp only [g, eval₂_add, eval₂_pow, eval₂_X, eval₂_C,
        Algebra.smul_def, mul_pow]
      rw [rootEq]
      let φ := algebraMap ℚ (AdjoinRoot f)
      change φ 2 ^ 2 * -φ q + φ (4*q) = 0
      rw [← map_pow, ← map_neg, ← map_mul, ← map_add, ← map_zero φ]
      congr 1
      ring)
  let rev : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ _) ((1/2:ℚ) • AdjoinRoot.root g) (by
      simp only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_C,
        Algebra.smul_def, mul_pow]
      rw [rootEq]
      let φ := algebraMap ℚ (AdjoinRoot g)
      change φ (1/2) ^ 2 * -φ (4*q) + φ q = 0
      rw [← map_pow, ← map_neg, ← map_mul, ← map_add, ← map_zero φ]
      congr 1
      ring)
  apply AlgEquiv.ofAlgHom fwd rev <;> apply AdjoinRoot.algHom_ext <;>
    simp [fwd, rev, smul_smul]

private theorem classNumber_mul_four {k n : ℕ} (hpos : 0 < k) (hclass : HasClassNumber k n) :
    classNumberOfDiscriminant (-(4 * (k : ℤ))) = n := by
  obtain ⟨hf, hclass⟩ := hclass
  have hg : Irreducible (X ^ 2 + C (4 * (k : ℚ))) := by
    have : (0 : ℚ) < k := by exact_mod_cast hpos
    simpa using (X_pow_sub_C_irreducible_of_prime Nat.prime_two
      (a := -(4*(k : ℚ))) (fun a => by nlinarith [sq_nonneg a]))
  have pol : X ^ 2 - C (((-(4 * (k : ℤ))) : ℤ) : ℚ) = X ^ 2 + C (4*(k : ℚ)) := by
    push_cast
    rw [map_neg, sub_neg_eq_add]
  let _ := Fact.mk hf
  let _ := Fact.mk hg
  obtain ⟨e⟩ := scaleRootEquiv k
  have same := Fintype.card_congr (ClassGroup.mulEquiv
    (RingOfIntegers.mapRingEquiv e.toRingEquiv)).toEquiv
  exact (classNum_of_poly _ _ pol hg).trans (same.trans hclass)

/-- Exact parametrization of even negative fundamental discriminants,
including the class number of the unscaled field. -/
theorem even_iff (e n : ℕ) :
    (Even e ∧ IsFundamentalDiscr (-(e : ℤ)) ∧ classNumberOfDiscriminant (-(e : ℤ)) = n) ↔
    ∃ t : ℕ, e = 4*t ∧ (t % 4 = 1 ∨ t % 4 = 2) ∧ Squarefree t ∧ HasClassNumber t n := by
  constructor
  · rintro ⟨⟨a, ha⟩, fund, cl⟩
    rcases isFundamentalDiscr_iff.mp fund with ⟨m, eq, hmod, sq⟩ | ⟨_, h, _⟩
    · let t := e / 4
      have et : e = 4*t := by unfold t; omega
      have hs : Squarefree t := by
        have he : m.natAbs = t := by unfold t; omega
        rw [← he]
        exact Int.squarefree_natAbs.mpr sq
      have tp := Nat.pos_of_ne_zero hs.ne_zero
      have ht : Irreducible (X ^ 2 + C (t : ℚ)) := by
        have pos : (0 : ℚ) < t := by exact_mod_cast tp
        simpa using (X_pow_sub_C_irreducible_of_prime Nat.prime_two
          (a := -(t : ℚ)) (fun a => by nlinarith [sq_nonneg a]))
      refine ⟨t, et, by unfold t; omega, hs, ht, ?_⟩
      let _ := Fact.mk ht
      have scaled := classNumber_mul_four tp
        (n := classNumber (AdjoinRoot (X ^ 2 + C (t : ℚ)))) ⟨ht, rfl⟩
      exact scaled.symm.trans (by simpa [et] using cl)
    · omega
  · rintro ⟨t, rfl, hmod, hs, hc⟩
    refine ⟨⟨2*t, by omega⟩, isFundamentalDiscr_iff.mpr (.inl ?_), ?_⟩
    · exact ⟨-(t : ℤ), by omega, by omega, Int.squarefree_natAbs.mp (by simpa using hs)⟩
    · simpa using classNumber_mul_four (Nat.pos_of_ne_zero hs.ne_zero) hc

/-- Maximality disappears: a pair of equal even class numbers in the
specified window forces a strictly larger radicand of the same class number.
For the reverse implication about maxima, no global finiteness theorem
is needed because a maximal radicand bounds the even discriminants. -/
theorem extension_iff :
    OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2.H2 ↔
    ∀ r t n : ℕ, t < r → r < 4*t → r % 4 = 3 → (t % 4 = 1 ∨ t % 4 = 2) →
      Squarefree r → Squarefree t → Even n → HasClassNumber r n → HasClassNumber t n →
      ∃ u, r < u ∧ Squarefree u ∧ HasClassNumber u n := by
  classical
  constructor
  · intro cmp r t n _ gap res rt sr st hn hr ht
    by_contra no
    have top : IsA038552 n r := by
      refine ⟨⟨sr, hr⟩, ?_⟩
      intro m hm _
      exact le_of_not_gt (fun less => no ⟨m, less, hm⟩)
    let P := fun e : ℕ => Even e ∧ IsFundamentalDiscr (-(e : ℤ)) ∧
      classNumberOfDiscriminant (-(e : ℤ)) = n
    have bd (e) (h : P e) : e ≤ 4*r := by
      obtain ⟨u, eq, _, su, hu⟩ := (even_iff e n).mp h
      have le : u ≤ r := le_of_not_gt (fun gt => no ⟨u, gt, su, hu⟩)
      omega
    have ex : P (4*t) := (even_iff _ _).mpr ⟨t, rfl, rt, st, ht⟩
    let e := Nat.findGreatest P (4*r)
    have best : IsGreatest {m | P m} e :=
      ⟨Nat.findGreatest_spec (bd _ ex) ex, fun m hm => Nat.le_findGreatest (bd m hm) hm⟩
    exact (cmp n r e hn top res best).not_ge (gap.le.trans (best.2 ex))
  · intro more n r e hn hr res he
    obtain ⟨t, eq, rt, st, ht⟩ := (even_iff e n).mp he.1
    have maximal (u : ℕ) (hu : Squarefree u ∧ HasClassNumber u n) : u ≤ r := by
      by_cases h : r ≤ u
      · exact hr.2 hu h
      · omega
    have tr := maximal t ⟨st, ht⟩
    by_contra! h
    obtain ⟨u, gt, su, hu⟩ := more r t n (by omega) (by omega) res rt
      hr.1.1 st hn hr.1.2 ht
    exact gt.not_ge (maximal u ⟨su, hu⟩)

open Classical in
def H2 : Prop :=
  let mark := fun (X t n : ℕ) =>
    ∃ h : Irreducible (Polynomial.X ^ 2 + Polynomial.C (t : ℚ) : ℚ[X]),
      letI := Fact.mk h
      let K := AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (t : ℚ))
      ⌊(Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} : ℝ) /
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X ∧
        Submodule.IsPrincipal (I : Ideal (𝓞 K))} + 1/2⌋₊ = n
  ∀ B : ℕ, ∃ C : ℕ, ∀ N : ℕ, ∃ X ≥ N, ∀ r t n : ℕ,
    r ≤ B → t < r → r < 4*t → r % 4 = 3 → (t % 4 = 1 ∨ t % 4 = 2) →
    Squarefree r → Squarefree t → Even n → mark X r n → mark X t n →
    ∃ u, r < u ∧ u ≤ C ∧ Squarefree u ∧ mark X u n

/-- A single bound C for each finite initial range is essential. It lets
us wait until rounding has stabilized for every possible witness at once. -/
theorem test_iff (rule : H1) :
    H2 ↔ OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2.H2 := by
  classical
  rw [extension_iff]
  let mark := fun (X t n : ℕ) =>
    ∃ h : Irreducible (Polynomial.X ^ 2 + Polynomial.C (t : ℚ) : ℚ[X]),
      letI := Fact.mk h
      let K := AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (t : ℚ))
      ⌊(Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} : ℝ) /
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X ∧
        Submodule.IsPrincipal (I : Ideal (𝓞 K))} + 1/2⌋₊ = n
  have stable (B : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Iic B,
      ∀ n, mark X t n ↔ HasClassNumber t n := by
    apply (eventually_all_finite (Set.finite_Iic B)).mpr
    intro t _
    by_cases h : Irreducible (Polynomial.X ^ 2 + Polynomial.C (t : ℚ))
    · let _ := Fact.mk h
      filter_upwards [rule (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (t : ℚ)))] with X hx
      intro n
      constructor
      · rintro ⟨h', eq⟩
        exact ⟨h', hx.symm.trans eq⟩
      · rintro ⟨h', eq⟩
        exact ⟨h', hx.trans eq⟩
    · exact Eventually.of_forall fun _ _ =>
        ⟨fun ⟨hi, _⟩ => (h hi).elim, fun ⟨hi, _⟩ => (h hi).elim⟩
  constructor
  · intro test r t n tr gap res rt sr st even hr ht
    obtain ⟨C, find⟩ := test r
    obtain ⟨N, hn⟩ := eventually_atTop.mp (stable (max C r))
    obtain ⟨X, large, step⟩ := find N
    have eq := hn X large
    have mr : mark X r n := (eq r (le_max_right C r) n).mpr hr
    have mt : mark X t n := (eq t (tr.le.trans (le_max_right C r)) n).mpr ht
    obtain ⟨u, hu, bd, su, mu⟩ := step r t n le_rfl tr gap res rt sr st even mr mt
    exact ⟨u, hu, su, (eq u (bd.trans (le_max_left C r)) n).mp mu⟩
  intro more B
  have bounds : ∀ᶠ C : ℕ in atTop, ∀ r ∈ Set.Iic B, ∀ t ∈ Set.Iic B, ∀ n : ℕ,
      t < r → r < 4*t → r % 4 = 3 → (t % 4 = 1 ∨ t % 4 = 2) →
      Squarefree r → Squarefree t → Even n → HasClassNumber r n → HasClassNumber t n →
      ∃ u, r < u ∧ u ≤ C ∧ Squarefree u ∧ HasClassNumber u n := by
    apply (eventually_all_finite (Set.finite_Iic B)).mpr
    intro r _
    apply (eventually_all_finite (Set.finite_Iic B)).mpr
    intro t _
    by_cases ex : ∃ n, t < r ∧ r < 4*t ∧ r % 4 = 3 ∧ (t % 4 = 1 ∨ t % 4 = 2) ∧
        Squarefree r ∧ Squarefree t ∧ Even n ∧ HasClassNumber r n ∧ HasClassNumber t n
    · obtain ⟨n, tr, gap, res, rt, sr, st, even, hr, ht⟩ := ex
      obtain ⟨u, hu, su, cu⟩ := more r t n tr gap res rt sr st even hr ht
      filter_upwards [eventually_ge_atTop u] with C hC
      intro m _ _ _ _ _ _ _ hm _
      obtain ⟨_, hn⟩ := hr
      obtain ⟨_, hm'⟩ := hm
      have eq : n = m := hn.symm.trans hm'
      exact ⟨u, hu, hC, su, eq ▸ cu⟩
    · apply Eventually.of_forall
      intro _ n tr gap res rt sr st even hr ht
      exact (ex ⟨n, tr, gap, res, rt, sr, st, even, hr, ht⟩).elim
  obtain ⟨C, hc⟩ := bounds.exists
  refine ⟨C, fun N => ?_⟩
  obtain ⟨X, hx, eq⟩ := ((eventually_ge_atTop N).and (stable (max B C))).exists
  refine ⟨X, hx, ?_⟩
  intro r t n rb tr gap res rt sr st even mr mt
  have hr := (eq r (rb.trans (le_max_left B C)) n).mp mr
  have ht := (eq t ((tr.le.trans rb).trans (le_max_left B C)) n).mp mt
  obtain ⟨u, hu, bd, su, cu⟩ := hc r rb t (tr.le.trans rb) n tr gap res rt sr st even hr ht
  exact ⟨u, hu, bd, su, (eq u (bd.trans (le_max_right B C)) n).mpr cu⟩

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2.H2 :=
  fun h => (test_iff h).mp

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H2_R1
