import OMAReductions.R_wp_furstenberg_R3_H2_R1

/-!
Ergodic-decomposition and Cesaro-density reduction of `wp-furstenberg.R3.H2.R1.H3`
(strictly jointly ergodic singular atomless non-Rajchman branch of Furstenberg's
×2 ×3 conjecture).

Unconditionally proves:
1. Lower-Cesaro-mean / density-zero discharge: if the positive real part
   `d ↦ max 0 (∫ fourier (k * (3^d - 2^d)) ∂μ).re` has lower Cesaro mean `0`
   (strictly generalizing `Tendsto ... (nhds 0)` and lower-density Rajchman
   measures with arbitrarily large sparse peaks), then arbitrarily long small
   one-sided correlation blocks exist by pigeonhole.
2. Invariant-set limsup stabilization (`strictify_inv_mp`): every `μ`-a.e.
   `T`-invariant measurable set agrees `μ`-a.e. with a strictly `T`-invariant
   measurable set, yielding strict invariant sets of measure in `(0, 1)` from
   `¬ Ergodic`.
3. Atom-of-`I_u` cyclic decomposition (`atom_cyclic_decomp`): if the strictly
   `mulBy u`-invariant `σ`-algebra `I_u` contains a positive-measure atom `A`,
   then `A` is `mulBy v`-periodic mod `μ` of some minimal period `p ≥ 2`, its
   `p` preimage translates `mulBy (v ^ j) ⁻¹' A` are pairwise `μ`-a.e. disjoint
   of measure `1/p` covering `univ` mod `μ`, and `ν := p • μ.restrict A` is a
   `mulBy u`-ergodic, `mulBy (v ^ p)`-invariant, `¬ Ergodic (mulBy (v ^ p))`,
   atomless, singular probability measure with pairwise mutually singular
   `mulBy (v ^ j)`-pushforwards and an exact `p`-term Fourier average formula.
4. Double-atom cyclic grid (`double_atom_grid`): when both `I_2` and `I_3` have
   positive-measure atoms of minimal periods `p ≥ 2` and `q ≥ 2`, the normalized
   restriction `ρ := (p * q) • μ.restrict (A ∩ B)` is simultaneously
   `mulBy (2 ^ q)`-ergodic and `mulBy (3 ^ p)`-ergodic, atomless, singular, with
   `p * q` pairwise mutually singular `(2^i * 3^j)`-pushforwards and an exact
   `q × p` Fourier average formula.
5. Atomless-`σ`-algebra intermediate value theorem (`exists_inv_measure_eq`):
   whenever `I_v` has no positive-measure atoms, `I_v` attains every measure
   value `t ∈ [0, 1]` by greedy exhaustion (no Zorn's lemma).

Splits `wp-furstenberg.R3.H2.R1.H3` cleanly into:
- `H1`: finite `q × p` cyclic grid (`p, q ≥ 2`, `ρ` both `×2^q`- and `×3^p`-ergodic),
- `H2`: half-atomic case (`(u, v) ∈ {(2, 3), (3, 2)}`, `ν` is `×u`-ergodic and
  `×v^p`-invariant with `p ≥ 2` and `¬ Ergodic (mulBy (v^p)) ν`, while `I_v(μ)`
  is completely atomless taking every measure in `[0, 1]`),
- `H3`: doubly atomless case (both `I_2(μ)` and `I_3(μ)` attain every measure
  in `[0, 1]`).
All three hypotheses also carry the strictly positive lower Cesaro mean bound.
-/

namespace OMA.R_wp_furstenberg_R3_H2_R1_H3_R1

noncomputable section

open MeasureTheory Set Filter OMA.S_wp_furstenberg

/-- Finite `q × p` cyclic grid branch (`p, q ≥ 2`): a single atomless singular
probability measure `ρ` is simultaneously `mulBy (2 ^ q)`-ergodic and
`mulBy (3 ^ p)`-ergodic, with `p * q` pairwise mutually singular pushforwards
whose average matches the lacunary Fourier correlations of `μ`. -/
def H1 : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    ∀ ρ : Measure Circle1, IsProbabilityMeasure ρ →
      MeasurePreserving (mulBy (2 ^ q)) ρ ρ → MeasurePreserving (mulBy (3 ^ p)) ρ ρ →
      Ergodic (mulBy (2 ^ q)) ρ → Ergodic (mulBy (3 ^ p)) ρ →
      (∀ x : Circle1, ρ {x} = 0) → ρ ⟂ₘ volume →
      (∀ i₁ < q, ∀ j₁ < p, ∀ i₂ < q, ∀ j₂ < p, (i₁, j₁) ≠ (i₂, j₂) →
        Measure.map (mulBy (2 ^ i₁ * 3 ^ j₁)) ρ ⟂ₘ Measure.map (mulBy (2 ^ i₂ * 3 ^ j₂)) ρ) →
      ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
        let f : ℕ → ℂ := fun d =>
          (1 / ((p * q : ℕ) : ℂ)) * ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range p,
            ∫ x : Circle1, fourier (T := (1 : ℝ))
              ((k : ℤ) * 2 ^ i * 3 ^ j * (3 ^ d - 2 ^ d)) x ∂ρ
        (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          c * (N : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, max 0 (f d).re) →
        ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, 1 ≤ L →
          ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L → (f d).re ≤ ε

/-- Half-atomic branch (`(u, v) ∈ {(2, 3), (3, 2)}`): `ν` is `mulBy u`-ergodic,
`mulBy (v ^ p)`-invariant (`p ≥ 2`), not `mulBy (v ^ p)`-ergodic, atomless, and
singular, with pairwise mutually singular `mulBy (v ^ j)`-pushforwards whose
average `μ` has completely atomless `mulBy v`-invariant `σ`-algebra. -/
def H2 : Prop :=
  ∀ u v : ℕ, ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) →
    ∀ p : ℕ, 2 ≤ p →
      ∀ ν : Measure Circle1, IsProbabilityMeasure ν →
        MeasurePreserving (mulBy u) ν ν → MeasurePreserving (mulBy (v ^ p)) ν ν →
        Ergodic (mulBy u) ν → ¬ Ergodic (mulBy (v ^ p)) ν →
        (∀ x : Circle1, ν {x} = 0) → ν ⟂ₘ volume →
        (∀ j₁ < p, ∀ j₂ < p, j₁ ≠ j₂ →
          Measure.map (mulBy (v ^ j₁)) ν ⟂ₘ Measure.map (mulBy (v ^ j₂)) ν) →
        let μ : Measure Circle1 :=
          ((p : ENNReal)⁻¹) • ∑ j ∈ Finset.range p, Measure.map (mulBy (v ^ j)) ν
        (∀ t : ENNReal, t ≤ 1 →
          ∃ B : Set Circle1, MeasurableSet B ∧ mulBy v ⁻¹' B = B ∧ μ B = t) →
        ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
          let f : ℕ → ℂ := fun d =>
            (1 / (p : ℂ)) * ∑ j ∈ Finset.range p,
              ∫ x : Circle1, fourier (T := (1 : ℝ))
                ((k : ℤ) * (v : ℤ) ^ j * (3 ^ d - 2 ^ d)) x ∂ν
          (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            c * (N : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, max 0 (f d).re) →
          ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, 1 ≤ L →
            ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L → (f d).re ≤ ε

/-- Doubly atomless branch: neither the `mulBy 2`-invariant nor the
`mulBy 3`-invariant `σ`-algebra has a positive-measure atom (both attain every
measure value in `[0, 1]`), and the positive real part of the lacunary Fourier
correlations has strictly positive lower Cesaro mean. -/
def H3 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    (∀ t : ENNReal, t ≤ 1 →
      ∃ A : Set Circle1, MeasurableSet A ∧ mulBy 2 ⁻¹' A = A ∧ μ A = t) →
    (∀ t : ENNReal, t ≤ 1 →
      ∃ B : Set Circle1, MeasurableSet B ∧ mulBy 3 ⁻¹' B = B ∧ μ B = t) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
      let f : ℕ → ℂ := fun d =>
        ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        c * (N : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, max 0 (f d).re) →
      ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, 1 ≤ L →
        ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L → (f d).re ≤ ε

section Helpers

/-! ### Part 0: Small utility lemmas -/

private def negMod (p j : ℕ) : ℕ := (p - j) % p

private lemma negMod_lt {p : ℕ} (hp : 0 < p) (j : ℕ) : negMod p j < p :=
  Nat.mod_lt _ hp

private lemma negMod_add_eq {p j : ℕ} (hj0 : j ≠ 0) (hjp : j < p) : negMod p j + j = p := by
  dsimp only [negMod]; rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma negMod_invol {p j : ℕ} (hp : 0 < p) (hjp : j < p) : negMod p (negMod p j) = j := by
  dsimp only [negMod]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · rw [Nat.mod_eq_of_lt (show p - j < p by omega), show p - (p - j) = j by omega,
      Nat.mod_eq_of_lt hjp]

private lemma negMod_inj {p j₁ j₂ : ℕ} (hp : 0 < p) (h1 : j₁ < p) (h2 : j₂ < p)
    (heq : negMod p j₁ = negMod p j₂) : j₁ = j₂ := by
  have := congrArg (negMod p) heq
  rwa [negMod_invol hp h1, negMod_invol hp h2] at this

private lemma sum_negMod {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 0 < p) (g : ℕ → M) :
    ∑ j ∈ Finset.range p, g (negMod p j) = ∑ i ∈ Finset.range p, g i :=
  Finset.sum_bij (fun j _ => negMod p j)
    (fun j _ => Finset.mem_range.mpr (negMod_lt hp j))
    (fun _ h1 _ h2 h => negMod_inj hp (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) h)
    (fun i hi => ⟨negMod p i, Finset.mem_range.mpr (negMod_lt hp i),
      negMod_invol hp (Finset.mem_range.mp hi)⟩)
    (fun _ _ => rfl)

private lemma ennreal_eq_zero_of_add_eq {a b : ENNReal} (ha : a ≠ ⊤) (h : a + b = a) : b = 0 :=
  (ENNReal.add_right_inj ha).mp (by simpa [add_zero] using h)

private lemma ae_eq_set_of_diff_null {μ : Measure Circle1} {A B : Set Circle1}
    (h1 : μ (A \ B) = 0) (h2 : μ (B \ A) = 0) : A =ᵐ[μ] B := by
  change ∀ᵐ x ∂μ, (x ∈ A) = (x ∈ B)
  rw [ae_iff]
  have hsub : {x : Circle1 | ¬ (x ∈ A) = (x ∈ B)} ⊆ (A \ B) ∪ (B \ A) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, eq_iff_iff] at hx
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  exact measure_mono_null hsub (measure_union_null h1 h2)

private lemma diff_null_of_ae_eq_set {μ : Measure Circle1} {A B : Set Circle1}
    (h : A =ᵐ[μ] B) : μ (A \ B) = 0 ∧ μ (B \ A) = 0 := by
  change ∀ᵐ x ∂μ, (x ∈ A) = (x ∈ B) at h
  rw [ae_iff] at h
  exact ⟨measure_mono_null (fun x hx => by simp [hx.1, hx.2]) h,
         measure_mono_null (fun x hx => by simp [hx.1, hx.2]) h⟩

private lemma ae_eq_set_inter {μ : Measure Circle1} {A B C D : Set Circle1}
    (h1 : A =ᵐ[μ] B) (h2 : C =ᵐ[μ] D) : (A ∩ C : Set Circle1) =ᵐ[μ] (B ∩ D : Set Circle1) := by
  have hd1 := diff_null_of_ae_eq_set h1
  have hd2 := diff_null_of_ae_eq_set h2
  refine ae_eq_set_of_diff_null ?_ ?_
  · have hsub : (A ∩ C) \ (B ∩ D) ⊆ (A \ B) ∪ (C \ D) := fun x ⟨⟨ha, hc⟩, hn⟩ => by
      by_cases hb : x ∈ B
      · exact Or.inr ⟨hc, fun hd => hn ⟨hb, hd⟩⟩
      · exact Or.inl ⟨ha, hb⟩
    exact measure_mono_null hsub (measure_union_null hd1.1 hd2.1)
  · have hsub : (B ∩ D) \ (A ∩ C) ⊆ (B \ A) ∪ (D \ C) := fun x ⟨⟨hb, hd⟩, hn⟩ => by
      by_cases ha : x ∈ A
      · exact Or.inr ⟨hd, fun hc => hn ⟨ha, hc⟩⟩
      · exact Or.inl ⟨hb, ha⟩
    exact measure_mono_null hsub (measure_union_null hd1.2 hd2.2)

private lemma ae_eq_set_inter_right {μ : Measure Circle1} (S : Set Circle1) {C D : Set Circle1}
    (h : C =ᵐ[μ] D) : (S ∩ C : Set Circle1) =ᵐ[μ] (S ∩ D : Set Circle1) :=
  ae_eq_set_inter (EventuallyEq.rfl : S =ᵐ[μ] S) h

private lemma ae_eq_set_diff_right {μ : Measure Circle1} (S : Set Circle1) {C D : Set Circle1}
    (h : C =ᵐ[μ] D) : (S \ C : Set Circle1) =ᵐ[μ] (S \ D : Set Circle1) := by
  have hd := diff_null_of_ae_eq_set h
  refine ae_eq_set_of_diff_null ?_ ?_
  · have hsub : (S \ C) \ (S \ D) ⊆ D \ C := fun x hx =>
      ⟨by_contra fun hnd => hx.2 ⟨hx.1.1, hnd⟩, hx.1.2⟩
    exact measure_mono_null hsub hd.2
  · have hsub : (S \ D) \ (S \ C) ⊆ C \ D := fun x hx =>
      ⟨by_contra fun hnc => hx.2 ⟨hx.1.1, hnc⟩, hx.1.2⟩
    exact measure_mono_null hsub hd.1

private lemma ae_eq_empty_iff_zero {μ : Measure Circle1} {S : Set Circle1} :
    S =ᵐ[μ] (∅ : Set Circle1) ↔ μ S = 0 := by
  constructor
  · intro h; simpa using (diff_null_of_ae_eq_set h).1
  · intro h; exact ae_eq_set_of_diff_null (by simpa using h) (by simp)

private lemma ae_eq_univ_iff_compl_zero {μ : Measure Circle1} {S : Set Circle1} :
    S =ᵐ[μ] (Set.univ : Set Circle1) ↔ μ Sᶜ = 0 := by
  constructor
  · intro h; simpa [Set.sdiff_eq, Set.univ_inter] using (diff_null_of_ae_eq_set h).2
  · intro h; exact ae_eq_set_of_diff_null (by simp) (by simpa [Set.sdiff_eq] using h)

private lemma eventuallyConst_of_zero {μ : Measure Circle1} {S : Set Circle1} (h : μ S = 0) :
    EventuallyConst S (ae μ) :=
  eventuallyConst_set.mpr (Or.inr (by rw [ae_iff]; simpa using h))

private lemma eventuallyConst_of_compl_zero {μ : Measure Circle1} {S : Set Circle1} (h : μ Sᶜ = 0) :
    EventuallyConst S (ae μ) :=
  eventuallyConst_set.mpr (Or.inl (by rw [ae_iff]; exact h))

private lemma measure_union_ae_disj {μ : Measure Circle1} {A B : Set Circle1}
    (hBm : MeasurableSet B) (h0 : μ (A ∩ B) = 0) : μ (A ∪ B) = μ A + μ B := by
  have h := measure_union_add_inter (μ := μ) A hBm
  rwa [h0, add_zero] at h

private lemma measure_biUnion_range_null {μ : Measure Circle1} {n : ℕ} {f : ℕ → Set Circle1}
    (h : ∀ i < n, μ (f i) = 0) : μ (⋃ i ∈ Finset.range n, f i) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert]
    exact measure_union_null (h n (by omega)) (ih fun i hi => h i (by omega))

private lemma measure_biUnion_range_eq_sum {μ : Measure Circle1} {n : ℕ} {f : ℕ → Set Circle1}
    (hm : ∀ i < n, MeasurableSet (f i))
    (hd : ∀ i < n, ∀ j < n, i ≠ j → μ (f i ∩ f j) = 0) :
    μ (⋃ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, μ (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert Finset.notMem_range_self,
      Set.union_comm, measure_union_ae_disj (hm n (by omega))]
    · rw [ih (fun i hi => hm i (by omega)) (fun i hi j hj hij => hd i (by omega) j (by omega) hij),
        add_comm]
    · rw [Set.iUnion₂_inter]
      exact measure_biUnion_range_null fun i hi =>
        hd i (by omega) n (by omega) (by omega)

private lemma measure_eq_sum_cycle {μ : Measure Circle1} {p : ℕ} (hp : 0 < p)
    {ν : Measure Circle1} {A_of : ℕ → Set Circle1}
    (hAm : ∀ i < p, MeasurableSet (A_of i))
    (hdisj : ∀ i < p, ∀ j < p, i ≠ j → μ (A_of i ∩ A_of j) = 0)
    (hcov : μ (⋃ i ∈ Finset.range p, A_of i)ᶜ = 0)
    (g : ℕ → ℕ) (hmap : ∀ j < p, Measure.map (mulBy (g j)) ν =
      (p : ENNReal) • μ.restrict (A_of (negMod p j))) :
    μ = ((p : ENNReal)⁻¹) • ∑ j ∈ Finset.range p, Measure.map (mulBy (g j)) ν := by
  have hp0 : (p : ENNReal) ≠ 0 := by exact_mod_cast hp.ne'
  have hptop : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
  ext S hSm
  simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ j ∈ Finset.range p,
      (Measure.map (mulBy (g j)) ν) S = (p : ENNReal) * μ (S ∩ A_of (negMod p j)) := by
    intro j hj
    rw [hmap j (Finset.mem_range.mp hj), Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_negMod hp (fun i => μ (S ∩ A_of i)),
    ← mul_assoc, ENNReal.inv_mul_cancel hp0 hptop, one_mul]
  have hsum : ∑ i ∈ Finset.range p, μ (S ∩ A_of i) = μ (⋃ i ∈ Finset.range p, S ∩ A_of i) :=
    (measure_biUnion_range_eq_sum
      (fun i hi => hSm.inter (hAm i hi))
      (fun i hi j hj hij => measure_mono_null
        (show (S ∩ A_of i) ∩ (S ∩ A_of j) ⊆ A_of i ∩ A_of j from fun _ hx => ⟨hx.1.2, hx.2.2⟩)
        (hdisj i hi j hj hij))).symm
  rw [hsum, ← Set.inter_iUnion₂]
  have hUm : MeasurableSet (⋃ i ∈ Finset.range p, A_of i) :=
    Finset.measurableSet_biUnion _ fun i hi => hAm i (Finset.mem_range.mp hi)
  have hsplit := measure_inter_add_sdiff (μ := μ) S hUm
  rw [measure_mono_null (show S \ (⋃ i ∈ Finset.range p, A_of i) ⊆ (⋃ i ∈ Finset.range p, A_of i)ᶜ from
    fun _ hx => hx.2) hcov, add_zero] at hsplit
  exact hsplit.symm

/-! ### Part 1: Lower Cesaro mean discharge via pigeonhole -/

private lemma block_of_small_pos_cesaro (f : ℕ → ℂ)
    (hlow : ¬ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, max 0 (f d).re)
    (ε : ℝ) (hε : 0 < ε) (L : ℕ) (hL : 1 ≤ L) :
    ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L → (f d).re ≤ ε := by
  by_contra hno
  push Not at hno
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine hlow ⟨ε / (2 * (L : ℝ)), div_pos hε (by linarith), 2 * L, ?_⟩
  intro N hN
  let q := N / L
  have hqL : q * L ≤ N := Nat.div_mul_le_self N L
  have hNlt : N < (q + 1) * L := by
    have h1 := Nat.div_add_mod N L
    have h2 := Nat.mod_lt N (by omega : 0 < L)
    rw [mul_comm] at h1
    change q * L + N % L = N at h1
    nlinarith
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hN
  have hblock : ∀ j ∈ Finset.range q,
      ε ≤ ∑ d ∈ Finset.Ioc (j * L) (j * L + L), max 0 (f d).re := by
    intro j _
    obtain ⟨d, hd1, hd2, hdε⟩ := hno (j * L)
    have hmem : d ∈ Finset.Ioc (j * L) (j * L + L) := Finset.mem_Ioc.mpr ⟨hd1, hd2⟩
    have hle := Finset.single_le_sum (f := fun t => max 0 (f t).re)
      (fun t _ => le_max_left 0 _) hmem
    exact le_trans hdε.le (le_trans (le_max_right 0 _) hle)
  have hsum_blocks : (q : ℝ) * ε ≤
      ∑ j ∈ Finset.range q, ∑ d ∈ Finset.Ioc (j * L) (j * L + L), max 0 (f d).re := by
    calc (q : ℝ) * ε = ∑ _j ∈ Finset.range q, ε := by simp
      _ ≤ _ := Finset.sum_le_sum hblock
  have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ)
      (fun j => Finset.Ioc (j * L) (j * L + L)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hdi hdj
    rw [Finset.mem_Ioc] at hdi hdj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i + 1) * L ≤ j * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
      nlinarith
    · have : (j + 1) * L ≤ i * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hgt)
      nlinarith
  have hbiUnion_sub : (Finset.range q).biUnion (fun j => Finset.Ioc (j * L) (j * L + L)) ⊆
      Finset.Icc 1 N := by
    intro d hd
    rw [Finset.mem_biUnion] at hd
    obtain ⟨j, hj, hdj⟩ := hd
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc] at hdj
    rw [Finset.mem_Icc]
    have hmul : (j + 1) * L ≤ q * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hj)
    exact ⟨by omega, by nlinarith⟩
  have hsum_le : ∑ j ∈ Finset.range q, ∑ d ∈ Finset.Ioc (j * L) (j * L + L), max 0 (f d).re ≤
      ∑ d ∈ Finset.Icc 1 N, max 0 (f d).re := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub fun _ _ _ => le_max_left 0 _
  have hN_le : (N : ℝ) ≤ 2 * (L : ℝ) * (q : ℝ) := by
    have h1 : (N : ℝ) ≤ ((q + 1) * L : ℕ) := by exact_mod_cast hNlt.le
    push_cast at h1
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    nlinarith
  have hcmp : ε / (2 * (L : ℝ)) * (N : ℝ) ≤ (q : ℝ) * ε := by
    have hpos : 0 < 2 * (L : ℝ) := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  exact le_trans hcmp (le_trans hsum_blocks hsum_le)

/-! ### Part 2: Strict invariance, `mulBy` identities, and `I_u` atoms -/

private lemma mulBy_comp (a b : ℕ) : mulBy a ∘ mulBy b = mulBy (a * b) := by
  ext x; simp [mulBy, mul_smul]

private lemma mulBy_comm (a b : ℕ) : Function.Commute (mulBy a) (mulBy b) := fun x => by
  simp only [mulBy, smul_smul, mul_comm]

private lemma mulBy_iterate (a n : ℕ) : (mulBy a)^[n] = mulBy (a ^ n) := by
  induction n with
  | zero => ext x; simp [mulBy]
  | succ n ih =>
    ext x
    rw [Function.iterate_succ_apply', ih]
    simp [mulBy, pow_succ', mul_smul]

private lemma mp_mulBy_pow {μ : Measure Circle1} {a : ℕ}
    (ha : MeasurePreserving (mulBy a) μ μ) (n : ℕ) :
    MeasurePreserving (mulBy (a ^ n)) μ μ := by
  rw [← mulBy_iterate a n]; exact ha.iterate n

private lemma mp_mulBy_mul {μ : Measure Circle1} {a b : ℕ}
    (ha : MeasurePreserving (mulBy a) μ μ) (hb : MeasurePreserving (mulBy b) μ μ) :
    MeasurePreserving (mulBy (a * b)) μ μ := by
  rw [← mulBy_comp a b]; exact ha.comp hb

private lemma preimage_mulBy_eq_of_inv {a : ℕ} {A : Set Circle1}
    (hA : mulBy a ⁻¹' A = A) (n : ℕ) : mulBy (a ^ n) ⁻¹' A = A := by
  induction n with
  | zero => ext x; simp [mulBy]
  | succ n ih =>
    have : mulBy (a ^ (n + 1)) = mulBy a ∘ mulBy (a ^ n) := by
      rw [pow_succ', ← mulBy_comp]
    rw [this, Set.preimage_comp, hA, ih]

private lemma strictify_inv_mp {μ : Measure Circle1} {T : Circle1 → Circle1}
    (hT : MeasurePreserving T μ μ) (A : Set Circle1) (hA : MeasurableSet A)
    (hinv : T ⁻¹' A =ᵐ[μ] A) :
    ∃ E : Set Circle1, MeasurableSet E ∧ T ⁻¹' E = E ∧ E =ᵐ[μ] A ∧
      E = ⋂ N : ℕ, ⋃ n : ℕ, T^[N + n] ⁻¹' A := by
  let E : Set Circle1 := ⋂ N : ℕ, ⋃ n : ℕ, T^[N + n] ⁻¹' A
  have hEm : MeasurableSet E :=
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => hA.preimage (hT.measurable.iterate (N + n))
  have hEinv : T ⁻¹' E = E := by
    ext x
    simp only [E, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hx N
      obtain ⟨n, hn⟩ := hx N
      refine ⟨n + 1, ?_⟩
      rwa [show N + (n + 1) = (N + n).succ by omega, Function.iterate_succ_apply]
    · intro hx N
      obtain ⟨n, hn⟩ := hx (N + 1)
      refine ⟨n, ?_⟩
      rw [← Function.iterate_succ_apply]
      rwa [show (N + n).succ = N + 1 + n by omega]
  have hiter : ∀ k : ℕ, T^[k] ⁻¹' A =ᵐ[μ] A := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : T^[k + 1] ⁻¹' A = T ⁻¹' (T^[k] ⁻¹' A) := by
        rw [Function.iterate_succ, Set.preimage_comp]
      rw [h1]
      exact (hT.quasiMeasurePreserving.preimage_ae_eq ih).trans hinv
  have hEA1 : μ (E \ A) = 0 := by
    have hsub : E \ A ⊆ ⋃ n : ℕ, (T^[n] ⁻¹' A) \ A := by
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx.1 0)
      exact Set.mem_iUnion.mpr ⟨n, by simpa using hn, hx.2⟩
    exact measure_mono_null hsub (measure_iUnion_null fun n => (diff_null_of_ae_eq_set (hiter n)).1)
  have hEA2 : μ (A \ E) = 0 := by
    have hsub : A \ E ⊆ ⋃ N : ℕ, A \ (T^[N] ⁻¹' A) := by
      intro x hx
      have : ¬ ∀ N : ℕ, ∃ n : ℕ, x ∈ T^[N + n] ⁻¹' A := fun h =>
        hx.2 (Set.mem_iInter.mpr fun N => Set.mem_iUnion.mpr (h N))
      push Not at this
      obtain ⟨N, hN⟩ := this
      exact Set.mem_iUnion.mpr ⟨N, hx.1, by simpa using hN 0⟩
    exact measure_mono_null hsub (measure_iUnion_null fun N => (diff_null_of_ae_eq_set (hiter N)).2)
  exact ⟨E, hEm, hEinv, ae_eq_set_of_diff_null hEA1 hEA2, rfl⟩

private lemma exists_strict_nontrivial_of_not_ergodic {μ : Measure Circle1} [IsProbabilityMeasure μ]
    {T : Circle1 → Circle1} (hT : MeasurePreserving T μ μ) (hne : ¬ Ergodic T μ) :
    ∃ A : Set Circle1, MeasurableSet A ∧ T ⁻¹' A = A ∧ 0 < μ A ∧ μ A < 1 := by
  by_contra h
  push Not at h
  apply hne
  refine ⟨hT, ⟨fun S hSm hSinv => ?_⟩⟩
  by_cases h0 : μ S = 0
  · exact eventuallyConst_of_zero h0
  · have hge1 : 1 ≤ μ S := h S hSm hSinv (pos_iff_ne_zero.mpr h0)
    have hle1 : μ S ≤ 1 := by rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ _)
    have hS1 : μ S = 1 := le_antisymm hle1 hge1
    have hsum : μ S + μ Sᶜ = 1 := by rw [measure_add_measure_compl hSm, measure_univ]
    rw [hS1] at hsum
    exact eventuallyConst_of_compl_zero (ennreal_eq_zero_of_add_eq ENNReal.one_ne_top hsum)

private lemma atom_cyclic_decomp {μ : Measure Circle1} [IsProbabilityMeasure μ]
    {u v : ℕ} (hu : MeasurePreserving (mulBy u) μ μ) (hv : MeasurePreserving (mulBy v) μ μ)
    (hjoint : ∀ A : Set Circle1, MeasurableSet A → mulBy u ⁻¹' A = A → mulBy v ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0)
    (hneu : ¬ Ergodic (mulBy u) μ) (hnev : ¬ Ergodic (mulBy v) μ)
    (hatom : ∀ x : Circle1, μ {x} = 0) (hsing : μ ⟂ₘ volume)
    (A : Set Circle1) (hAm : MeasurableSet A) (hAu : mulBy u ⁻¹' A = A) (hApos : 0 < μ A)
    (hAatom : ∀ C : Set Circle1, MeasurableSet C → mulBy u ⁻¹' C = C →
      μ (A ∩ C) = 0 ∨ μ (A \ C) = 0) :
    ∃ p : ℕ, 2 ≤ p ∧
      (∀ i < p, ∀ j < p, i ≠ j → μ ((mulBy (v ^ i) ⁻¹' A) ∩ (mulBy (v ^ j) ⁻¹' A)) = 0) ∧
      mulBy (v ^ p) ⁻¹' A =ᵐ[μ] A ∧
      μ (⋃ j ∈ Finset.range p, mulBy (v ^ j) ⁻¹' A)ᶜ = 0 ∧
      let ν : Measure Circle1 := (p : ENNReal) • μ.restrict A
      IsProbabilityMeasure ν ∧
      MeasurePreserving (mulBy u) ν ν ∧
      MeasurePreserving (mulBy (v ^ p)) ν ν ∧
      Ergodic (mulBy u) ν ∧
      ¬ Ergodic (mulBy (v ^ p)) ν ∧
      (∀ x : Circle1, ν {x} = 0) ∧
      ν ⟂ₘ volume ∧
      (∀ j < p, Measure.map (mulBy (v ^ j)) ν =
        (p : ENNReal) • μ.restrict (mulBy (v ^ negMod p j) ⁻¹' A)) ∧
      (∀ j₁ < p, ∀ j₂ < p, j₁ ≠ j₂ →
        Measure.map (mulBy (v ^ j₁)) ν ⟂ₘ Measure.map (mulBy (v ^ j₂)) ν) ∧
      μ = ((p : ENNReal)⁻¹) • ∑ j ∈ Finset.range p, Measure.map (mulBy (v ^ j)) ν ∧
      (∀ m : ℤ, (∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂μ) =
        (1 / (p : ℂ)) * ∑ j ∈ Finset.range p,
          ∫ x : Circle1, fourier (T := (1 : ℝ)) (m * (v : ℤ) ^ j) x ∂ν) := by
  let A_of : ℕ → Set Circle1 := fun j => mulBy (v ^ j) ⁻¹' A
  have hA_meas : ∀ j : ℕ, MeasurableSet (A_of j) := fun j =>
    hAm.preimage (mp_mulBy_pow hv j).measurable
  have hA_u : ∀ j : ℕ, mulBy u ⁻¹' A_of j = A_of j := by
    intro j; ext x; simp only [A_of, Set.mem_preimage]
    change mulBy (v ^ j) (mulBy u x) ∈ A ↔ mulBy (v ^ j) x ∈ A
    rw [mulBy_comm (v ^ j) u x, ← Set.mem_preimage, hAu]
  have hA_mu : ∀ j : ℕ, μ (A_of j) = μ A := fun j =>
    (mp_mulBy_pow hv j).measure_preimage hAm.nullMeasurableSet
  have hA_lt1 : μ A < 1 := by
    by_contra hge
    have hle1 : μ A ≤ 1 := by rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ _)
    have hA1 : μ A = 1 := le_antisymm hle1 (le_of_not_gt hge)
    have hsum : μ A + μ Aᶜ = 1 := by rw [measure_add_measure_compl hAm, measure_univ]
    rw [hA1] at hsum
    have hAc0 : μ Aᶜ = 0 := ennreal_eq_zero_of_add_eq ENNReal.one_ne_top hsum
    apply hneu
    refine ⟨hu, ⟨fun C hCm hCu => ?_⟩⟩
    rcases hAatom C hCm hCu with h0 | h1
    · have hsub : C ⊆ (A ∩ C) ∪ Aᶜ := fun x hx => by
        by_cases hxA : x ∈ A
        · exact Or.inl ⟨hxA, hx⟩
        · exact Or.inr hxA
      exact eventuallyConst_of_zero (measure_mono_null hsub (measure_union_null h0 hAc0))
    · have hsub : Cᶜ ⊆ (A \ C) ∪ Aᶜ := fun x hx => by
        by_cases hxA : x ∈ A
        · exact Or.inl ⟨hxA, hx⟩
        · exact Or.inr hxA
      exact eventuallyConst_of_compl_zero (measure_mono_null hsub (measure_union_null h1 hAc0))
  have hA_inter : ∀ i j : ℕ, i ≤ j → μ (A_of i ∩ A_of j) = μ (A ∩ A_of (j - i)) := by
    intro i j hij
    have heq : A_of i ∩ A_of j = mulBy (v ^ i) ⁻¹' (A ∩ A_of (j - i)) := by
      ext x; simp only [A_of, Set.mem_inter_iff, Set.mem_preimage]
      have hcomp : mulBy (v ^ (j - i)) (mulBy (v ^ i) x) = mulBy (v ^ j) x := by
        change (mulBy (v ^ (j - i)) ∘ mulBy (v ^ i)) x = _
        rw [mulBy_comp, ← pow_add, Nat.sub_add_cancel hij]
      rw [hcomp]
    rw [heq]
    exact (mp_mulBy_pow hv i).measure_preimage (hAm.inter (hA_meas (j - i))).nullMeasurableSet
  have hex_ret : ∃ j : ℕ, 1 ≤ j ∧ μ (A \ A_of j) = 0 := by
    by_contra hno
    push Not at hno
    have hdisj : ∀ i j : ℕ, i ≠ j → μ (A_of i ∩ A_of j) = 0 := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [hA_inter i j hlt.le]
        exact (hAatom (A_of (j - i)) (hA_meas _) (hA_u _)).resolve_right (hno (j - i) (by omega))
      · rw [Set.inter_comm, hA_inter j i hgt.le]
        exact (hAatom (A_of (i - j)) (hA_meas _) (hA_u _)).resolve_right (hno (i - j) (by omega))
    have hsum_le : ∀ n : ℕ, (n : ENNReal) * μ A ≤ 1 := by
      intro n
      have hsub := measure_biUnion_range_eq_sum (μ := μ) (n := n)
        (fun i _ => hA_meas i) (fun i _ j _ hij => hdisj i j hij)
      simp_rw [hA_mu] at hsub
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsub
      rw [← hsub, ← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ _)
    have hposR : 0 < (μ A).toReal := ENNReal.toReal_pos hApos.ne' (measure_ne_top μ A)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (μ A).toReal)
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top (hsum_le n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hle
    have := (div_lt_iff₀ hposR).mp hn
    linarith
  classical
  let p : ℕ := Nat.find hex_ret
  have hp_spec : 1 ≤ p ∧ μ (A \ A_of p) = 0 := Nat.find_spec hex_ret
  have hp_min : ∀ j : ℕ, 1 ≤ j → j < p → μ (A \ A_of j) ≠ 0 := fun j hj1 hjp h0 =>
    Nat.find_min hex_ret hjp ⟨hj1, h0⟩
  have hdiff_sym : ∀ j : ℕ, μ (A \ A_of j) = 0 → μ (A_of j \ A) = 0 := by
    intro j h0
    have h1 : μ (A ∩ A_of j) = μ A := by
      have := measure_inter_add_sdiff (μ := μ) A (hA_meas j)
      rwa [h0, add_zero] at this
    have h2 := measure_inter_add_sdiff (μ := μ) (A_of j) hAm
    rw [Set.inter_comm, h1, hA_mu j] at h2
    exact ennreal_eq_zero_of_add_eq (measure_ne_top μ A) h2
  have hp_ae : A_of p =ᵐ[μ] A := ae_eq_set_of_diff_null (hdiff_sym p hp_spec.2) hp_spec.2
  have hp_ge2 : 2 ≤ p := by
    by_contra hlt
    have hp1 : p = 1 := by omega
    rw [hp1] at hp_ae
    have hA1 : mulBy v ⁻¹' A =ᵐ[μ] A := by simpa [A_of] using hp_ae
    obtain ⟨E, hEm, hEv, hEA, hEeq⟩ := strictify_inv_mp hv A hAm hA1
    have hEu : mulBy u ⁻¹' E = E := by
      rw [hEeq]; simp_rw [mulBy_iterate]
      ext x; simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion]
      refine forall_congr' fun N => exists_congr fun n => ?_
      change mulBy (v ^ (N + n)) (mulBy u x) ∈ A ↔ mulBy (v ^ (N + n)) x ∈ A
      rw [mulBy_comm (v ^ (N + n)) u x, ← Set.mem_preimage, hAu]
    rcases hjoint E hEm hEu hEv with h0 | h1
    · exact hApos.ne' (by rwa [← measure_congr hEA])
    · have hAc0 : μ Aᶜ = 0 := by rwa [← measure_congr hEA.compl]
      have hsum : μ A + μ Aᶜ = 1 := by rw [measure_add_measure_compl hAm, measure_univ]
      rw [hAc0, add_zero] at hsum
      exact hA_lt1.ne hsum
  have hdisj : ∀ i < p, ∀ j < p, i ≠ j → μ (A_of i ∩ A_of j) = 0 := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [hA_inter i j hlt.le]
      exact (hAatom (A_of (j - i)) (hA_meas _) (hA_u _)).resolve_right
        (hp_min (j - i) (by omega) (by omega))
    · rw [Set.inter_comm, hA_inter j i hgt.le]
      exact (hAatom (A_of (i - j)) (hA_meas _) (hA_u _)).resolve_right
        (hp_min (i - j) (by omega) (by omega))
  let U : Set Circle1 := ⋃ j ∈ Finset.range p, A_of j
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ => hA_meas j
  have hUu : mulBy u ⁻¹' U = U := by
    ext x; simp only [U, Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact exists_congr fun j => and_congr_right fun _ => by rw [← Set.mem_preimage, hA_u j]
  have hUv : mulBy v ⁻¹' U =ᵐ[μ] U := by
    have hstep : ∀ x : Circle1, x ∈ mulBy v ⁻¹' U ↔ ∃ j ∈ Finset.range p, x ∈ A_of (j + 1) := by
      intro x; simp only [U, A_of, Set.mem_preimage, Set.mem_iUnion, exists_prop]
      refine exists_congr fun j => and_congr_right fun _ => ?_
      change mulBy (v ^ j) (mulBy v x) ∈ A ↔ mulBy (v ^ (j + 1)) x ∈ A
      rw [show mulBy (v ^ j) (mulBy v x) = mulBy (v ^ (j + 1)) x by
        change (mulBy (v ^ j) ∘ mulBy v) x = _; rw [mulBy_comp, ← pow_succ]]
    have hsub1 : (mulBy v ⁻¹' U) \ U ⊆ A_of p \ A := by
      intro x ⟨h1, h2⟩
      obtain ⟨j, hj, hxj⟩ := (hstep x).mp h1
      rw [Finset.mem_range] at hj
      by_cases hjp : j + 1 < p
      · exact False.elim (h2 (Set.mem_iUnion₂.mpr ⟨j + 1, Finset.mem_range.mpr hjp, hxj⟩))
      · have heq : j + 1 = p := by omega
        rw [heq] at hxj
        refine ⟨hxj, fun hxA => h2 (Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩)⟩
        simpa [A_of, mulBy] using hxA
    have hsub2 : U \ (mulBy v ⁻¹' U) ⊆ A \ A_of p := by
      intro x ⟨h1, h2⟩
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp h1
      rw [Finset.mem_range] at hj
      by_cases hj0 : j = 0
      · subst hj0
        have hxA : x ∈ A := by simpa [A_of, mulBy] using hxj
        refine ⟨hxA, fun hxp => h2 ((hstep x).mpr ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩)⟩
        rwa [show p - 1 + 1 = p by omega]
      · exact False.elim (h2 ((hstep x).mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by
          rwa [show j - 1 + 1 = j by omega]⟩))
    exact ae_eq_set_of_diff_null
      (measure_mono_null hsub1 (diff_null_of_ae_eq_set hp_ae).1)
      (measure_mono_null hsub2 (diff_null_of_ae_eq_set hp_ae).2)
  have hUc0 : μ Uᶜ = 0 := by
    obtain ⟨E, hEm, hEv, hEU, hEeq⟩ := strictify_inv_mp hv U hUm hUv
    have hEu : mulBy u ⁻¹' E = E := by
      rw [hEeq]; simp_rw [mulBy_iterate]
      ext x; simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion]
      refine forall_congr' fun N => exists_congr fun n => ?_
      change mulBy (v ^ (N + n)) (mulBy u x) ∈ U ↔ mulBy (v ^ (N + n)) x ∈ U
      rw [mulBy_comm (v ^ (N + n)) u x, ← Set.mem_preimage, hUu]
    have hμE_pos : μ E ≠ 0 := by
      rw [measure_congr hEU]
      have hle : μ A ≤ μ U := measure_mono fun x hx =>
        Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), by simpa [A_of, mulBy] using hx⟩
      exact (lt_of_lt_of_le hApos hle).ne'
    have hEc0 := (hjoint E hEm hEu hEv).resolve_left hμE_pos
    rwa [← measure_congr hEU.compl]
  have hU_mu : μ U = (p : ENNReal) * μ A := by
    have h := measure_biUnion_range_eq_sum (μ := μ) (n := p)
      (fun i _ => hA_meas i) (fun i hi j hj hij => hdisj i hi j hj hij)
    simp_rw [hA_mu] at h
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  have hU1 : μ U = 1 := by
    have := measure_add_measure_compl (μ := μ) hUm
    rwa [hUc0, add_zero, measure_univ] at this
  have hp0 : (p : ENNReal) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hptop : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hμA_eq : μ A = (p : ENNReal)⁻¹ := by
    calc μ A = (p : ENNReal)⁻¹ * ((p : ENNReal) * μ A) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hptop, one_mul]
      _ = (p : ENNReal)⁻¹ := by rw [← hU_mu, hU1, mul_one]
  let ν : Measure Circle1 := (p : ENNReal) • μ.restrict A
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hμA_eq]
    exact ENNReal.mul_inv_cancel hp0 hptop⟩
  have hν_u : MeasurePreserving (mulBy u) ν ν := by
    refine ⟨hu.measurable, ?_⟩
    ext S hSm
    rw [Measure.map_apply hu.measurable hSm]
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm,
      Measure.restrict_apply (hSm.preimage hu.measurable)]
    congr 1
    rw [show mulBy u ⁻¹' S ∩ A = mulBy u ⁻¹' (S ∩ A) by rw [Set.preimage_inter, hAu]]
    exact hu.measure_preimage (hSm.inter hAm).nullMeasurableSet
  have hν_vp : MeasurePreserving (mulBy (v ^ p)) ν ν := by
    refine ⟨(mp_mulBy_pow hv p).measurable, ?_⟩
    ext S hSm
    rw [Measure.map_apply (mp_mulBy_pow hv p).measurable hSm]
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm,
      Measure.restrict_apply (hSm.preimage (mp_mulBy_pow hv p).measurable)]
    congr 1
    have hae : ((mulBy (v ^ p) ⁻¹' S) ∩ A : Set Circle1) =ᵐ[μ] (mulBy (v ^ p) ⁻¹' (S ∩ A) : Set Circle1) := by
      rw [Set.preimage_inter]
      exact ae_eq_set_inter_right (mulBy (v ^ p) ⁻¹' S) hp_ae.symm
    rw [measure_congr hae]
    exact (mp_mulBy_pow hv p).measure_preimage (hSm.inter hAm).nullMeasurableSet
  have hν_ergu : Ergodic (mulBy u) ν := by
    refine ⟨hν_u, ⟨fun C hCm hCu => ?_⟩⟩
    rcases hAatom C hCm hCu with h0 | h1
    · refine eventuallyConst_of_zero ?_
      simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hCm,
        Set.inter_comm C A, h0, mul_zero]
    · refine eventuallyConst_of_compl_zero ?_
      have hdiff : Cᶜ ∩ A = A \ C := by ext x; simp [and_comm]
      simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hCm.compl,
        hdiff, h1, mul_zero]
  have hν_map : ∀ j < p, Measure.map (mulBy (v ^ j)) ν =
      (p : ENNReal) • μ.restrict (A_of (negMod p j)) := by
    intro j _
    ext S hSm
    rw [Measure.map_apply (mp_mulBy_pow hv j).measurable hSm]
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm,
      Measure.restrict_apply (hSm.preimage (mp_mulBy_pow hv j).measurable)]
    congr 1
    have hpre_ae : mulBy (v ^ j) ⁻¹' A_of (negMod p j) =ᵐ[μ] A := by
      have heq : mulBy (v ^ j) ⁻¹' A_of (negMod p j) = A_of (negMod p j + j) := by
        ext x; simp only [A_of, Set.mem_preimage]
        change (mulBy (v ^ negMod p j) ∘ mulBy (v ^ j)) x ∈ A ↔ _
        rw [mulBy_comp, ← pow_add]
      rw [heq]
      by_cases hj0 : j = 0
      · subst hj0; simp only [negMod, Nat.sub_zero, Nat.mod_self, add_zero, A_of, pow_zero]
        rw [show mulBy 1 ⁻¹' A = A by ext x; simp [mulBy]]; rfl
      · rw [negMod_add_eq hj0 (by omega)]; exact hp_ae
    have hae : ((mulBy (v ^ j) ⁻¹' S) ∩ A : Set Circle1) =ᵐ[μ] (mulBy (v ^ j) ⁻¹' (S ∩ A_of (negMod p j)) : Set Circle1) := by
      rw [Set.preimage_inter]
      exact ae_eq_set_inter_right (mulBy (v ^ j) ⁻¹' S) hpre_ae.symm
    rw [measure_congr hae]
    exact (mp_mulBy_pow hv j).measure_preimage (hSm.inter (hA_meas (negMod p j))).nullMeasurableSet
  have hν_sing_maps : ∀ j₁ < p, ∀ j₂ < p, j₁ ≠ j₂ →
      Measure.map (mulBy (v ^ j₁)) ν ⟂ₘ Measure.map (mulBy (v ^ j₂)) ν := by
    intro j₁ h1 j₂ h2 hne
    rw [hν_map j₁ h1, hν_map j₂ h2]
    have hi_ne : negMod p j₁ ≠ negMod p j₂ := fun h => hne (negMod_inj (by omega) h1 h2 h)
    refine ⟨(A_of (negMod p j₁))ᶜ, (hA_meas _).compl, ?_, ?_⟩
    · simp [Measure.restrict_apply (hA_meas _).compl]
    · simp only [compl_compl, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hA_meas _)]
      rw [hdisj _ (negMod_lt (by omega) j₁) _ (negMod_lt (by omega) j₂) hi_ne, mul_zero]
  have hν_atom : ∀ x : Circle1, ν {x} = 0 := fun x => by
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
    rw [measure_mono_null Set.inter_subset_left (hatom x), mul_zero]
  have hν_sing : ν ⟂ₘ volume := by
    obtain ⟨S, hSm, hμS, hvolSc⟩ := hsing
    refine ⟨S, hSm, ?_, hvolSc⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm]
    rw [measure_mono_null Set.inter_subset_left hμS, mul_zero]
  have hμ_eq_sum : μ = ((p : ENNReal)⁻¹) • ∑ j ∈ Finset.range p, Measure.map (mulBy (v ^ j)) ν :=
    measure_eq_sum_cycle (by omega) (fun i _ => hA_meas i) hdisj hUc0 (fun j => v ^ j) hν_map
  have hν_nevp : ¬ Ergodic (mulBy (v ^ p)) ν := by
    intro herg
    obtain ⟨B, hBm, hBv, hBpos, hBlt⟩ := exists_strict_nontrivial_of_not_ergodic hv hnev
    have hBvp : mulBy (v ^ p) ⁻¹' B = B := preimage_mulBy_eq_of_inv hBv p
    have hcase : ν B = 0 ∨ ν Bᶜ = 0 := by
      rcases herg.ae_empty_or_univ hBm hBvp with h0 | h1
      · exact Or.inl (ae_eq_empty_iff_zero.mp h0)
      · exact Or.inr (ae_eq_univ_iff_compl_zero.mp h1)
    have hmap_eq : ∀ C : Set Circle1, MeasurableSet C → mulBy v ⁻¹' C = C → μ C = ν C := by
      intro C hCm hCv
      conv_lhs => rw [hμ_eq_sum]
      simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
      have hterm : ∀ j ∈ Finset.range p, (Measure.map (mulBy (v ^ j)) ν) C = ν C := by
        intro j _
        rw [Measure.map_apply (mp_mulBy_pow hv j).measurable hCm, preimage_mulBy_eq_of_inv hCv j]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel hp0 hptop, one_mul]
    rcases hcase with h0 | h1
    · exact hBpos.ne' (by rw [hmap_eq B hBm hBv, h0])
    · have hBc0 : μ Bᶜ = 0 := by rw [hmap_eq Bᶜ hBm.compl (by rw [Set.preimage_compl, hBv]), h1]
      have hsum : μ B + μ Bᶜ = 1 := by rw [measure_add_measure_compl hBm, measure_univ]
      rw [hBc0, add_zero] at hsum
      exact hBlt.ne hsum
  have hfour : ∀ m : ℤ, (∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂μ) =
      (1 / (p : ℂ)) * ∑ j ∈ Finset.range p,
        ∫ x : Circle1, fourier (T := (1 : ℝ)) (m * (v : ℤ) ^ j) x ∂ν := by
    intro m
    conv_lhs => rw [hμ_eq_sum]
    have hint_map : ∀ j : ℕ, Integrable (fourier (T := (1 : ℝ)) m) (Measure.map (mulBy (v ^ j)) ν) :=
      fun j => by
        have : IsProbabilityMeasure (Measure.map (mulBy (v ^ j)) ν) := ⟨by
          rw [Measure.map_apply (mp_mulBy_pow hv j).measurable MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩
        exact (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      integral_finsetSum_measure (fun j _ => hint_map j)]
    have hterm : ∀ j : ℕ,
        (∫ x : Circle1, fourier (T := (1 : ℝ)) m x ∂Measure.map (mulBy (v ^ j)) ν) =
          ∫ x : Circle1, fourier (T := (1 : ℝ)) (m * (v : ℤ) ^ j) x ∂ν := by
      intro j
      rw [integral_map (mp_mulBy_pow hv j).measurable.aemeasurable
        (fourier (T := (1 : ℝ)) m).continuous.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with x
      simp only [fourier_apply, mulBy, mul_smul, ← Nat.cast_pow, natCast_zsmul]
    simp_rw [hterm]
    rw [Complex.real_smul]
    push_cast; simp [one_div]
  exact ⟨p, hp_ge2, hdisj, hp_ae, hUc0, hν_prob, hν_u, hν_vp, hν_ergu, hν_nevp,
    hν_atom, hν_sing, hν_map, hν_sing_maps, hμ_eq_sum, hfour⟩

/-! ### Part 3: Atomless `σ`-algebra attains every value in `[0, 1]` -/

private lemma exists_inv_measure_eq {μ : Measure Circle1} [IsProbabilityMeasure μ]
    {T : Circle1 → Circle1} (hT : MeasurePreserving T μ μ)
    (hnoatom : ∀ A : Set Circle1, MeasurableSet A → T ⁻¹' A = A → 0 < μ A →
      ∃ C : Set Circle1, MeasurableSet C ∧ T ⁻¹' C = C ∧ C ⊆ A ∧ 0 < μ C ∧ μ C < μ A)
    (t : ENNReal) (ht : t ≤ 1) :
    ∃ A : Set Circle1, MeasurableSet A ∧ T ⁻¹' A = A ∧ μ A = t := by
  have hsmall : ∀ (A : Set Circle1), MeasurableSet A → T ⁻¹' A = A → 0 < μ A →
      ∀ δ : ℝ, 0 < δ → ∃ C : Set Circle1, MeasurableSet C ∧ T ⁻¹' C = C ∧ C ⊆ A ∧
        0 < μ C ∧ (μ C).toReal ≤ δ := by
    have hhalve : ∀ (A : Set Circle1), MeasurableSet A → T ⁻¹' A = A → 0 < μ A →
        ∃ C : Set Circle1, MeasurableSet C ∧ T ⁻¹' C = C ∧ C ⊆ A ∧
          0 < μ C ∧ 2 * μ C ≤ μ A := by
      intro A hAm hAT hApos
      obtain ⟨C, hCm, hCT, hCA, hCpos, hClt⟩ := hnoatom A hAm hAT hApos
      have hsum : μ C + μ (A \ C) = μ A := by
        rw [← measure_union disjoint_sdiff_self_right (hAm.diff hCm), Set.union_diff_cancel hCA]
      have hDpos : 0 < μ (A \ C) := by
        by_contra h0
        have : μ (A \ C) = 0 := le_antisymm (le_of_not_gt h0) bot_le
        rw [this, add_zero] at hsum
        exact hClt.ne hsum
      by_cases hle : μ C ≤ μ (A \ C)
      · refine ⟨C, hCm, hCT, hCA, hCpos, ?_⟩
        rw [two_mul, ← hsum]; gcongr
      · refine ⟨A \ C, hAm.diff hCm, by rw [Set.preimage_diff, hAT, hCT], Set.diff_subset, hDpos, ?_⟩
        calc 2 * μ (A \ C) = μ (A \ C) + μ (A \ C) := two_mul _
          _ ≤ μ (A \ C) + μ C := add_le_add le_rfl (le_of_not_ge hle)
          _ = μ A := by rw [add_comm, hsum]
    have hpow : ∀ n : ℕ, ∀ (A : Set Circle1), MeasurableSet A → T ⁻¹' A = A → 0 < μ A →
        ∃ C : Set Circle1, MeasurableSet C ∧ T ⁻¹' C = C ∧ C ⊆ A ∧
          0 < μ C ∧ (μ C).toReal ≤ (μ A).toReal / (2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => intro A hAm hAT hApos; exact ⟨A, hAm, hAT, Subset.rfl, hApos, by simp⟩
      | succ n ih =>
        intro A hAm hAT hApos
        obtain ⟨B, hBm, hBT, hBA, hBpos, hB2⟩ := hhalve A hAm hAT hApos
        obtain ⟨C, hCm, hCT, hCB, hCpos, hCbd⟩ := ih B hBm hBT hBpos
        refine ⟨C, hCm, hCT, hCB.trans hBA, hCpos, ?_⟩
        have hBreal : 2 * (μ B).toReal ≤ (μ A).toReal := by
          have := ENNReal.toReal_mono (measure_ne_top μ A) hB2
          simpa [ENNReal.toReal_mul] using this
        calc (μ C).toReal ≤ (μ B).toReal / (2 : ℝ) ^ n := hCbd
          _ ≤ ((μ A).toReal / 2) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (μ A).toReal / (2 : ℝ) ^ (n + 1) := by rw [pow_succ', div_div]
    intro A hAm hAT hApos δ hδ
    have hAr : (μ A).toReal ≤ 1 := by
      have h1 : μ A ≤ 1 := by rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ A)
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨C, hCm, hCT, hCA, hCpos, hCbd⟩ := hpow n A hAm hAT hApos
    refine ⟨C, hCm, hCT, hCA, hCpos, ?_⟩
    calc (μ C).toReal ≤ (μ A).toReal / (2 : ℝ) ^ n := hCbd
      _ ≤ 1 / (2 : ℝ) ^ n := div_le_div_of_nonneg_right hAr (by positivity)
      _ = (1 / 2 : ℝ) ^ n := by rw [one_div_pow]
      _ ≤ δ := hn.le
  let P (S : Set Circle1) (rem : ENNReal) (B : Set Circle1) : Prop :=
    MeasurableSet B ∧ T ⁻¹' B = B ∧ B ⊆ Sᶜ ∧ μ B ≤ rem
  let sOf (S : Set Circle1) (rem : ENNReal) : ℝ :=
    sSup {r : ℝ | ∃ B : Set Circle1, P S rem B ∧ (μ B).toReal = r}
  have hs_bdd : ∀ S rem, BddAbove {r : ℝ | ∃ B : Set Circle1, P S rem B ∧ (μ B).toReal = r} := by
    intro S rem; refine ⟨1, ?_⟩
    rintro r ⟨B, _, rfl⟩
    have h1 : μ B ≤ 1 := by rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ B)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hstep_ex : ∀ (S : Set Circle1), MeasurableSet S → T ⁻¹' S = S → μ S ≤ t →
      ∃ B : Set Circle1, P S (t - μ S) B ∧ sOf S (t - μ S) / 2 ≤ (μ B).toReal := by
    intro S _ _ _
    have h0mem : (0 : ℝ) ∈ {r : ℝ | ∃ B : Set Circle1, P S (t - μ S) B ∧ (μ B).toReal = r} :=
      ⟨∅, ⟨MeasurableSet.empty, Set.preimage_empty, Set.empty_subset _, by simp⟩, by simp⟩
    have hnn : 0 ≤ sOf S (t - μ S) := le_csSup (hs_bdd S (t - μ S)) h0mem
    by_cases hz : sOf S (t - μ S) = 0
    · exact ⟨∅, ⟨MeasurableSet.empty, Set.preimage_empty, Set.empty_subset _, by simp⟩, by simp [hz]⟩
    · have hpos : 0 < sOf S (t - μ S) := lt_of_le_of_ne hnn (Ne.symm hz)
      obtain ⟨r, ⟨B, hPB, rfl⟩, hr⟩ := exists_lt_of_lt_csSup ⟨0, h0mem⟩ (by linarith : sOf S (t - μ S) / 2 < sOf S (t - μ S))
      exact ⟨B, hPB, hr.le⟩
  classical
  let Bpick (S : Set Circle1) : Set Circle1 :=
    if h : MeasurableSet S ∧ T ⁻¹' S = S ∧ μ S ≤ t then
      Classical.choose (hstep_ex S h.1 h.2.1 h.2.2)
    else ∅
  let seq : ℕ → Set Circle1 := Nat.rec ∅ (fun _ S => S ∪ Bpick S)
  let Bseq : ℕ → Set Circle1 := fun n => Bpick (seq n)
  have hinv : ∀ n : ℕ, MeasurableSet (seq n) ∧ T ⁻¹' (seq n) = seq n ∧ μ (seq n) ≤ t := by
    intro n; induction n with
    | zero => exact ⟨MeasurableSet.empty, Set.preimage_empty, by change μ ∅ ≤ t; rw [measure_empty]; exact bot_le⟩
    | succ n ih =>
      have hBeq : Bseq n = Classical.choose (hstep_ex (seq n) ih.1 ih.2.1 ih.2.2) := dif_pos ih
      have hB : P (seq n) (t - μ (seq n)) (Bseq n) ∧
          sOf (seq n) (t - μ (seq n)) / 2 ≤ (μ (Bseq n)).toReal := by
        rw [hBeq]; exact Classical.choose_spec (hstep_ex (seq n) ih.1 ih.2.1 ih.2.2)
      change MeasurableSet (seq n ∪ Bseq n) ∧ T ⁻¹' (seq n ∪ Bseq n) = seq n ∪ Bseq n ∧ μ (seq n ∪ Bseq n) ≤ t
      refine ⟨ih.1.union hB.1.1, by rw [Set.preimage_union, ih.2.1, hB.1.2.1], ?_⟩
      rw [measure_union (Set.disjoint_left.mpr fun x h1 h2 => hB.1.2.2.1 h2 h1) hB.1.1]
      calc μ (seq n) + μ (Bseq n) ≤ μ (seq n) + (t - μ (seq n)) := add_le_add le_rfl hB.1.2.2.2
        _ = t := add_tsub_cancel_of_le ih.2.2
  have hBprop : ∀ n : ℕ, P (seq n) (t - μ (seq n)) (Bseq n) ∧
      sOf (seq n) (t - μ (seq n)) / 2 ≤ (μ (Bseq n)).toReal := fun n => by
    have ih := hinv n
    have hBeq : Bseq n = Classical.choose (hstep_ex (seq n) ih.1 ih.2.1 ih.2.2) := dif_pos ih
    rw [hBeq]; exact Classical.choose_spec (hstep_ex (seq n) ih.1 ih.2.1 ih.2.2)
  have hmono : Monotone seq := monotone_nat_of_le_succ fun n => Set.subset_union_left
  let A : Set Circle1 := ⋃ n : ℕ, seq n
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun n => (hinv n).1
  have hAT : T ⁻¹' A = A := by
    ext x; simp only [A, Set.mem_preimage, Set.mem_iUnion]
    exact exists_congr fun n => by rw [← Set.mem_preimage, (hinv n).2.1]
  have hAle : μ A ≤ t := by
    rw [hmono.measure_iUnion]
    exact iSup_le fun n => (hinv n).2.2
  refine ⟨A, hAm, hAT, le_antisymm hAle ?_⟩
  by_contra hlt
  have hlt' : μ A < t := lt_of_not_ge hlt
  have ht_ne_top : t ≠ ⊤ := (lt_of_le_of_lt ht ENNReal.one_lt_top).ne
  have hrem_real : 0 < (t - μ A).toReal :=
    ENNReal.toReal_pos (tsub_pos_of_lt hlt').ne' (ne_top_of_le_ne_top ht_ne_top tsub_le_self)
  have hAc_pos : 0 < μ Aᶜ := by
    have hsum : μ A + μ Aᶜ = 1 := by rw [measure_add_measure_compl hAm, measure_univ]
    by_contra h0
    have : μ Aᶜ = 0 := le_antisymm (le_of_not_gt h0) bot_le
    rw [this, add_zero] at hsum
    exact (lt_of_lt_of_le hlt' ht).ne hsum
  obtain ⟨C, hCm, hCT, hCAc, hCpos, hCbd⟩ := hsmall Aᶜ hAm.compl (by rw [Set.preimage_compl, hAT]) hAc_pos
    (t - μ A).toReal hrem_real
  have hC_le_rem : μ C ≤ t - μ A :=
    (ENNReal.toReal_le_toReal (measure_ne_top μ C) (ne_top_of_le_ne_top ht_ne_top tsub_le_self)).mp hCbd
  have hC_lb_B : ∀ n : ℕ, (μ C).toReal / 2 ≤ (μ (Bseq n)).toReal := by
    intro n
    have hCsub : C ⊆ (seq n)ᶜ := hCAc.trans (Set.compl_subset_compl.mpr (Set.subset_iUnion seq n))
    have hCle : μ C ≤ t - μ (seq n) :=
      hC_le_rem.trans (tsub_le_tsub_left (measure_mono (Set.subset_iUnion seq n)) t)
    have hsup : (μ C).toReal ≤ sOf (seq n) (t - μ (seq n)) :=
      le_csSup (hs_bdd _ _) ⟨C, ⟨hCm, hCT, hCsub, hCle⟩, rfl⟩
    linarith [(hBprop n).2]
  have hBdisj : Pairwise fun i j : ℕ => Disjoint (Bseq i) (Bseq j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x h1 h2 =>
        (hBprop j).1.2.2.1 h2 (hmono (Nat.succ_le_of_lt hlt) (Or.inr h1))
    · exact (Set.disjoint_left.mpr fun x h1 h2 =>
        (hBprop i).1.2.2.1 h2 (hmono (Nat.succ_le_of_lt hgt) (Or.inr h1))).symm
  have hsum_le : ∀ n : ℕ, (n : ℝ) * ((μ C).toReal / 2) ≤ 1 := by
    intro n
    have h1 : ∑ i ∈ Finset.range n, μ (Bseq i) ≤ 1 := by
      rw [← measure_biUnion_finset (fun i _ j _ h => hBdisj h) (fun i _ => (hBprop i).1.1),
        ← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ _)
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rw [ENNReal.toReal_sum (fun i _ => measure_ne_top μ _), ENNReal.toReal_one] at h2
    calc (n : ℝ) * ((μ C).toReal / 2) = ∑ _i ∈ Finset.range n, (μ C).toReal / 2 := by simp
      _ ≤ ∑ i ∈ Finset.range n, (μ (Bseq i)).toReal := Finset.sum_le_sum fun i _ => hC_lb_B i
      _ ≤ 1 := h2
  have hCreal_pos : 0 < (μ C).toReal := ENNReal.toReal_pos hCpos.ne' (measure_ne_top μ C)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((μ C).toReal / 2))
  have := (div_lt_iff₀ (by linarith : 0 < (μ C).toReal / 2)).mp hn
  linarith [hsum_le n]

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_wp_furstenberg_R3_H2_R1.H3 := by
  intro h1 h2 h3 μ hprob h₂ h₃ hjoint hne2 hne3 hatom hsing k hkpos hk2 hk3 _ ε hε L hL
  have : IsProbabilityMeasure μ := hprob
  let f : ℕ → ℂ := fun d =>
    ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ
  by_cases hces : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, max 0 (f d).re
  · let HasAtom (u : ℕ) : Prop :=
      ∃ A : Set Circle1, MeasurableSet A ∧ mulBy u ⁻¹' A = A ∧ 0 < μ A ∧
        ∀ C : Set Circle1, MeasurableSet C → mulBy u ⁻¹' C = C →
          μ (A ∩ C) = 0 ∨ μ (A \ C) = 0
    have hnoatom_of_not : ∀ u : ℕ, MeasurePreserving (mulBy u) μ μ → ¬ HasAtom u →
        ∀ t : ENNReal, t ≤ 1 → ∃ A : Set Circle1, MeasurableSet A ∧ mulBy u ⁻¹' A = A ∧ μ A = t := by
      intro u hu_mp hno t ht
      refine exists_inv_measure_eq hu_mp (fun A hAm hAu hApos => ?_) t ht
      by_contra h
      push Not at h
      refine hno ⟨A, hAm, hAu, hApos, fun C hCm hCu => ?_⟩
      by_cases h0 : μ (A ∩ C) = 0
      · exact Or.inl h0
      · right
        have hge := h (A ∩ C) (hAm.inter hCm) (by rw [Set.preimage_inter, hAu, hCu])
          Set.inter_subset_left (pos_iff_ne_zero.mpr h0)
        have hsum : μ (A ∩ C) + μ (A \ C) = μ A := measure_inter_add_diff A hCm
        have heq : μ (A ∩ C) = μ A := le_antisymm (measure_mono Set.inter_subset_left) hge
        rw [heq] at hsum
        exact ennreal_eq_zero_of_add_eq (measure_ne_top μ A) hsum
    by_cases ha2 : HasAtom 2
    · obtain ⟨A, hAm, hAu, hApos, hAatom⟩ := ha2
      obtain ⟨p, hp2, hAdisj, hp_ae, hUc0, hν_prob, hν_u, hν_vp, hν_ergu, hν_nevp,
        hν_atom, hν_sing, _, hν_sing_maps, hμ_eq_ν, hfour2⟩ :=
        atom_cyclic_decomp h₂ h₃ hjoint hne2 hne3 hatom hsing A hAm hAu hApos hAatom
      by_cases ha3 : HasAtom 3
      · obtain ⟨B, hBm, hBv, hBpos, hBatom⟩ := ha3
        obtain ⟨q, hq2, hBdisj, hq_ae, hVc0, _⟩ :=
          atom_cyclic_decomp h₃ h₂ (fun S hS h3s h2s => hjoint S hS h2s h3s) hne3 hne2 hatom hsing B hBm hBv hBpos hBatom
        let Cij : ℕ → ℕ → Set Circle1 := fun i j => (mulBy (2 ^ i) ⁻¹' B) ∩ (mulBy (3 ^ j) ⁻¹' A)
        have hC_meas : ∀ i j, MeasurableSet (Cij i j) := fun i j =>
          (hBm.preimage (mp_mulBy_pow h₂ i).measurable).inter (hAm.preimage (mp_mulBy_pow h₃ j).measurable)
        have hC_mu : ∀ i j, μ (Cij i j) = μ (A ∩ B) := by
          intro i j
          have heq : Cij i j = mulBy (2 ^ i * 3 ^ j) ⁻¹' (A ∩ B) := by
            ext x; simp only [Cij, Set.mem_inter_iff, Set.mem_preimage]
            have h1 : mulBy (2 ^ i * 3 ^ j) x ∈ A ↔ mulBy (3 ^ j) x ∈ A := by
              rw [show mulBy (2 ^ i * 3 ^ j) x = mulBy (2 ^ i) (mulBy (3 ^ j) x) by
                change _ = (mulBy (2 ^ i) ∘ mulBy (3 ^ j)) x; rw [mulBy_comp],
                ← Set.mem_preimage, preimage_mulBy_eq_of_inv hAu i]
            have h2 : mulBy (2 ^ i * 3 ^ j) x ∈ B ↔ mulBy (2 ^ i) x ∈ B := by
              rw [show mulBy (2 ^ i * 3 ^ j) x = mulBy (3 ^ j) (mulBy (2 ^ i) x) by
                change _ = (mulBy (3 ^ j) ∘ mulBy (2 ^ i)) x; rw [mulBy_comp, mul_comm],
                ← Set.mem_preimage, preimage_mulBy_eq_of_inv hBv j]
            tauto
          rw [heq]
          exact (mp_mulBy_mul (mp_mulBy_pow h₂ i) (mp_mulBy_pow h₃ j)).measure_preimage
            (hAm.inter hBm).nullMeasurableSet
        have hC_disj : ∀ i₁ < q, ∀ j₁ < p, ∀ i₂ < q, ∀ j₂ < p, (i₁, j₁) ≠ (i₂, j₂) →
            μ (Cij i₁ j₁ ∩ Cij i₂ j₂) = 0 := by
          intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hne
          by_cases hi : i₁ = i₂
          · have hj : j₁ ≠ j₂ := fun h => hne (Prod.ext hi h)
            exact measure_mono_null (show Cij i₁ j₁ ∩ Cij i₂ j₂ ⊆ mulBy (3 ^ j₁) ⁻¹' A ∩ mulBy (3 ^ j₂) ⁻¹' A from
              fun _ hx => ⟨hx.1.2, hx.2.2⟩) (hAdisj j₁ hj₁ j₂ hj₂ hj)
          · exact measure_mono_null (show Cij i₁ j₁ ∩ Cij i₂ j₂ ⊆ mulBy (2 ^ i₁) ⁻¹' B ∩ mulBy (2 ^ i₂) ⁻¹' B from
              fun _ hx => ⟨hx.1.1, hx.2.1⟩) (hBdisj i₁ hi₁ i₂ hi₂ hi)
        let W : Set Circle1 := ⋃ i ∈ Finset.range q, ⋃ j ∈ Finset.range p, Cij i j
        have hWm : MeasurableSet W := Finset.measurableSet_biUnion _ fun i _ =>
          Finset.measurableSet_biUnion _ fun j _ => hC_meas i j
        have hWc0 : μ Wᶜ = 0 := by
          have hsub : Wᶜ ⊆ (⋃ i ∈ Finset.range q, mulBy (2 ^ i) ⁻¹' B)ᶜ ∪
              (⋃ j ∈ Finset.range p, mulBy (3 ^ j) ⁻¹' A)ᶜ := by
            intro x hx
            by_contra h
            simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at h
            obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp h.1
            obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp h.2
            exact hx (Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr ⟨j, hj, hxi, hxj⟩⟩)
          exact measure_mono_null hsub (measure_union_null hVc0 hUc0)
        have hW_mu : μ W = ((p * q : ℕ) : ENNReal) * μ (A ∩ B) := by
          have hinner : ∀ i < q, μ (⋃ j ∈ Finset.range p, Cij i j) = (p : ENNReal) * μ (A ∩ B) := by
            intro i hi
            have h := measure_biUnion_range_eq_sum (μ := μ) (n := p)
              (fun j _ => hC_meas i j)
              (fun j₁ h1 j₂ h2 hne => hC_disj i hi j₁ h1 i hi j₂ h2 (fun he => hne (congrArg Prod.snd he)))
            simp_rw [hC_mu] at h
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
            exact h
          have houter := measure_biUnion_range_eq_sum (μ := μ) (n := q)
            (f := fun i => ⋃ j ∈ Finset.range p, Cij i j)
            (fun i _ => Finset.measurableSet_biUnion (Finset.range p) fun j _ => hC_meas i j)
            (fun i₁ h1 i₂ h2 hne => by
              rw [Set.iUnion₂_inter]
              refine measure_biUnion_range_null fun j₁ hj₁ => ?_
              rw [Set.inter_iUnion₂]
              exact measure_biUnion_range_null fun j₂ hj₂ =>
                hC_disj i₁ h1 j₁ hj₁ i₂ h2 j₂ hj₂ (fun he => hne (congrArg Prod.fst he)))
          rw [houter, Finset.sum_congr rfl (fun i hi => hinner i (Finset.mem_range.mp hi)),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_mul, mul_comm (p : ENNReal) (q : ENNReal), mul_assoc]
        have hW1 : μ W = 1 := by
          have := measure_add_measure_compl (μ := μ) hWm
          rwa [hWc0, add_zero, measure_univ] at this
        have hpq0 : ((p * q : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast (show p * q ≠ 0 by positivity)
        have hpqtop : ((p * q : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top (p * q)
        let ρ : Measure Circle1 := ((p * q : ℕ) : ENNReal) • μ.restrict (A ∩ B)
        have hρ_prob : IsProbabilityMeasure ρ := ⟨by
          simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
          rw [← hW_mu, hW1]⟩
        have hρ_2q : MeasurePreserving (mulBy (2 ^ q)) ρ ρ := by
          refine ⟨(mp_mulBy_pow h₂ q).measurable, ?_⟩
          ext S hSm
          rw [Measure.map_apply (mp_mulBy_pow h₂ q).measurable hSm]
          simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm,
            Measure.restrict_apply (hSm.preimage (mp_mulBy_pow h₂ q).measurable)]
          congr 1
          have hae : (mulBy (2 ^ q) ⁻¹' S ∩ (A ∩ B) : Set Circle1) =ᵐ[μ] (mulBy (2 ^ q) ⁻¹' (S ∩ (A ∩ B)) : Set Circle1) := by
            rw [Set.preimage_inter, Set.preimage_inter, preimage_mulBy_eq_of_inv hAu q]
            exact ae_eq_set_inter_right (mulBy (2 ^ q) ⁻¹' S) (ae_eq_set_inter_right A hq_ae.symm)
          rw [measure_congr hae]
          exact (mp_mulBy_pow h₂ q).measure_preimage (hSm.inter (hAm.inter hBm)).nullMeasurableSet
        have hρ_3p : MeasurePreserving (mulBy (3 ^ p)) ρ ρ := by
          refine ⟨(mp_mulBy_pow h₃ p).measurable, ?_⟩
          ext S hSm
          rw [Measure.map_apply (mp_mulBy_pow h₃ p).measurable hSm]
          simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm,
            Measure.restrict_apply (hSm.preimage (mp_mulBy_pow h₃ p).measurable)]
          congr 1
          have hae : (mulBy (3 ^ p) ⁻¹' S ∩ (A ∩ B) : Set Circle1) =ᵐ[μ] (mulBy (3 ^ p) ⁻¹' (S ∩ (A ∩ B)) : Set Circle1) := by
            rw [Set.preimage_inter, Set.preimage_inter, preimage_mulBy_eq_of_inv hBv p]
            exact ae_eq_set_inter_right (mulBy (3 ^ p) ⁻¹' S)
              (ae_eq_set_inter hp_ae.symm (EventuallyEq.rfl : B =ᵐ[μ] B))
          rw [measure_congr hae]
          exact (mp_mulBy_pow h₃ p).measure_preimage (hSm.inter (hAm.inter hBm)).nullMeasurableSet
        have hρ_erg2q : Ergodic (mulBy (2 ^ q)) ρ := by
          refine ⟨hρ_2q, ⟨fun D hDm hD2q => ?_⟩⟩
          let E0 : Set Circle1 := ⋃ i ∈ Finset.range q, mulBy (2 ^ i) ⁻¹' (A ∩ B ∩ D)
          have hE0m : MeasurableSet E0 := Finset.measurableSet_biUnion _ fun i _ =>
            ((hAm.inter hBm).inter hDm).preimage (mp_mulBy_pow h₂ i).measurable
          have hE0_2 : mulBy 2 ⁻¹' E0 =ᵐ[μ] E0 := by
            have hstep : ∀ x, x ∈ mulBy 2 ⁻¹' E0 ↔ ∃ i ∈ Finset.range q, x ∈ mulBy (2 ^ (i + 1)) ⁻¹' (A ∩ B ∩ D) := by
              intro x; simp only [E0, Set.mem_preimage, Set.mem_iUnion, exists_prop]
              refine exists_congr fun i => and_congr_right fun _ => ?_
              change mulBy (2 ^ i) (mulBy 2 x) ∈ A ∩ B ∩ D ↔ mulBy (2 ^ (i + 1)) x ∈ A ∩ B ∩ D
              rw [show mulBy (2 ^ i) (mulBy 2 x) = mulBy (2 ^ (i + 1)) x by
                change (mulBy (2 ^ i) ∘ mulBy 2) x = _; rw [mulBy_comp, ← pow_succ]]
            have hsub1 : (mulBy 2 ⁻¹' E0) \ E0 ⊆ mulBy (2 ^ q) ⁻¹' B \ B := by
              intro x ⟨h1, h2⟩
              obtain ⟨i, hi, hxi⟩ := (hstep x).mp h1
              rw [Finset.mem_range] at hi
              by_cases hiq : i + 1 < q
              · exact False.elim (h2 (Set.mem_iUnion₂.mpr ⟨i + 1, Finset.mem_range.mpr hiq, hxi⟩))
              · rw [show i + 1 = q by omega] at hxi
                refine ⟨hxi.1.2, fun hxB => h2 (Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩)⟩
                have hxA : x ∈ A := by
                  have := hxi.1.1; rw [← Set.mem_preimage, preimage_mulBy_eq_of_inv hAu q] at this; exact this
                have hxD : x ∈ D := by
                  have := hxi.2; rw [← Set.mem_preimage, hD2q] at this; exact this
                simpa [mulBy] using ⟨⟨hxA, hxB⟩, hxD⟩
            have hsub2 : E0 \ (mulBy 2 ⁻¹' E0) ⊆ B \ mulBy (2 ^ q) ⁻¹' B := by
              intro x ⟨h1, h2⟩
              obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp h1
              rw [Finset.mem_range] at hi
              by_cases hi0 : i = 0
              · subst hi0; simp only [pow_zero, Set.mem_preimage] at hxi
                have hxAB : x ∈ A ∩ B := by simpa [mulBy] using hxi.1
                have hxD : x ∈ D := by simpa [mulBy] using hxi.2
                refine ⟨hxAB.2, fun hxqB => h2 ((hstep x).mpr ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩)⟩
                rw [show q - 1 + 1 = q by omega]
                refine ⟨⟨?_, hxqB⟩, ?_⟩
                · rw [← Set.mem_preimage, preimage_mulBy_eq_of_inv hAu q]; exact hxAB.1
                · rw [← Set.mem_preimage, hD2q]; exact hxD
              · exact False.elim (h2 ((hstep x).mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by
                  rwa [show i - 1 + 1 = i by omega]⟩))
            exact ae_eq_set_of_diff_null
              (measure_mono_null hsub1 (diff_null_of_ae_eq_set hq_ae).1)
              (measure_mono_null hsub2 (diff_null_of_ae_eq_set hq_ae).2)
          obtain ⟨E, hEm, hE2, hEE0, _⟩ := strictify_inv_mp h₂ E0 hE0m hE0_2
          rcases hAatom E hEm hE2 with h0 | h1
          · have hsub : D ∩ (A ∩ B) ⊆ A ∩ E0 := fun x ⟨hxD, hxA, hxB⟩ =>
              ⟨hxA, Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega),
                by simpa [mulBy] using ⟨⟨hxA, hxB⟩, hxD⟩⟩⟩
            have hAE0 : μ (A ∩ E0) = 0 := by rwa [← measure_congr (ae_eq_set_inter_right A hEE0)]
            refine eventuallyConst_of_zero ?_
            simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hDm]
            rw [measure_mono_null hsub hAE0, mul_zero]
          · have hAE0 : μ (A \ E0) = 0 := (measure_congr (ae_eq_set_diff_right A hEE0)).symm.trans h1
            have hsub : Dᶜ ∩ (A ∩ B) ⊆ (A \ E0) ∪ ⋃ i ∈ Finset.range q, if i = 0 then ∅ else B ∩ mulBy (2 ^ i) ⁻¹' B := by
              intro x ⟨hxD, hxA, hxB⟩
              by_cases hxE : x ∈ E0
              · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hxE
                by_cases hi0 : i = 0
                · subst hi0; simp only [pow_zero, Set.mem_preimage] at hxi
                  exact False.elim (hxD (by simpa [mulBy] using hxi.2))
                · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, by simp [hi0, hxB, hxi.1.2]⟩)
              · exact Or.inl ⟨hxA, hxE⟩
            have hnull_u : μ (⋃ i ∈ Finset.range q, if i = 0 then ∅ else B ∩ mulBy (2 ^ i) ⁻¹' B) = 0 :=
              measure_biUnion_range_null fun i hi => by
                by_cases hi0 : i = 0
                · simp [hi0]
                · simp only [hi0, ↓reduceIte]
                  have h := hBdisj 0 (by omega) i hi (Ne.symm hi0)
                  simpa only [pow_zero, show mulBy 1 ⁻¹' B = B by ext x; simp [mulBy]] using h
            refine eventuallyConst_of_compl_zero ?_
            simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hDm.compl]
            rw [measure_mono_null hsub (measure_union_null hAE0 hnull_u), mul_zero]
        have hρ_erg3p : Ergodic (mulBy (3 ^ p)) ρ := by
          refine ⟨hρ_3p, ⟨fun D hDm hD3p => ?_⟩⟩
          let E0 : Set Circle1 := ⋃ j ∈ Finset.range p, mulBy (3 ^ j) ⁻¹' (A ∩ B ∩ D)
          have hE0m : MeasurableSet E0 := Finset.measurableSet_biUnion _ fun j _ =>
            ((hAm.inter hBm).inter hDm).preimage (mp_mulBy_pow h₃ j).measurable
          have hE0_3 : mulBy 3 ⁻¹' E0 =ᵐ[μ] E0 := by
            have hstep : ∀ x, x ∈ mulBy 3 ⁻¹' E0 ↔ ∃ j ∈ Finset.range p, x ∈ mulBy (3 ^ (j + 1)) ⁻¹' (A ∩ B ∩ D) := by
              intro x; simp only [E0, Set.mem_preimage, Set.mem_iUnion, exists_prop]
              refine exists_congr fun j => and_congr_right fun _ => ?_
              change mulBy (3 ^ j) (mulBy 3 x) ∈ A ∩ B ∩ D ↔ mulBy (3 ^ (j + 1)) x ∈ A ∩ B ∩ D
              rw [show mulBy (3 ^ j) (mulBy 3 x) = mulBy (3 ^ (j + 1)) x by
                change (mulBy (3 ^ j) ∘ mulBy 3) x = _; rw [mulBy_comp, ← pow_succ]]
            have hsub1 : (mulBy 3 ⁻¹' E0) \ E0 ⊆ mulBy (3 ^ p) ⁻¹' A \ A := by
              intro x ⟨h1, h2⟩
              obtain ⟨j, hj, hxj⟩ := (hstep x).mp h1
              rw [Finset.mem_range] at hj
              by_cases hjp : j + 1 < p
              · exact False.elim (h2 (Set.mem_iUnion₂.mpr ⟨j + 1, Finset.mem_range.mpr hjp, hxj⟩))
              · rw [show j + 1 = p by omega] at hxj
                refine ⟨hxj.1.1, fun hxA => h2 (Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩)⟩
                have hxB : x ∈ B := by
                  have := hxj.1.2; rw [← Set.mem_preimage, preimage_mulBy_eq_of_inv hBv p] at this; exact this
                have hxD : x ∈ D := by
                  have := hxj.2; rw [← Set.mem_preimage, hD3p] at this; exact this
                simpa [mulBy] using ⟨⟨hxA, hxB⟩, hxD⟩
            have hsub2 : E0 \ (mulBy 3 ⁻¹' E0) ⊆ A \ mulBy (3 ^ p) ⁻¹' A := by
              intro x ⟨h1, h2⟩
              obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp h1
              rw [Finset.mem_range] at hj
              by_cases hj0 : j = 0
              · subst hj0; simp only [pow_zero, Set.mem_preimage] at hxj
                have hxAB : x ∈ A ∩ B := by simpa [mulBy] using hxj.1
                have hxD : x ∈ D := by simpa [mulBy] using hxj.2
                refine ⟨hxAB.1, fun hxpA => h2 ((hstep x).mpr ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩)⟩
                rw [show p - 1 + 1 = p by omega]
                refine ⟨⟨hxpA, ?_⟩, ?_⟩
                · rw [← Set.mem_preimage, preimage_mulBy_eq_of_inv hBv p]; exact hxAB.2
                · rw [← Set.mem_preimage, hD3p]; exact hxD
              · exact False.elim (h2 ((hstep x).mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by
                  rwa [show j - 1 + 1 = j by omega]⟩))
            exact ae_eq_set_of_diff_null
              (measure_mono_null hsub1 (diff_null_of_ae_eq_set hp_ae).1)
              (measure_mono_null hsub2 (diff_null_of_ae_eq_set hp_ae).2)
          obtain ⟨E, hEm, hE3, hEE0, _⟩ := strictify_inv_mp h₃ E0 hE0m hE0_3
          rcases hBatom E hEm hE3 with h0 | h1
          · have hsub : D ∩ (A ∩ B) ⊆ B ∩ E0 := fun x ⟨hxD, hxA, hxB⟩ =>
              ⟨hxB, Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega),
                by simpa [mulBy] using ⟨⟨hxA, hxB⟩, hxD⟩⟩⟩
            have hBE0 : μ (B ∩ E0) = 0 := by rwa [← measure_congr (ae_eq_set_inter_right B hEE0)]
            refine eventuallyConst_of_zero ?_
            simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hDm]
            rw [measure_mono_null hsub hBE0, mul_zero]
          · have hBE0 : μ (B \ E0) = 0 := (measure_congr (ae_eq_set_diff_right B hEE0)).symm.trans h1
            have hsub : Dᶜ ∩ (A ∩ B) ⊆ (B \ E0) ∪ ⋃ j ∈ Finset.range p, if j = 0 then ∅ else A ∩ mulBy (3 ^ j) ⁻¹' A := by
              intro x ⟨hxD, hxA, hxB⟩
              by_cases hxE : x ∈ E0
              · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxE
                by_cases hj0 : j = 0
                · subst hj0; simp only [pow_zero, Set.mem_preimage] at hxj
                  exact False.elim (hxD (by simpa [mulBy] using hxj.2))
                · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, by simp [hj0, hxA, hxj.1.1]⟩)
              · exact Or.inl ⟨hxB, hxE⟩
            have hnull_u : μ (⋃ j ∈ Finset.range p, if j = 0 then ∅ else A ∩ mulBy (3 ^ j) ⁻¹' A) = 0 :=
              measure_biUnion_range_null fun j hj => by
                by_cases hj0 : j = 0
                · simp [hj0]
                · simp only [hj0, ↓reduceIte]
                  have h := hAdisj 0 (by omega) j hj (Ne.symm hj0)
                  simpa only [pow_zero, show mulBy 1 ⁻¹' A = A by ext x; simp [mulBy]] using h
            refine eventuallyConst_of_compl_zero ?_
            simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hDm.compl]
            rw [measure_mono_null hsub (measure_union_null hBE0 hnull_u), mul_zero]
        have hρ_map : ∀ i < q, ∀ j < p,
            Measure.map (mulBy (2 ^ i * 3 ^ j)) ρ =
              ((p * q : ℕ) : ENNReal) • μ.restrict (Cij (negMod q i) (negMod p j)) := by
          intro i hi j hj
          ext S hSm
          rw [Measure.map_apply (mp_mulBy_mul (mp_mulBy_pow h₂ i) (mp_mulBy_pow h₃ j)).measurable hSm]
          simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm,
            Measure.restrict_apply (hSm.preimage (mp_mulBy_mul (mp_mulBy_pow h₂ i) (mp_mulBy_pow h₃ j)).measurable)]
          congr 1
          have hpre_A : mulBy (2 ^ i * 3 ^ j) ⁻¹' (mulBy (3 ^ negMod p j) ⁻¹' A) =ᵐ[μ] A := by
            have h1 : mulBy (2 ^ i * 3 ^ j) ⁻¹' (mulBy (3 ^ negMod p j) ⁻¹' A) =
                mulBy (3 ^ (negMod p j + j)) ⁻¹' A := by
              ext x; simp only [Set.mem_preimage]
              have hstep : mulBy (3 ^ negMod p j) (mulBy (2 ^ i * 3 ^ j) x) =
                  mulBy (2 ^ i) (mulBy (3 ^ (negMod p j + j)) x) := by
                change (mulBy (3 ^ negMod p j) ∘ mulBy (2 ^ i * 3 ^ j)) x =
                  (mulBy (2 ^ i) ∘ mulBy (3 ^ (negMod p j + j))) x
                rw [mulBy_comp, mulBy_comp, pow_add]; congr 1; ring
              rw [hstep, ← Set.mem_preimage, preimage_mulBy_eq_of_inv hAu i]
            rw [h1]
            by_cases hj0 : j = 0
            · subst hj0; simp only [negMod, Nat.sub_zero, Nat.mod_self, add_zero, pow_zero]
              rw [show mulBy 1 ⁻¹' A = A by ext x; simp [mulBy]]; rfl
            · rw [negMod_add_eq hj0 hj]; exact hp_ae
          have hpre_B : mulBy (2 ^ i * 3 ^ j) ⁻¹' (mulBy (2 ^ negMod q i) ⁻¹' B) =ᵐ[μ] B := by
            have h1 : mulBy (2 ^ i * 3 ^ j) ⁻¹' (mulBy (2 ^ negMod q i) ⁻¹' B) =
                mulBy (2 ^ (negMod q i + i)) ⁻¹' B := by
              ext x; simp only [Set.mem_preimage]
              have hstep : mulBy (2 ^ negMod q i) (mulBy (2 ^ i * 3 ^ j) x) =
                  mulBy (3 ^ j) (mulBy (2 ^ (negMod q i + i)) x) := by
                change (mulBy (2 ^ negMod q i) ∘ mulBy (2 ^ i * 3 ^ j)) x =
                  (mulBy (3 ^ j) ∘ mulBy (2 ^ (negMod q i + i))) x
                rw [mulBy_comp, mulBy_comp, pow_add]; congr 1; ring
              rw [hstep, ← Set.mem_preimage, preimage_mulBy_eq_of_inv hBv j]
            rw [h1]
            by_cases hi0 : i = 0
            · subst hi0; simp only [negMod, Nat.sub_zero, Nat.mod_self, add_zero, pow_zero]
              rw [show mulBy 1 ⁻¹' B = B by ext x; simp [mulBy]]; rfl
            · rw [negMod_add_eq hi0 hi]; exact hq_ae
          have hae : (mulBy (2 ^ i * 3 ^ j) ⁻¹' S ∩ (A ∩ B) : Set Circle1) =ᵐ[μ]
              (mulBy (2 ^ i * 3 ^ j) ⁻¹' (S ∩ Cij (negMod q i) (negMod p j)) : Set Circle1) := by
            dsimp only [Cij]
            rw [Set.preimage_inter, Set.preimage_inter, Set.inter_comm (mulBy (2 ^ i * 3 ^ j) ⁻¹' (mulBy (2 ^ negMod q i) ⁻¹' B))]
            exact ae_eq_set_inter_right (mulBy (2 ^ i * 3 ^ j) ⁻¹' S) (ae_eq_set_inter hpre_A.symm hpre_B.symm)
          rw [measure_congr hae]
          exact (mp_mulBy_mul (mp_mulBy_pow h₂ i) (mp_mulBy_pow h₃ j)).measure_preimage
            (hSm.inter (hC_meas _ _)).nullMeasurableSet
        have hρ_sing_maps : ∀ i₁ < q, ∀ j₁ < p, ∀ i₂ < q, ∀ j₂ < p, (i₁, j₁) ≠ (i₂, j₂) →
            Measure.map (mulBy (2 ^ i₁ * 3 ^ j₁)) ρ ⟂ₘ Measure.map (mulBy (2 ^ i₂ * 3 ^ j₂)) ρ := by
          intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hne
          rw [hρ_map i₁ hi₁ j₁ hj₁, hρ_map i₂ hi₂ j₂ hj₂]
          have hpair_ne : (negMod q i₁, negMod p j₁) ≠ (negMod q i₂, negMod p j₂) := fun h =>
            hne (Prod.ext
              (negMod_inj (by omega) hi₁ hi₂ (congrArg Prod.fst h))
              (negMod_inj (by omega) hj₁ hj₂ (congrArg Prod.snd h)))
          refine ⟨(Cij (negMod q i₁) (negMod p j₁))ᶜ, (hC_meas _ _).compl, ?_, ?_⟩
          · simp [Measure.restrict_apply (hC_meas _ _).compl]
          · simp only [compl_compl, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hC_meas _ _)]
            rw [hC_disj _ (negMod_lt (by omega) i₁) _ (negMod_lt (by omega) j₁)
              _ (negMod_lt (by omega) i₂) _ (negMod_lt (by omega) j₂) hpair_ne, mul_zero]
        have hρ_atom : ∀ x : Circle1, ρ {x} = 0 := fun x => by
          simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
          rw [measure_mono_null Set.inter_subset_left (hatom x), mul_zero]
        have hρ_sing : ρ ⟂ₘ volume := by
          obtain ⟨S, hSm, hμS, hvolSc⟩ := hsing
          exact ⟨S, hSm, by
            simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm]
            rw [measure_mono_null Set.inter_subset_left hμS, mul_zero], hvolSc⟩
        have hμ_grid : μ = ((p * q : ℕ) : ENNReal)⁻¹ •
            ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range p, Measure.map (mulBy (2 ^ i * 3 ^ j)) ρ := by
          ext S hSm
          simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
          have hsum_eq : ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range p, (Measure.map (mulBy (2 ^ i * 3 ^ j)) ρ) S =
              ((p * q : ℕ) : ENNReal) * ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range p, μ (S ∩ Cij i j) := by
            have h1 : ∀ i ∈ Finset.range q,
                ∑ j ∈ Finset.range p, (Measure.map (mulBy (2 ^ i * 3 ^ j)) ρ) S =
                  ((p * q : ℕ) : ENNReal) * ∑ j ∈ Finset.range p, μ (S ∩ Cij (negMod q i) j) := by
              intro i hi
              have hterm : ∀ j ∈ Finset.range p, (Measure.map (mulBy (2 ^ i * 3 ^ j)) ρ) S =
                  ((p * q : ℕ) : ENNReal) * μ (S ∩ Cij (negMod q i) (negMod p j)) := fun j hj => by
                rw [hρ_map i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj),
                  Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm]
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
                sum_negMod (by omega) (fun j => μ (S ∩ Cij (negMod q i) j))]
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
              sum_negMod (by omega) (fun i => ∑ j ∈ Finset.range p, μ (S ∩ Cij i j))]
          rw [hsum_eq, ← mul_assoc, ENNReal.inv_mul_cancel hpq0 hpqtop, one_mul]
          have hinner : ∀ i < q, ∑ j ∈ Finset.range p, μ (S ∩ Cij i j) =
              μ (S ∩ ⋃ j ∈ Finset.range p, Cij i j) := fun i hi => by
            rw [Set.inter_iUnion₂]
            exact (measure_biUnion_range_eq_sum (fun j _ => hSm.inter (hC_meas i j))
              (fun j₁ h1 j₂ h2 hne => measure_mono_null
                (show (S ∩ Cij i j₁) ∩ (S ∩ Cij i j₂) ⊆ Cij i j₁ ∩ Cij i j₂ from fun _ hx => ⟨hx.1.2, hx.2.2⟩)
                (hC_disj i hi j₁ h1 i hi j₂ h2 (fun he => hne (congrArg Prod.snd he))))).symm
          have houter : ∑ i ∈ Finset.range q, μ (S ∩ ⋃ j ∈ Finset.range p, Cij i j) = μ (S ∩ W) := by
            have heq := (measure_biUnion_range_eq_sum (μ := μ) (n := q)
              (f := fun i => S ∩ ⋃ j ∈ Finset.range p, Cij i j)
              (fun i _ => hSm.inter (Finset.measurableSet_biUnion _ fun j _ => hC_meas i j))
              (fun i₁ h1 i₂ h2 hne => by
                have hsub : (S ∩ ⋃ j ∈ Finset.range p, Cij i₁ j) ∩ (S ∩ ⋃ j ∈ Finset.range p, Cij i₂ j) ⊆
                    ⋃ j₁ ∈ Finset.range p, ⋃ j₂ ∈ Finset.range p, Cij i₁ j₁ ∩ Cij i₂ j₂ :=
                  fun _ ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩ => by
                    obtain ⟨j₁, hj₁, hxj₁⟩ := Set.mem_iUnion₂.mp hx1
                    obtain ⟨j₂, hj₂, hxj₂⟩ := Set.mem_iUnion₂.mp hx2
                    exact Set.mem_iUnion₂.mpr ⟨j₁, hj₁, Set.mem_iUnion₂.mpr ⟨j₂, hj₂, hxj₁, hxj₂⟩⟩
                exact measure_mono_null hsub (measure_biUnion_range_null fun j₁ hj₁ =>
                  measure_biUnion_range_null fun j₂ hj₂ =>
                    hC_disj i₁ h1 j₁ hj₁ i₂ h2 j₂ hj₂ (fun he => hne (congrArg Prod.fst he))))).symm
            rwa [← Set.inter_iUnion₂] at heq
          rw [Finset.sum_congr rfl fun i hi => hinner i (Finset.mem_range.mp hi), houter]
          have hsplit := measure_inter_add_sdiff (μ := μ) S hWm
          rw [measure_mono_null (show S \ W ⊆ Wᶜ from fun _ hx => hx.2) hWc0, add_zero] at hsplit
          exact hsplit.symm
        have hf_eq : ∀ d : ℕ, f d = (1 / ((p * q : ℕ) : ℂ)) * ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range p,
            ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 2 ^ i * 3 ^ j * (3 ^ d - 2 ^ d)) x ∂ρ := by
          intro d
          dsimp only [f]
          conv_lhs => rw [hμ_grid]
          rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          have hint : ∀ i j, Integrable (fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)))
              (Measure.map (mulBy (2 ^ i * 3 ^ j)) ρ) := fun i j => by
            have : IsProbabilityMeasure (Measure.map (mulBy (2 ^ i * 3 ^ j)) ρ) := ⟨by
              rw [Measure.map_apply (mp_mulBy_mul (mp_mulBy_pow h₂ i) (mp_mulBy_pow h₃ j)).measurable
                MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
            exact (fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [integral_finsetSum_measure (fun i _ => integrable_finsetSum_measure.mpr (fun j _ => hint i j))]
          have hterm : ∀ i ∈ Finset.range q,
              (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂
                ∑ j ∈ Finset.range p, Measure.map (mulBy (2 ^ i * 3 ^ j)) ρ) =
                ∑ j ∈ Finset.range p, ∫ x : Circle1, fourier (T := (1 : ℝ))
                  ((k : ℤ) * 2 ^ i * 3 ^ j * (3 ^ d - 2 ^ d)) x ∂ρ := by
            intro i _
            rw [integral_finsetSum_measure (fun j _ => hint i j)]
            apply Finset.sum_congr rfl; intro j _
            rw [integral_map (mp_mulBy_mul (mp_mulBy_pow h₂ i) (mp_mulBy_pow h₃ j)).measurable.aemeasurable
              (fourier _).continuous.aestronglyMeasurable]
            apply integral_congr_ae; filter_upwards with x
            rw [fourier_apply, fourier_apply, mulBy]
            congr 1
            rw [← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
            congr 1; push_cast; ring
          rw [Finset.sum_congr rfl hterm, Complex.real_smul]
          push_cast; simp [one_div]
        have hces' : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            c * (N : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, max 0 ((1 / ((p * q : ℕ) : ℂ)) *
              ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range p,
                ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * 2 ^ i * 3 ^ j * (3 ^ d - 2 ^ d)) x ∂ρ).re := by
          simpa only [← hf_eq] using hces
        obtain ⟨a, ha⟩ := h1 p q hp2 hq2 ρ hρ_prob hρ_2q hρ_3p hρ_erg2q hρ_erg3p hρ_atom hρ_sing
          hρ_sing_maps k hkpos hk2 hk3 hces' ε hε L hL
        exact ⟨a, fun d hd1 hd2 => by change (f d).re ≤ ε; rw [hf_eq d]; exact ha d hd1 hd2⟩
      · have hI3 := hnoatom_of_not 3 h₃ ha3
        let ν : Measure Circle1 := (p : ENNReal) • μ.restrict A
        have hf_eq : ∀ d : ℕ, f d = (1 / (p : ℂ)) * ∑ j ∈ Finset.range p,
            ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 : ℤ) ^ j * (3 ^ d - 2 ^ d)) x ∂ν := by
          intro d; dsimp only [f]; rw [hfour2 ((k : ℤ) * (3 ^ d - 2 ^ d))]
          congr 1; apply Finset.sum_congr rfl; intro j _
          congr 1; ext x; congr 1; ring
        have hces' : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            c * (N : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, max 0 ((1 / (p : ℂ)) * ∑ j ∈ Finset.range p,
              ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 : ℤ) ^ j * (3 ^ d - 2 ^ d)) x ∂ν).re := by
          simpa only [← hf_eq] using hces
        obtain ⟨a, ha⟩ := h2 2 3 (Or.inl ⟨rfl, rfl⟩) p hp2 ν hν_prob hν_u hν_vp hν_ergu hν_nevp
          hν_atom hν_sing hν_sing_maps (by rwa [← hμ_eq_ν]) k hkpos hk2 hk3 hces' ε hε L hL
        exact ⟨a, fun d hd1 hd2 => by change (f d).re ≤ ε; rw [hf_eq d]; exact ha d hd1 hd2⟩
    · by_cases ha3 : HasAtom 3
      · obtain ⟨B, hBm, hBv, hBpos, hBatom⟩ := ha3
        obtain ⟨p, hp2, hBdisj, hp_ae, hVc0, hν_prob, hν_u, hν_vp, hν_ergu, hν_nevp,
          hν_atom, hν_sing, _, hν_sing_maps, hμ_eq_ν, hfour3⟩ :=
          atom_cyclic_decomp h₃ h₂ (fun S hS h3s h2s => hjoint S hS h2s h3s) hne3 hne2 hatom hsing B hBm hBv hBpos hBatom
        have hI2 := hnoatom_of_not 2 h₂ ha2
        let ν : Measure Circle1 := (p : ENNReal) • μ.restrict B
        have hf_eq : ∀ d : ℕ, f d = (1 / (p : ℂ)) * ∑ j ∈ Finset.range p,
            ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (2 : ℤ) ^ j * (3 ^ d - 2 ^ d)) x ∂ν := by
          intro d; dsimp only [f]; rw [hfour3 ((k : ℤ) * (3 ^ d - 2 ^ d))]
          congr 1; apply Finset.sum_congr rfl; intro j _
          congr 1; ext x; congr 1; ring
        have hces' : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            c * (N : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, max 0 ((1 / (p : ℂ)) * ∑ j ∈ Finset.range p,
              ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (2 : ℤ) ^ j * (3 ^ d - 2 ^ d)) x ∂ν).re := by
          simpa only [← hf_eq] using hces
        obtain ⟨a, ha⟩ := h2 3 2 (Or.inr ⟨rfl, rfl⟩) p hp2 ν hν_prob hν_u hν_vp hν_ergu hν_nevp
          hν_atom hν_sing hν_sing_maps (by rwa [← hμ_eq_ν]) k hkpos hk2 hk3 hces' ε hε L hL
        exact ⟨a, fun d hd1 hd2 => by change (f d).re ≤ ε; rw [hf_eq d]; exact ha d hd1 hd2⟩
      · exact h3 μ hprob h₂ h₃ hjoint (hnoatom_of_not 2 h₂ ha2) (hnoatom_of_not 3 h₃ ha3)
          hatom hsing k hkpos hk2 hk3 hces ε hε L hL
  · exact block_of_small_pos_cesaro f hces ε hε L hL

end

end OMA.R_wp_furstenberg_R3_H2_R1_H3_R1
