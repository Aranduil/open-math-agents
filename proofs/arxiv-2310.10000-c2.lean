import OMAStatements.S_arxiv_2310_10000_c2

/-!
# Disproof of Brown–Schwartz Conjecture 1.2 (smooth embedded 3-twist paper Möbius band with L < 3)

Source: Maksym Yaromych, "Short paper Moebius bands with three, five and seven half-twists",
hexagon:2612.08299 (2026), https://github.com/makxs312/short-moebius-bands (MIT License).
Refutes Conjecture 1.2 of Brienne Elisabeth Brown and Richard Evan Schwartz,
"The crisscross and the cup: Two short 3-twist paper Moebius bands", arXiv:2310.10000 (2023).

Overview of the formalization:
- Part 1 (Smooth embedded 3-twist Möbius band with aspect ratio `L < 3`): adapts the 5-crease
  `THREE` folding construction of Yaromych (2026) (`w = 1/2000`), replacing the bump curvature
  with `θ(u) = π * Real.smoothTransition u` from Mathlib to obtain a `ContDiffOn ℝ ∞` isometric
  embedding `Proof2310.mobiusF : E 2 → E 3` of a flat Möbius strip of unit width and length
  `0 < Lband < 3`.
- Part 2 (Abelian monodromy for coverings of unknot complements): elementary proof of
  `Proof2310.unknot_covering_comm` by extending any covering of `ℝ³ \ S¹` across `∞` to
  `S³ \ S¹`, which is covered by `D² × ℝ` with abelian deck group `ℤ` (zero Van Kampen / homology).
- Part 3 (Knotted boundary via direct 3-sheeted Fox covering space): constructs an explicit
  41-chart `CocycleData` yielding a 3-sheeted covering map `cocycleProj fox3Cocycle` over the
  complement of `bandBoundary mobiusF`, and exhibits two meridian loops whose lifted endpoints
  differ (`foxTau 1 (foxTau 0 0) ≠ foxTau 0 (foxTau 1 0)`), proving `¬ isUnknotted (bandBoundary mobiusF)`.
-/

section UnknotPart

open scoped unitInterval Real

namespace Proof2310

/-- Matches `OMA.S_arxiv_2310_10000_c2.E`. -/
abbrev E3I := EuclideanSpace ℝ (Fin 3)

/-- Matches `OMA.S_arxiv_2310_10000_c2.roundCircle`. -/
def roundCircleI : Set E3I :=
  {x | x 2 = 0 ∧ (x 0) ^ 2 + (x 1) ^ 2 = 1}

/-- Matches `OMA.S_arxiv_2310_10000_c2.isUnknotted`. -/
def isUnknottedI (K : Set E3I) : Prop :=
  ∃ h : Set.Icc (0 : ℝ) 1 → E3I ≃ₜ E3I,
    Continuous (fun z : Set.Icc (0 : ℝ) 1 × E3I => h z.1 z.2) ∧
    Continuous (fun z : Set.Icc (0 : ℝ) 1 × E3I => (h z.1).symm z.2) ∧
    h ⟨0, by simp⟩ = Homeomorph.refl E3I ∧
    (h ⟨1, by simp⟩) '' K = roundCircleI

/-- Contract proposition (matches `UnknotInterface.lean` verbatim). -/
def UnknotCoveringCommProp : Prop :=
  ∀ {K : Set E3I}, isUnknottedI K →
  ∀ {Y : Type} [TopologicalSpace Y] {p : Y → ↥(Kᶜ)}, IsCoveringMap p →
  ∀ {x₀ : ↥(Kᶜ)} (γ₁ γ₂ : Path x₀ x₀)
    (y₀ : Y) (l₁ l₂ : C(Set.Icc (0 : ℝ) 1, Y)),
    p y₀ = x₀ →
    l₁ ⟨0, by simp⟩ = y₀ →
    l₂ ⟨0, by simp⟩ = y₀ →
    (∀ t, p (l₁ t) = (γ₁.trans γ₂) t) →
    (∀ t, p (l₂ t) = (γ₂.trans γ₁) t) →
    l₁ ⟨1, by simp⟩ = l₂ ⟨1, by simp⟩

namespace UnknotAbelianAux

private noncomputable def mkE3 (a b c : ℝ) : E3I :=
  WithLp.toLp 2 ![a, b, c]

private lemma e3_norm_sq (x : E3I) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma e3_inner (x y : E3I) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

private lemma e3_ext {x y : E3I} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Section 1: `S²` and `W = {x : E3I | 1 < ‖x‖}` are simply connected -/

private lemma exists_nonzero_orth (u v : E3I) :
    ∃ n : E3I, n ≠ 0 ∧ inner ℝ u n = 0 ∧ inner ℝ v n = 0 := by
  let c0 := u 1 * v 2 - u 2 * v 1
  let c1 := u 2 * v 0 - u 0 * v 2
  let c2 := u 0 * v 1 - u 1 * v 0
  by_cases hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0
  · refine ⟨mkE3 c0 c1 c2, ?_, ?_, ?_⟩
    · intro h
      have h0 : c0 = 0 := by simpa [mkE3] using congr_arg (fun z : E3I => z 0) h
      have h1 : c1 = 0 := by simpa [mkE3] using congr_arg (fun z : E3I => z 1) h
      have h2 : c2 = 0 := by simpa [mkE3] using congr_arg (fun z : E3I => z 2) h
      tauto
    · simp only [e3_inner, mkE3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      dsimp only [c0, c1, c2]; ring
    · simp only [e3_inner, mkE3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      dsimp only [c0, c1, c2]; ring
  · push Not at hc
    rcases hc with ⟨hc0, hc1, hc2⟩
    by_cases hu : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0
    · have hrel : ∀ x0 x1 x2 : ℝ,
          x0 * u 0 + x1 * u 1 + x2 * u 2 = 0 →
          u 0 * x0 + u 1 * x1 + u 2 * x2 = 0 ∧ v 0 * x0 + v 1 * x1 + v 2 * x2 = 0 := by
        intro x0 x1 x2 hx
        refine ⟨by linarith, ?_⟩
        rcases hu with h0 | h1 | h2
        · have : u 0 * (v 0 * x0 + v 1 * x1 + v 2 * x2) =
              v 0 * (x0 * u 0 + x1 * u 1 + x2 * u 2) + x1 * c2 - x2 * c1 := by
            dsimp only [c1, c2]; ring
          rw [hx, hc2, hc1] at this
          have := mul_eq_zero.mp (by linarith : u 0 * (v 0 * x0 + v 1 * x1 + v 2 * x2) = 0)
          exact this.resolve_left h0
        · have : u 1 * (v 0 * x0 + v 1 * x1 + v 2 * x2) =
              v 1 * (x0 * u 0 + x1 * u 1 + x2 * u 2) + x2 * c0 - x0 * c2 := by
            dsimp only [c0, c2]; ring
          rw [hx, hc0, hc2] at this
          have := mul_eq_zero.mp (by linarith : u 1 * (v 0 * x0 + v 1 * x1 + v 2 * x2) = 0)
          exact this.resolve_left h1
        · have : u 2 * (v 0 * x0 + v 1 * x1 + v 2 * x2) =
              v 2 * (x0 * u 0 + x1 * u 1 + x2 * u 2) + x0 * c1 - x1 * c0 := by
            dsimp only [c0, c1]; ring
          rw [hx, hc1, hc0] at this
          have := mul_eq_zero.mp (by linarith : u 2 * (v 0 * x0 + v 1 * x1 + v 2 * x2) = 0)
          exact this.resolve_left h2
      rcases hu with h0 | h1 | h2
      · refine ⟨mkE3 (-u 1) (u 0) 0, ?_, ?_, ?_⟩
        · intro h; exact h0 (by simpa [mkE3] using congr_arg (fun z : E3I => z 1) h)
        · simpa [e3_inner, mkE3] using (hrel (-u 1) (u 0) 0 (by ring)).1
        · simpa [e3_inner, mkE3] using (hrel (-u 1) (u 0) 0 (by ring)).2
      · refine ⟨mkE3 (-u 1) (u 0) 0, ?_, ?_, ?_⟩
        · intro h
          have : -u 1 = 0 := by simpa [mkE3] using congr_arg (fun z : E3I => z 0) h
          exact h1 (by linarith)
        · simpa [e3_inner, mkE3] using (hrel (-u 1) (u 0) 0 (by ring)).1
        · simpa [e3_inner, mkE3] using (hrel (-u 1) (u 0) 0 (by ring)).2
      · refine ⟨mkE3 (-u 2) 0 (u 0), ?_, ?_, ?_⟩
        · intro h
          have : -u 2 = 0 := by simpa [mkE3] using congr_arg (fun z : E3I => z 0) h
          exact h2 (by linarith)
        · simpa [e3_inner, mkE3] using (hrel (-u 2) 0 (u 0) (by ring)).1
        · simpa [e3_inner, mkE3] using (hrel (-u 2) 0 (u 0) (by ring)).2
    · push Not at hu
      have hu0 : u = 0 := e3_ext hu.1 hu.2.1 hu.2.2
      subst hu0
      by_cases hv : v 0 ≠ 0 ∨ v 1 ≠ 0
      · rcases hv with h0 | h1
        · refine ⟨mkE3 (-v 1) (v 0) 0, ?_, by simp, ?_⟩
          · intro h; exact h0 (by simpa [mkE3] using congr_arg (fun z : E3I => z 1) h)
          · rw [e3_inner]; simp [mkE3]; ring
        · refine ⟨mkE3 (-v 1) (v 0) 0, ?_, by simp, ?_⟩
          · intro h
            have : -v 1 = 0 := by simpa [mkE3] using congr_arg (fun z : E3I => z 0) h
            exact h1 (by linarith)
          · rw [e3_inner]; simp [mkE3]; ring
      · push Not at hv
        refine ⟨mkE3 1 0 0, ?_, by simp, ?_⟩
        · intro h
          have : (1 : ℝ) = 0 := by simpa [mkE3] using congr_arg (fun z : E3I => z 0) h
          norm_num at this
        · simp [e3_inner, mkE3, hv.1, hv.2]

private lemma exists_unit_not_orth_finset {ι : Type*} (s : Finset ι) (n : ι → E3I)
    (hn : ∀ i ∈ s, n i ≠ 0) :
    ∃ q : E3I, ‖q‖ = 1 ∧ ∀ i ∈ s, inner ℝ q (n i) ≠ 0 := by
  let polyOf : ι → Polynomial ℝ := fun i =>
    Polynomial.C (n i 0) + Polynomial.C (n i 1) * Polynomial.X +
      Polynomial.C (n i 2) * Polynomial.X ^ 2
  have hpoly_ne : ∀ i ∈ s, polyOf i ≠ 0 := by
    intro i hi h0
    apply hn i hi
    apply e3_ext
    · simpa [polyOf] using congr_arg (fun p : Polynomial ℝ => p.coeff 0) h0
    · simpa [polyOf] using congr_arg (fun p : Polynomial ℝ => p.coeff 1) h0
    · simpa [polyOf] using congr_arg (fun p : Polynomial ℝ => p.coeff 2) h0
  classical
  let bad : Finset ℝ := s.biUnion (fun i => (polyOf i).roots.toFinset)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := Infinite.exists_notMem_finset bad
  let w : E3I := mkE3 1 t (t ^ 2)
  have hw_pos : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    intro h
    have : (1 : ℝ) = 0 := by simpa [w, mkE3] using congr_arg (fun z : E3I => z 0) h
    norm_num at this
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hw_pos)]
  · intro i hi hzero
    have hinner : inner ℝ w (n i) = 0 := by
      have : ‖w‖⁻¹ * inner ℝ w (n i) = 0 := by simpa [real_inner_smul_left] using hzero
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (ne_of_gt hw_pos))
    have heval : (polyOf i).eval t = 0 := by
      simp only [polyOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      rw [e3_inner] at hinner
      simp only [w, mkE3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hinner
      linarith
    apply ht
    exact Finset.mem_biUnion.mpr ⟨i, hi,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpoly_ne i hi)).mpr heval)⟩

private noncomputable def stereo (q v : E3I) : E3I :=
  (1 - inner ℝ v q)⁻¹ • (v - inner ℝ v q • q)

private noncomputable def invStereo (q w : E3I) : E3I :=
  (2 / (1 + ‖w‖ ^ 2)) • w + ((‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2)) • q

private lemma invStereo_norm (q w : E3I) (hq : ‖q‖ = 1) (horth : inner ℝ w q = 0) :
    ‖invStereo q w‖ = 1 := by
  have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hsq : ‖invStereo q w‖ ^ 2 = 1 := by
    have hq2 : ‖q‖ ^ 2 = 1 := by rw [hq]; norm_num
    rw [invStereo, @norm_add_sq_real]
    rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, horth]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, add_zero]
    rw [hq2]
    field_simp [ne_of_gt hden]
    ring
  nlinarith [norm_nonneg (invStereo q w)]

private lemma stereo_orth (q v : E3I) (hq : ‖q‖ = 1) : inner ℝ (stereo q v) q = 0 := by
  rw [stereo, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hq]
  ring

private lemma inner_lt_one_of_norm_eq_one_ne {q v : E3I} (hq : ‖q‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ q) : inner ℝ v q < 1 := by
  have hpos : 0 < ‖v - q‖ ^ 2 := by
    rw [sq_pos_iff]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [@norm_sub_sq_real, hv, hq] at hpos
  linarith

private lemma invStereo_stereo (q v : E3I) (hq : ‖q‖ = 1) (hv : ‖v‖ = 1) (hne : v ≠ q) :
    invStereo q (stereo q v) = v := by
  set c := inner ℝ v q
  have hc : 1 - c ≠ 0 := ne_of_gt (sub_pos.mpr (inner_lt_one_of_norm_eq_one_ne hq hv hne))
  have hsub : ‖v - c • q‖ ^ 2 = 1 - c ^ 2 := by
    rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, hq, Real.norm_eq_abs]
    simp only [mul_pow, sq_abs]
    change 1 ^ 2 - 2 * (c * c) + c ^ 2 * 1 ^ 2 = 1 - c ^ 2
    ring
  have hws : ‖stereo q v‖ ^ 2 = (1 + c) / (1 - c) := by
    rw [stereo, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hsub]
    have hfactor : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
    change ((1 - c) ^ 2)⁻¹ * (1 - c ^ 2) = (1 + c) / (1 - c)
    rw [hfactor]
    field_simp [hc]
  have h1 : 2 / (1 + ‖stereo q v‖ ^ 2) = 1 - c := by
    rw [hws]; field_simp [hc]; ring
  have h2 : (‖stereo q v‖ ^ 2 - 1) / (1 + ‖stereo q v‖ ^ 2) = c := by
    rw [hws]; field_simp [hc]; ring
  rw [invStereo, h1, h2, stereo, smul_smul, mul_inv_cancel₀ hc, one_smul]
  abel

private lemma path_in_sphere_avoiding_homotopic_refl {x₀ q : E3I} (hq : ‖q‖ = 1)
    (g : C(I, E3I)) (hgn : ∀ t, ‖g t‖ = 1) (hgq : ∀ t, g t ≠ q)
    (h0 : g 0 = x₀) (h1 : g 1 = x₀) :
    ∃ H : ContinuousMap.HomotopyRel g (ContinuousMap.const I x₀) {0, 1},
      ∀ s t, ‖H (s, t)‖ = 1 := by
  have hx₀n : ‖x₀‖ = 1 := h0 ▸ hgn 0
  have hx₀q : x₀ ≠ q := h0 ▸ hgq 0
  have hden_ne : ∀ t, 1 - inner ℝ (g t) q ≠ 0 := fun t =>
    ne_of_gt (sub_pos.mpr (inner_lt_one_of_norm_eq_one_ne hq (hgn t) (hgq t)))
  let w : I → E3I := fun t => stereo q (g t)
  let w0 : E3I := stereo q x₀
  have hw_cont : Continuous w := by
    dsimp only [w, stereo]
    have hq_c : Continuous (fun _ : I => q) := continuous_const
    have hinner : Continuous (fun t : I => inner ℝ (g t) q) := g.continuous.inner hq_c
    exact continuous_smul.comp
      (((continuous_const.sub hinner).inv₀ hden_ne).prodMk
        (g.continuous.sub (continuous_smul.comp (hinner.prodMk hq_c))))
  let Hfun : I × I → E3I := fun p => invStereo q ((1 - (p.1 : ℝ)) • w p.2 + (p.1 : ℝ) • w0)
  have hH_cont : Continuous Hfun := by
    let u : I × I → E3I := fun p => (1 - (p.1 : ℝ)) • w p.2 + (p.1 : ℝ) • w0
    have hu_cont : Continuous u :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hw_cont.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    have hden_pos : ∀ p, 1 + ‖u p‖ ^ 2 ≠ 0 := fun p => by positivity
    change Continuous fun p =>
      (2 / (1 + ‖u p‖ ^ 2)) • u p + ((‖u p‖ ^ 2 - 1) / (1 + ‖u p‖ ^ 2)) • q
    exact ((continuous_const.div (continuous_const.add (hu_cont.norm.pow 2)) hden_pos).smul
      hu_cont).add
      ((((hu_cont.norm.pow 2).sub continuous_const).div
        (continuous_const.add (hu_cont.norm.pow 2)) hden_pos).smul continuous_const)
  refine ⟨{
    toFun := Hfun
    continuous_toFun := hH_cont
    map_zero_left := fun t => by
      simp [Hfun, w, invStereo_stereo q (g t) hq (hgn t) (hgq t)]
    map_one_left := fun t => by
      simp [Hfun, w0, invStereo_stereo q x₀ hq hx₀n hx₀q]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · change invStereo q ((1 - (s : ℝ)) • stereo q (g 0) + (s : ℝ) • stereo q x₀) = g 0
        rw [h0, ← add_smul, sub_add_cancel, one_smul]
        exact invStereo_stereo q x₀ hq hx₀n hx₀q
      · change invStereo q ((1 - (s : ℝ)) • stereo q (g 1) + (s : ℝ) • stereo q x₀) = g 1
        rw [h1, ← add_smul, sub_add_cancel, one_smul]
        exact invStereo_stereo q x₀ hq hx₀n hx₀q
  }, fun s t => by
    apply invStereo_norm q _ hq
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      stereo_orth q (g t) hq, stereo_orth q x₀ hq]
    ring⟩

private noncomputable def plSeg (pts : ℕ → E3I) (N k : ℕ) (t : ℝ) : E3I :=
  let lam := (N : ℝ) * t - (k : ℝ)
  (1 - lam) • pts k + lam • pts (k + 1)

private noncomputable def plFunRec (pts : ℕ → E3I) (N : ℕ) : ℕ → ℝ → E3I
  | 0, _ => pts 0
  | k + 1, t =>
      if t ≤ (k : ℝ) / (N : ℝ) then plFunRec pts N k t
      else if t ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) then plSeg pts N k t
      else pts (k + 1)

private lemma plFunRec_at_knot (pts : ℕ → E3I) {N : ℕ} (hN : 0 < (N : ℝ)) :
    ∀ k : ℕ, plFunRec pts N k ((k : ℝ) / (N : ℝ)) = pts k
  | 0 => rfl
  | j + 1 => by
      have hlt : (j : ℝ) / (N : ℝ) < ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
        apply div_lt_div_of_pos_right _ hN; exact_mod_cast Nat.lt_succ_self j
      simp only [plFunRec, not_le.mpr hlt, ↓reduceIte, le_refl, plSeg,
        mul_div_cancel₀ _ (ne_of_gt hN)]
      push_cast; simp

private lemma plFunRec_cont (pts : ℕ → E3I) {N : ℕ} (hN : 0 < (N : ℝ)) :
    ∀ m : ℕ, Continuous (plFunRec pts N m)
  | 0 => continuous_const
  | k + 1 => by
      have ih := plFunRec_cont pts hN k
      have hseg_cont : Continuous (plSeg pts N k) := by unfold plSeg; fun_prop
      have hinner : Continuous (fun t =>
          if t ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) then plSeg pts N k t else pts (k + 1)) := by
        apply Continuous.if_le hseg_cont continuous_const continuous_id continuous_const
        intro t ht
        change t = ((k + 1 : ℕ) : ℝ) / (N : ℝ) at ht
        rw [ht]
        simp only [plSeg, mul_div_cancel₀ _ (ne_of_gt hN)]
        push_cast; simp
      change Continuous (fun t =>
        if t ≤ (k : ℝ) / (N : ℝ) then plFunRec pts N k t
        else if t ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) then plSeg pts N k t else pts (k + 1))
      apply Continuous.if_le ih hinner continuous_id continuous_const
      intro t ht
      change t = (k : ℝ) / (N : ℝ) at ht
      have hle : t ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        rw [ht]; apply div_le_div_of_nonneg_right _ (le_of_lt hN); exact_mod_cast Nat.le_succ k
      rw [if_pos hle, ht, plFunRec_at_knot pts hN k]
      simp only [plSeg, mul_div_cancel₀ _ (ne_of_gt hN)]
      simp

private lemma plFunRec_seg (pts : ℕ → E3I) {N : ℕ} (hN : 0 < (N : ℝ)) :
    ∀ (m : ℕ) (t : ℝ), 0 ≤ t → t ≤ (m : ℝ) / (N : ℝ) →
      m = 0 ∨ ∃ k : ℕ, k < m ∧ (k : ℝ) / (N : ℝ) ≤ t ∧
        t ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∧ plFunRec pts N m t = plSeg pts N k t
  | 0, _, _, _ => Or.inl rfl
  | j + 1, t, ht0, htle => by
      right
      by_cases hprev : t ≤ (j : ℝ) / (N : ℝ)
      · rcases plFunRec_seg pts hN j t ht0 hprev with rfl | ⟨k, hk, h1k, h2k, hplk⟩
        · have ht_eq : t = 0 := le_antisymm (by simpa using hprev) ht0
          refine ⟨0, Nat.zero_lt_succ 0, by simp [ht_eq], by simp [ht_eq], ?_⟩
          have h0le : t ≤ (0 : ℝ) / (N : ℝ) := by simp [ht_eq]
          have h1le : t ≤ ((0 + 1 : ℕ) : ℝ) / (N : ℝ) := by simp [ht_eq]
          rw [plFunRec, if_pos (by simpa using h0le)]
          simp [plFunRec, plSeg, ht_eq]
        · exact ⟨k, Nat.lt_succ_of_lt hk, h1k, h2k, by
            simp only [plFunRec, hprev, ↓reduceIte, hplk]⟩
      · exact ⟨j, Nat.lt_succ_self j, le_of_not_ge hprev, htle, by
          simp only [plFunRec, hprev, ↓reduceIte, htle]⟩

/-- Piecewise-linear approximation of a loop in `S²` normalized onto `S²`, then contracted. -/
private lemma sphere_loop_homotopic_refl {x₀ : E3I} (hx₀ : ‖x₀‖ = 1)
    (g : C(I, E3I)) (hgn : ∀ t, ‖g t‖ = 1) (h0 : g 0 = x₀) (h1 : g 1 = x₀) :
    ∃ H : ContinuousMap.HomotopyRel g (ContinuousMap.const I x₀) {0, 1},
      ∀ s t, ‖H (s, t)‖ = 1 := by
  have hunif : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif 1 zero_lt_one
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
    exact_mod_cast this
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinv_lt : 1 / (N : ℝ) < δ := (div_lt_iff₀ hN_rpos).mpr <| by
    have := (div_lt_iff₀ hδ_pos).mp hN_gt; linarith
  let idx : ℕ → I := fun k => ⟨min ((k : ℝ) / (N : ℝ)) 1,
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩
  let pts : ℕ → E3I := fun k => g (idx k)
  let seg : ℕ → ℝ → E3I := plSeg pts N
  let pl : C(I, E3I) := ⟨fun t => plFunRec pts N N t.1, (plFunRec_cont pts hN_rpos N).comp continuous_subtype_val⟩
  have hpl_seg : ∀ t : I, ∃ k < N, (k : ℝ) / (N : ℝ) ≤ t.1 ∧
      t.1 ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∧ pl t = seg k t.1 := by
    intro t
    have htN : t.1 ≤ (N : ℝ) / (N : ℝ) := by
      rw [div_self (ne_of_gt hN_rpos)]; exact t.2.2
    rcases plFunRec_seg pts hN_rpos N t.1 t.2.1 htN with hN0 | h
    · omega
    · exact h
  have hpl_close : ∀ t : I, ‖pl t - g t‖ < 1 := by
    intro t
    obtain ⟨k, hk, hle1, hle2, hplt⟩ := hpl_seg t
    set lam := (N : ℝ) * t.1 - (k : ℝ)
    have hlam0 : 0 ≤ lam := by
      have := (div_le_iff₀ hN_rpos).mp hle1; linarith
    have hlam1 : lam ≤ 1 := by
      have := (le_div_iff₀ hN_rpos).mp hle2
      push_cast at this; linarith
    have hk_le : (k : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_rpos]; exact_mod_cast le_of_lt hk
    have hk1_le : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_rpos]; exact_mod_cast hk
    have hdk : dist (idx k) t < δ := by
      change |(idx k).1 - t.1| < δ
      simp only [idx, min_eq_left hk_le]
      rw [abs_of_nonpos (by linarith)]
      have hdiff : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; field_simp [ne_of_gt hN_rpos]; ring
      linarith
    have hdk1 : dist (idx (k + 1)) t < δ := by
      change |(idx (k + 1)).1 - t.1| < δ
      simp only [idx, min_eq_left hk1_le]
      rw [abs_of_nonneg (by linarith)]
      have hdiff : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; field_simp [ne_of_gt hN_rpos]; ring
      linarith
    have hnorm0 : ‖pts k - g t‖ < 1 := by simpa [dist_eq_norm, pts] using hδ hdk
    have hnorm1 : ‖pts (k + 1) - g t‖ < 1 := by simpa [dist_eq_norm, pts] using hδ hdk1
    have hrew : pl t - g t = (1 - lam) • (pts k - g t) + lam • (pts (k + 1) - g t) := by
      rw [hplt]; change (1 - lam) • pts k + lam • pts (k + 1) - g t =
        (1 - lam) • (pts k - g t) + lam • (pts (k + 1) - g t)
      module
    rw [hrew]
    calc ‖(1 - lam) • (pts k - g t) + lam • (pts (k + 1) - g t)‖
        ≤ ‖(1 - lam) • (pts k - g t)‖ + ‖lam • (pts (k + 1) - g t)‖ := norm_add_le _ _
      _ = (1 - lam) * ‖pts k - g t‖ + lam * ‖pts (k + 1) - g t‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
      _ < (1 - lam) * 1 + lam * 1 := by
          by_cases hz : lam = 0
          · rw [hz]; linarith
          · have hpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hz)
            have h1 := mul_lt_mul_of_pos_left hnorm1 hpos
            have h2 := mul_le_mul_of_nonneg_left (le_of_lt hnorm0) (show 0 ≤ 1 - lam by linarith)
            linarith
      _ = 1 := by ring
  have hpl_ne : ∀ t : I, pl t ≠ 0 := by
    intro t ht
    have := hpl_close t
    rw [ht, zero_sub, norm_neg, hgn t] at this
    linarith
  have hpl_zero : pl 0 = x₀ := by
    obtain ⟨k, _, hle1, _, hplt⟩ := hpl_seg 0
    have hk0 : k = 0 := by
      have : (k : ℝ) ≤ 0 := by
        have h0v : (0 : I).1 = 0 := rfl
        rw [h0v] at hle1
        have := (div_le_iff₀ hN_rpos).mp hle1; linarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg k)
    subst hk0
    rw [hplt]
    dsimp only [seg, plSeg]
    have h0v : ((0 : I) : ℝ) = 0 := rfl
    rw [h0v]
    simp only [Nat.cast_zero, mul_zero, sub_zero, one_smul, zero_smul, add_zero, pts]
    have hidx0 : idx 0 = 0 := Subtype.ext (by simp [idx])
    rw [hidx0, h0]
  have hpl_one : pl 1 = x₀ := by
    obtain ⟨k, hk, _, hle2, hplt⟩ := hpl_seg 1
    have hkN : k + 1 = N := by
      have : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have h1v : (1 : I).1 = 1 := rfl
        rw [h1v] at hle2
        have := (le_div_iff₀ hN_rpos).mp hle2; linarith
      have : N ≤ k + 1 := by exact_mod_cast this
      omega
    rw [hplt]
    have hksub : (N : ℝ) - (k : ℝ) = 1 := by
      have : (k : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hkN
      linarith
    change (1 - ((N : ℝ) * 1 - (k : ℝ))) • pts k + ((N : ℝ) * 1 - (k : ℝ)) • pts (k + 1) = x₀
    rw [mul_one, hksub, sub_self, zero_smul, zero_add, one_smul]
    simp [pts, idx, hkN, div_self (ne_of_gt hN_rpos), h1]
  let τ : C(I, E3I) := ⟨fun t => ‖pl t‖⁻¹ • pl t,
    (pl.continuous.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hpl_ne t))).smul pl.continuous⟩
  have hτn : ∀ t, ‖τ t‖ = 1 := fun t => by
    change ‖‖pl t‖⁻¹ • pl t‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hpl_ne t))]
  have hτ0 : τ 0 = x₀ := by
    change ‖pl 0‖⁻¹ • pl 0 = x₀
    rw [hpl_zero, hx₀, inv_one, one_smul]
  have hτ1 : τ 1 = x₀ := by
    change ‖pl 1‖⁻¹ • pl 1 = x₀
    rw [hpl_one, hx₀, inv_one, one_smul]
  let M : I × I → E3I := fun p => (1 - (p.1 : ℝ)) • g p.2 + (p.1 : ℝ) • pl p.2
  have hM_ne : ∀ p, M p ≠ 0 := by
    intro p hzero
    have hsub : M p - g p.2 = (p.1 : ℝ) • (pl p.2 - g p.2) := by
      dsimp only [M]; module
    have hlt : ‖M p - g p.2‖ < 1 := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
      calc (p.1 : ℝ) * ‖pl p.2 - g p.2‖ ≤ 1 * ‖pl p.2 - g p.2‖ :=
            mul_le_mul_of_nonneg_right p.1.2.2 (norm_nonneg _)
        _ < 1 := by linarith [hpl_close p.2]
    rw [hzero, zero_sub, norm_neg, hgn p.2] at hlt
    linarith
  have hM_cont : Continuous M :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (g.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (pl.continuous.comp continuous_snd))
  let H1 : ContinuousMap.HomotopyRel g τ {0, 1} := {
    toFun := fun p => ‖M p‖⁻¹ • M p
    continuous_toFun :=
      (hM_cont.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hM_ne p))).smul hM_cont
    map_zero_left := fun t => by simp [M, hgn t]
    map_one_left := fun t => by simp [M, τ]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · simp [M, h0, hpl_zero, ← add_smul, hx₀]
      · simp [M, h1, hpl_one, ← add_smul, hx₀]
  }
  have hH1n : ∀ s t, ‖H1 (s, t)‖ = 1 := fun s t => by
    change ‖‖M (s, t)‖⁻¹ • M (s, t)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hM_ne (s, t)))]
  have horth_exists : ∀ k : Fin N, ∃ n : E3I,
      n ≠ 0 ∧ inner ℝ (pts k.1) n = 0 ∧ inner ℝ (pts (k.1 + 1)) n = 0 :=
    fun k => exists_nonzero_orth (pts k.1) (pts (k.1 + 1))
  choose nvec hn_ne hn0 hn1 using horth_exists
  obtain ⟨q, hqn, hq_avoid⟩ := exists_unit_not_orth_finset (Finset.univ : Finset (Fin N)) nvec
    (fun i _ => hn_ne i)
  have hτq : ∀ t, τ t ≠ q := by
    intro t heq
    obtain ⟨k, hk, _, _, hplt⟩ := hpl_seg t
    have hinner : inner ℝ (τ t) (nvec ⟨k, hk⟩) = 0 := by
      change inner ℝ (‖pl t‖⁻¹ • pl t) (nvec ⟨k, hk⟩) = 0
      rw [hplt, real_inner_smul_left]
      dsimp only [seg, plSeg]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hn0 ⟨k, hk⟩, hn1 ⟨k, hk⟩]
      ring
    rw [heq] at hinner
    exact hq_avoid ⟨k, hk⟩ (Finset.mem_univ _) hinner
  obtain ⟨H2, hH2n⟩ := path_in_sphere_avoiding_homotopic_refl hqn τ hτn hτq hτ0 hτ1
  have htrans_norm : ∀ {f₁ f₂ f₃ : C(I, E3I)}
      (K₁ : ContinuousMap.HomotopyRel f₁ f₂ {0, 1})
      (K₂ : ContinuousMap.HomotopyRel f₂ f₃ {0, 1}),
      (∀ s t, ‖K₁ (s, t)‖ = 1) → (∀ s t, ‖K₂ (s, t)‖ = 1) →
      ∀ s t, ‖(K₁.trans K₂) (s, t)‖ = 1 := by
    intro f₁ f₂ f₃ K₁ K₂ hK₁ hK₂ s t
    change ‖(K₁.toHomotopy.trans K₂.toHomotopy) (s, t)‖ = 1
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hK₁ _ _
    · exact hK₂ _ _
  exact ⟨H1.trans H2, htrans_norm H1 H2 hH1n hH2n⟩

private def Wset : Set (↥(roundCircleIᶜ)) := {x | 1 < ‖x.1‖}

private lemma Wset_isOpen : IsOpen Wset :=
  isOpen_lt continuous_const continuous_subtype_val.norm

private lemma not_round_of_one_lt_norm {v : E3I} (hv : 1 < ‖v‖) : v ∉ roundCircleI := by
  intro ⟨h2, h01⟩
  have := e3_norm_sq v
  rw [h2] at this
  nlinarith [norm_nonneg v]

private lemma Wset_loop_homotopic_refl {b : ↥(roundCircleIᶜ)} (hb : b ∈ Wset)
    (γ : Path b b) (hγ : ∀ t, γ t ∈ Wset) :
    γ.toContinuousMap.HomotopicRel (ContinuousMap.const I b) {0, 1} := by
  have hbn : 1 < ‖b.1‖ := hb
  have hb_pos : 0 < ‖b.1‖ := lt_trans zero_lt_one hbn
  let x₀ : E3I := ‖b.1‖⁻¹ • b.1
  have hx₀n : ‖x₀‖ = 1 := by
    change ‖‖b.1‖⁻¹ • b.1‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hb_pos)]
  let g : C(I, E3I) := ⟨fun t => ‖(γ t).1‖⁻¹ • (γ t).1,
    ((continuous_subtype_val.comp γ.continuous).norm.inv₀
      (fun t => ne_of_gt (lt_trans zero_lt_one (hγ t)))).smul
      (continuous_subtype_val.comp γ.continuous)⟩
  have hgn : ∀ t, ‖g t‖ = 1 := fun t => by
    change ‖‖(γ t).1‖⁻¹ • (γ t).1‖ = 1
    have hp : 0 < ‖(γ t).1‖ := lt_trans zero_lt_one (hγ t)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hp)]
  have hg0 : g 0 = x₀ := by change ‖(γ 0).1‖⁻¹ • (γ 0).1 = _; rw [γ.source]
  have hg1 : g 1 = x₀ := by change ‖(γ 1).1‖⁻¹ • (γ 1).1 = _; rw [γ.target]
  obtain ⟨Hg, hHgn⟩ := sphere_loop_homotopic_refl hx₀n g hgn hg0 hg1
  let H1fun : I × I → E3I := fun p =>
    ((1 - (p.1 : ℝ)) * ‖(γ p.2).1‖ + (p.1 : ℝ) * ‖b.1‖) • g p.2
  have hH1_norm : ∀ p, 1 < ‖H1fun p‖ := by
    intro p
    have hr : 1 < (1 - (p.1 : ℝ)) * ‖(γ p.2).1‖ + (p.1 : ℝ) * ‖b.1‖ := by
      have h1 : 1 < ‖(γ p.2).1‖ := hγ p.2
      have h0p : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have h1p : (p.1 : ℝ) ≤ 1 := p.1.2.2
      by_cases hz : (p.1 : ℝ) = 0
      · rw [hz]; linarith
      · have hpos : 0 < (p.1 : ℝ) := lt_of_le_of_ne h0p (Ne.symm hz)
        nlinarith
    change 1 < ‖((1 - (p.1 : ℝ)) * ‖(γ p.2).1‖ + (p.1 : ℝ) * ‖b.1‖) • g p.2‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hr), hgn p.2, mul_one]
    exact hr
  let bScaled : C(I, ↥(roundCircleIᶜ)) :=
    ⟨fun t => ⟨‖b.1‖ • g t, not_round_of_one_lt_norm (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb_pos, hgn t, mul_one]; exact hbn)⟩,
      (g.continuous.const_smul ‖b.1‖).subtype_mk _⟩
  let H1 : ContinuousMap.HomotopyRel γ.toContinuousMap bScaled {0, 1} := {
    toFun := fun p => ⟨H1fun p, not_round_of_one_lt_norm (hH1_norm p)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      have hc1 : Continuous fun p : I × I =>
          (1 - (p.1 : ℝ)) * ‖(γ p.2).1‖ + (p.1 : ℝ) * ‖b.1‖ :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_subtype_val.comp (γ.continuous.comp continuous_snd)).norm)).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
      exact hc1.smul (g.continuous.comp continuous_snd)
    map_zero_left := fun t => by
      apply Subtype.ext
      change ((1 - (0 : ℝ)) * ‖(γ t).1‖ + (0 : ℝ) * ‖b.1‖) • (‖(γ t).1‖⁻¹ • (γ t).1) = (γ t).1
      rw [sub_zero, one_mul, zero_mul, add_zero, smul_smul,
        mul_inv_cancel₀ (ne_of_gt (lt_trans zero_lt_one (hγ t))), one_smul]
    map_one_left := fun t => by apply Subtype.ext; simp [H1fun, bScaled]
    prop' := fun s t ht => by
      apply Subtype.ext
      rcases ht with rfl | rfl
      · change ((1 - (s : ℝ)) * ‖(γ 0).1‖ + (s : ℝ) * ‖b.1‖) • g 0 = (γ 0).1
        rw [γ.source, hg0]
        change ((1 - (s : ℝ)) * ‖b.1‖ + (s : ℝ) * ‖b.1‖) • (‖b.1‖⁻¹ • b.1) = b.1
        rw [show (1 - (s : ℝ)) * ‖b.1‖ + (s : ℝ) * ‖b.1‖ = ‖b.1‖ by ring,
          smul_smul, mul_inv_cancel₀ (ne_of_gt hb_pos), one_smul]
      · change ((1 - (s : ℝ)) * ‖(γ 1).1‖ + (s : ℝ) * ‖b.1‖) • g 1 = (γ 1).1
        rw [γ.target, hg1]
        change ((1 - (s : ℝ)) * ‖b.1‖ + (s : ℝ) * ‖b.1‖) • (‖b.1‖⁻¹ • b.1) = b.1
        rw [show (1 - (s : ℝ)) * ‖b.1‖ + (s : ℝ) * ‖b.1‖ = ‖b.1‖ by ring,
          smul_smul, mul_inv_cancel₀ (ne_of_gt hb_pos), one_smul]
  }
  let H2 : ContinuousMap.HomotopyRel bScaled (ContinuousMap.const I b) {0, 1} := {
    toFun := fun p => ⟨‖b.1‖ • Hg p, not_round_of_one_lt_norm (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb_pos, hHgn p.1 p.2, mul_one]; exact hbn)⟩
    continuous_toFun := (Hg.continuous.const_smul ‖b.1‖).subtype_mk _
    map_zero_left := fun t => by
      apply Subtype.ext
      exact congr_arg (‖b.1‖ • ·) (Hg.map_zero_left t)
    map_one_left := fun t => by
      apply Subtype.ext
      change ‖b.1‖ • Hg.toFun (1, t) = b.1
      rw [Hg.map_one_left t]
      change ‖b.1‖ • (‖b.1‖⁻¹ • b.1) = b.1
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hb_pos), one_smul]
    prop' := fun s t ht => by
      apply Subtype.ext
      rcases ht with rfl | rfl
      · change ‖b.1‖ • Hg (s, 0) = ‖b.1‖ • g 0
        exact congr_arg (‖b.1‖ • ·) (Hg.prop' s 0 (Or.inl rfl))
      · change ‖b.1‖ • Hg (s, 1) = ‖b.1‖ • g 1
        exact congr_arg (‖b.1‖ • ·) (Hg.prop' s 1 (Or.inr rfl))
  }
  exact ⟨H1.trans H2⟩

private lemma Wset_joined (a b : ↥(roundCircleIᶜ)) (ha : a ∈ Wset) (hb : b ∈ Wset) :
    ∃ γ : Path a b, ∀ t, γ t ∈ Wset := by
  have han : 0 < ‖a.1‖ := lt_trans zero_lt_one ha
  have hbn : 0 < ‖b.1‖ := lt_trans zero_lt_one hb
  let ua : E3I := ‖a.1‖⁻¹ • a.1
  let ub : E3I := ‖b.1‖⁻¹ • b.1
  have huan : ‖ua‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt han)]
  have hubn : ‖ub‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hbn)]
  obtain ⟨na, hna_ne, hua_orth, hub_orth⟩ := exists_nonzero_orth ua ub
  have hna_pos : 0 < ‖na‖ := norm_pos_iff.mpr hna_ne
  let q : E3I := ‖na‖⁻¹ • na
  have hqn : ‖q‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hna_pos)]
  have hua_ne : ua ≠ q := by
    intro heq
    have h0 : inner ℝ ua q = 0 := by rw [real_inner_smul_right, hua_orth, mul_zero]
    rw [heq, real_inner_self_eq_norm_sq, hqn] at h0; norm_num at h0
  have hub_ne : ub ≠ q := by
    intro heq
    have h0 : inner ℝ ub q = 0 := by rw [real_inner_smul_right, hub_orth, mul_zero]
    rw [heq, real_inner_self_eq_norm_sq, hqn] at h0; norm_num at h0
  let wa := stereo q ua
  let wb := stereo q ub
  let rfun : I → ℝ := fun t => (1 - (t : ℝ)) * ‖a.1‖ + (t : ℝ) * ‖b.1‖
  let wfun : I → E3I := fun t => (1 - (t : ℝ)) • wa + (t : ℝ) • wb
  have hrfun_gt : ∀ t, 1 < rfun t := fun t => by
    have h1 : 1 < ‖a.1‖ := ha
    have h2 : 1 < ‖b.1‖ := hb
    dsimp only [rfun]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    by_cases hz : (t : ℝ) = 0
    · rw [hz]; linarith
    · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm hz)
      nlinarith
  have hwnorm : ∀ t, ‖invStereo q (wfun t)‖ = 1 := fun t =>
    invStereo_norm q (wfun t) hqn (by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        stereo_orth q ua hqn, stereo_orth q ub hqn]; ring)
  let gfun : I → E3I := fun t => rfun t • invStereo q (wfun t)
  have hg_norm : ∀ t, 1 < ‖gfun t‖ := fun t => by
    change 1 < ‖rfun t • invStereo q (wfun t)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one (hrfun_gt t)),
      hwnorm t, mul_one]
    exact hrfun_gt t
  have hg_cont : Continuous gfun := by
    have hr_cont : Continuous rfun :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hw_cont : Continuous wfun :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hd : ∀ t, 1 + ‖wfun t‖ ^ 2 ≠ 0 := fun _ => by positivity
    have hi_cont : Continuous (fun t => invStereo q (wfun t)) :=
      ((continuous_const.div (continuous_const.add (hw_cont.norm.pow 2)) hd).smul hw_cont).add
        ((((hw_cont.norm.pow 2).sub continuous_const).div
          (continuous_const.add (hw_cont.norm.pow 2)) hd).smul continuous_const)
    exact hr_cont.smul hi_cont
  refine ⟨{
    toFun := fun t => ⟨gfun t, not_round_of_one_lt_norm (hg_norm t)⟩
    continuous_toFun := Continuous.subtype_mk hg_cont _
    source' := by
      apply Subtype.ext
      change ((1 - (0 : ℝ)) * ‖a.1‖ + (0 : ℝ) * ‖b.1‖) •
        invStereo q ((1 - (0 : ℝ)) • stereo q ua + (0 : ℝ) • stereo q ub) = a.1
      simp only [sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul]
      rw [invStereo_stereo q ua hqn huan hua_ne]
      change ‖a.1‖ • (‖a.1‖⁻¹ • a.1) = a.1
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt han), one_smul]
    target' := by
      apply Subtype.ext
      change ((1 - (1 : ℝ)) * ‖a.1‖ + (1 : ℝ) * ‖b.1‖) •
        invStereo q ((1 - (1 : ℝ)) • stereo q ua + (1 : ℝ) • stereo q ub) = b.1
      simp only [sub_self, zero_mul, one_mul, zero_add, zero_smul, one_smul]
      rw [invStereo_stereo q ub hqn hubn hub_ne]
      change ‖b.1‖ • (‖b.1‖⁻¹ • b.1) = b.1
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hbn), one_smul]
  }, fun t => hg_norm t⟩

/-! ### Section 2: `S³ \ S¹`, inverse stereographic projection, and covering extension -/

private abbrev S3minusS1 := {p : ℂ × ℂ // ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 ∧ p.2 ≠ 0}

private def infPt : S3minusS1 := ⟨(0, 1), by norm_num⟩

private def Uinf : Set S3minusS1 := {p | 0 < p.1.2.re}

private lemma Uinf_isOpen : IsOpen Uinf :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val))

private lemma infPt_mem_Uinf : infPt ∈ Uinf := by
  show (0 : ℝ) < (1 : ℂ).re
  norm_num

private lemma cplx_norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private noncomputable def toS3 (x : E3I) : ℂ × ℂ :=
  let s := ‖x‖ ^ 2
  (⟨2 * x 0 / (1 + s), 2 * x 1 / (1 + s)⟩, ⟨(s - 1) / (1 + s), 2 * x 2 / (1 + s)⟩)

private noncomputable def fromS3 (p : ℂ × ℂ) : E3I :=
  let d := 1 - p.2.re
  mkE3 (p.1.re / d) (p.1.im / d) (p.2.im / d)

private lemma toS3_norm (x : E3I) : ‖(toS3 x).1‖ ^ 2 + ‖(toS3 x).2‖ ^ 2 = 1 := by
  rw [cplx_norm_sq, cplx_norm_sq]
  dsimp only [toS3]
  have hd : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hs := e3_norm_sq x
  field_simp [hd]
  nlinarith

private lemma toS3_snd_ne_zero {x : E3I} (hx : x ∉ roundCircleI) : (toS3 x).2 ≠ 0 := by
  intro h0
  have hre : (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) = 0 := congr_arg Complex.re h0
  have him : 2 * x 2 / (1 + ‖x‖ ^ 2) = 0 := congr_arg Complex.im h0
  have hd : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hs : ‖x‖ ^ 2 = 1 := by
    have := (div_eq_zero_iff.mp hre).resolve_right (ne_of_gt hd); linarith
  have hx2 : x 2 = 0 := by
    have := (div_eq_zero_iff.mp him).resolve_right (ne_of_gt hd); linarith
  apply hx
  refine ⟨hx2, ?_⟩
  have := e3_norm_sq x
  rw [hs, hx2] at this; linarith

private lemma toS3_ne_inf (x : E3I) : toS3 x ≠ (0, 1) := by
  intro h
  have hre : (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) = 1 := by
    simpa [toS3] using congr_arg (fun p : ℂ × ℂ => p.2.re) h
  have hd : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have := (div_eq_iff (ne_of_gt hd)).mp hre
  linarith

private lemma fromS3_den_pos {p : S3minusS1} (hp : p ≠ infPt) : 0 < 1 - p.1.2.re := by
  have hnorm := p.2.1
  rw [cplx_norm_sq, cplx_norm_sq] at hnorm
  by_contra h
  push Not at h
  have hre1 : p.1.2.re = 1 := by nlinarith
  have hz0 : p.1.1.re = 0 := by nlinarith
  have hz1 : p.1.1.im = 0 := by nlinarith
  have hu1 : p.1.2.im = 0 := by nlinarith
  apply hp
  apply Subtype.ext
  apply Prod.ext
  · exact Complex.ext hz0 hz1
  · exact Complex.ext hre1 hu1

private lemma fromS3_not_round {p : S3minusS1} (hp : p ≠ infPt) : fromS3 p.1 ∉ roundCircleI := by
  intro ⟨h2, h01⟩
  have hd : 0 < 1 - p.1.2.re := fromS3_den_pos hp
  have him : p.1.2.im = 0 := by
    have : p.1.2.im / (1 - p.1.2.re) = 0 := by simpa [fromS3, mkE3] using h2
    exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hd)
  have hnorm := p.2.1
  rw [cplx_norm_sq, cplx_norm_sq, him] at hnorm
  simp only [fromS3, mkE3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  have hsum : p.1.1.re ^ 2 + p.1.1.im ^ 2 = (1 - p.1.2.re) ^ 2 := by
    field_simp [ne_of_gt hd] at h01; linarith
  have hre0 : p.1.2.re = 0 := by nlinarith
  exact p.2.2 (Complex.ext hre0 him)

private noncomputable def stereoHomeo : ↥(roundCircleIᶜ) ≃ₜ {p : S3minusS1 // p ≠ infPt} where
  toFun x := ⟨⟨toS3 x.1, toS3_norm x.1, toS3_snd_ne_zero x.2⟩,
    fun h => toS3_ne_inf x.1 (congr_arg Subtype.val h)⟩
  invFun p := ⟨fromS3 p.1.1, fromS3_not_round p.2⟩
  left_inv x := by
    apply Subtype.ext
    have hd : 0 < 1 + ‖x.1‖ ^ 2 := by positivity
    have hd2 : 1 - (‖x.1‖ ^ 2 - 1) / (1 + ‖x.1‖ ^ 2) = 2 / (1 + ‖x.1‖ ^ 2) := by
      field_simp [ne_of_gt hd]; ring
    apply e3_ext <;> simp only [fromS3, toS3, mkE3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hd2] <;> field_simp [ne_of_gt hd]
  right_inv p := by
    apply Subtype.ext; apply Subtype.ext
    have hd : 0 < 1 - p.1.1.2.re := fromS3_den_pos p.2
    have hnorm := p.1.2.1
    rw [cplx_norm_sq, cplx_norm_sq] at hnorm
    have hs : ‖fromS3 p.1.1‖ ^ 2 = (1 + p.1.1.2.re) / (1 - p.1.1.2.re) := by
      rw [e3_norm_sq]
      simp only [fromS3, mkE3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [ne_of_gt hd]
      nlinarith
    have h1s : 1 + ‖fromS3 p.1.1‖ ^ 2 = 2 / (1 - p.1.1.2.re) := by
      rw [hs]; field_simp [ne_of_gt hd]; ring
    apply Prod.ext
    · apply Complex.ext
      · dsimp only [toS3]; rw [h1s]; simp only [fromS3, mkE3, Matrix.cons_val_zero]
        field_simp [ne_of_gt hd]
      · dsimp only [toS3]; rw [h1s]; simp only [fromS3, mkE3, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [ne_of_gt hd]
    · apply Complex.ext
      · dsimp only [toS3]; rw [h1s, hs]; field_simp [ne_of_gt hd]; ring
      · dsimp only [toS3]; rw [h1s]; simp only [fromS3, mkE3, Matrix.cons_val]
        field_simp [ne_of_gt hd]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hd : ∀ x : ↥(roundCircleIᶜ), 1 + ‖x.1‖ ^ 2 ≠ 0 := fun _ => by positivity
    have hden : Continuous fun x : ↥(roundCircleIᶜ) => 1 + ‖x.1‖ ^ 2 :=
      continuous_const.add (continuous_subtype_val.norm.pow 2)
    have hcoord : ∀ i : Fin 3, Continuous fun x : ↥(roundCircleIᶜ) => x.1 i :=
      fun i => (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    apply Continuous.prodMk
    · refine ((Complex.continuous_ofReal.comp (((continuous_const : Continuous fun _ : ↥(roundCircleIᶜ) => (2 : ℝ)).mul (hcoord 0)).div hden hd)).add
        ((Complex.continuous_ofReal.comp (((continuous_const : Continuous fun _ : ↥(roundCircleIᶜ) => (2 : ℝ)).mul (hcoord 1)).div hden hd)).mul
          (continuous_const : Continuous fun _ : ↥(roundCircleIᶜ) => Complex.I))).congr fun x => by
            apply Complex.ext <;> (dsimp [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_apply, toS3]; simp [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div])
    · refine ((Complex.continuous_ofReal.comp (((continuous_subtype_val.norm.pow 2).sub
        (continuous_const : Continuous fun _ : ↥(roundCircleIᶜ) => (1 : ℝ))).div hden hd)).add
        ((Complex.continuous_ofReal.comp (((continuous_const : Continuous fun _ : ↥(roundCircleIᶜ) => (2 : ℝ)).mul (hcoord 2)).div hden hd)).mul
          (continuous_const : Continuous fun _ : ↥(roundCircleIᶜ) => Complex.I))).congr fun x => by
            apply Complex.ext <;> (dsimp [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_apply, toS3]; simp [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div])
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hd : ∀ p : {p : S3minusS1 // p ≠ infPt}, 1 - p.1.1.2.re ≠ 0 :=
      fun p => ne_of_gt (fromS3_den_pos p.2)
    have hden : Continuous fun p : {p : S3minusS1 // p ≠ infPt} => 1 - p.1.1.2.re :=
      continuous_const.sub (Complex.continuous_re.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
    have h1 : Continuous fun p : {p : S3minusS1 // p ≠ infPt} => p.1.1.1.re / (1 - p.1.1.2.re) :=
      (Complex.continuous_re.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).div hden hd
    have h2 : Continuous fun p : {p : S3minusS1 // p ≠ infPt} => p.1.1.1.im / (1 - p.1.1.2.re) :=
      (Complex.continuous_im.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).div hden hd
    have h3 : Continuous fun p : {p : S3minusS1 // p ≠ infPt} => p.1.1.2.im / (1 - p.1.1.2.re) :=
      (Complex.continuous_im.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).div hden hd
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact h1
    · exact h2
    · exact h3

private lemma stereoHomeo_mem_Uinf_iff (x : ↥(roundCircleIᶜ)) :
    (stereoHomeo x).1 ∈ Uinf ↔ x ∈ Wset := by
  change 0 < (‖x.1‖ ^ 2 - 1) / (1 + ‖x.1‖ ^ 2) ↔ 1 < ‖x.1‖
  have hd : 0 < 1 + ‖x.1‖ ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right hd]
  constructor <;> intro h <;> nlinarith [norm_nonneg x.1]

/-- Extend a covering map `p : Y → ↥(roundCircleIᶜ)` across `∞ = (0, 1)` to `S3minusS1`. -/
private lemma exists_covering_extension {Y : Type} [TopologicalSpace Y]
    {p : Y → ↥(roundCircleIᶜ)} (hp : IsCoveringMap p) :
    ∃ (Ybar : Type) (_ : TopologicalSpace Ybar) (pbar : Ybar → S3minusS1) (ι : Y → Ybar),
      IsCoveringMap pbar ∧ Continuous ι ∧ Function.Injective ι ∧
      ∀ y, pbar (ι y) = (stereoHomeo (p y)).1 := by
  let PW : Set Y := p ⁻¹' Wset
  let rel : PW → PW → Prop := fun a b => ∃ α : Path a.1 b.1, ∀ t, α t ∈ PW
  have hrel_equiv : Equivalence rel := {
    refl := fun a => ⟨Path.refl a.1, fun _ => a.2⟩
    symm := fun ⟨α, hα⟩ => ⟨α.symm, fun t => hα (unitInterval.symm t)⟩
    trans := fun ⟨α, hα⟩ ⟨β, hβ⟩ => ⟨α.trans β, fun t => by
      change (if (t : ℝ) ≤ 1 / 2 then α _ else β _) ∈ PW
      split_ifs
      · exact hα _
      · exact hβ _⟩
  }
  let s : Setoid PW := ⟨rel, hrel_equiv⟩
  let Comp : Type := Quotient s
  let compOf : PW → Comp := Quotient.mk s
  -- Each component `C` is open in `Y` because `p` is a local homeomorphism onto open `Wset`.
  have hcomp_open : ∀ C : Comp, IsOpen {y : Y | ∃ hy : y ∈ PW, compOf ⟨y, hy⟩ = C} := by
    intro C
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨hy, hcy⟩
    have hev := hp (p y)
    have _ : Nonempty ↥(p ⁻¹' {p y}) := ⟨⟨y, rfl⟩⟩
    let T := hev.toTrivialization
    let V : Set ↥(roundCircleIᶜ) := T.baseSet ∩ Wset
    have hV_open : IsOpen V := T.open_baseSet.inter Wset_isOpen
    have hpyV : p y ∈ V := ⟨hev.mem_toTrivialization_baseSet, hy⟩
    obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hV_open (p y) hpyV
    let r : ℝ := min r0 (‖(p y).1‖ - 1)
    have hr_pos : 0 < r := lt_min hr0_pos (sub_pos.mpr hy)
    let B : Set ↥(roundCircleIᶜ) := Metric.ball (p y) r
    have hB_sub_V : B ⊆ V := (Metric.ball_subset_ball (min_le_left _ _)).trans hr0_sub
    have hB_open : IsOpen B := Metric.isOpen_ball
    let slice : Set Y := {z : Y | p z ∈ B ∧ (T z).2 = (T y).2}
    have hslice_open : IsOpen slice := by
      have h1 : IsOpen (p ⁻¹' B) := hB_open.preimage hp.continuous
      have h2 : IsOpen (T.source ∩ (fun z => (T z).2) ⁻¹' {(T y).2}) := by
        have hcont : ContinuousOn (fun z => (T z).2) T.source :=
          continuous_snd.comp_continuousOn T.continuousOn_toFun
        have hdisc : IsOpen ({(T y).2} : Set ↥(p ⁻¹' {p y})) := by
          have := hev.discreteTopology_fiber
          exact isOpen_discrete _
        exact hcont.isOpen_inter_preimage T.open_source hdisc
      have heq : slice = p ⁻¹' B ∩ (T.source ∩ (fun z => (T z).2) ⁻¹' {(T y).2}) := by
        ext z; simp only [slice, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨hb, h2z⟩ => ⟨hb, T.mem_source.mpr (hB_sub_V hb).1, h2z⟩,
          fun ⟨hb, _, h2z⟩ => ⟨hb, h2z⟩⟩
      rw [heq]; exact h1.inter h2
    refine ⟨slice, ?_, hslice_open, ⟨Metric.mem_ball_self hr_pos, rfl⟩⟩
    rintro z ⟨hzB, hz2⟩
    have hzW : z ∈ PW := (hB_sub_V hzB).2
    refine ⟨hzW, ?_⟩
    rw [← hcy]
    apply Quotient.sound
    let lfun : I → E3I := fun t => (1 - (t : ℝ)) • (p z).1 + (t : ℝ) • (p y).1
    have hl_dist : ∀ t : I, dist (lfun t) (p y).1 < r := fun t => by
      have hdist : ‖(p z).1 - (p y).1‖ < r := by
        have : dist (p z) (p y) < r := hzB
        exact this
      rw [dist_eq_norm]
      have : lfun t - (p y).1 = (1 - (t : ℝ)) • ((p z).1 - (p y).1) := by
        dsimp only [lfun]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2])]
      calc (1 - (t : ℝ)) * ‖(p z).1 - (p y).1‖ ≤ 1 * ‖(p z).1 - (p y).1‖ :=
            mul_le_mul_of_nonneg_right (by linarith [t.2.1]) (norm_nonneg _)
        _ < r := by linarith
    have hl_norm : ∀ t : I, 1 < ‖lfun t‖ := fun t => by
      have hd : ‖lfun t - (p y).1‖ < r := by simpa [dist_eq_norm] using hl_dist t
      have hle : r ≤ ‖(p y).1‖ - 1 := min_le_right _ _
      have htri : ‖(p y).1‖ - ‖lfun t‖ ≤ ‖(p y).1 - lfun t‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev] at htri
      linarith
    let segSub : I → ↥(roundCircleIᶜ) := fun t => ⟨lfun t, not_round_of_one_lt_norm (hl_norm t)⟩
    have hseg_B : ∀ t : I, segSub t ∈ B := fun t => show dist (lfun t) (p y).1 < r from hl_dist t
    have hseg_cont : Continuous segSub :=
      Continuous.subtype_mk (f := lfun)
        (((continuous_const.sub continuous_subtype_val).smul (continuous_const : Continuous fun _ : I => (p z).1)).add
          (continuous_subtype_val.smul (continuous_const : Continuous fun _ : I => (p y).1))) _
    let αfun : I → Y := fun t => T.toOpenPartialHomeomorph.symm (segSub t, (T y).2)
    have hα_cont : Continuous αfun := by
      refine T.toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous (hseg_cont.prodMk continuous_const) ?_
      intro t
      rw [T.target_eq]
      exact ⟨(hB_sub_V (hseg_B t)).1, trivial⟩
    have hα_src : ∀ t : I, αfun t ∈ T.source := fun t =>
      T.map_target (show (segSub t, (T y).2) ∈ T.target by
        rw [T.target_eq]; exact ⟨(hB_sub_V (hseg_B t)).1, trivial⟩)
    have hpα : ∀ t : I, p (αfun t) = segSub t := fun t => by
      have h := T.toOpenPartialHomeomorph.right_inv (show (segSub t, (T y).2) ∈ T.target by
        rw [T.target_eq]; exact ⟨(hB_sub_V (hseg_B t)).1, trivial⟩)
      have hproj := T.proj_toFun (αfun t) (hα_src t)
      have h1 : (T.toOpenPartialHomeomorph (αfun t)).1 = segSub t := congr_arg Prod.fst h
      exact hproj.symm.trans h1
    refine ⟨{
      toFun := αfun
      continuous_toFun := hα_cont
      source' := by
        have hz_src : z ∈ T.source := T.mem_source.mpr (hB_sub_V hzB).1
        have h0 : segSub 0 = p z := Subtype.ext (by change (1 - (0 : ℝ)) • (p z).1 + (0 : ℝ) • (p y).1 = (p z).1; simp)
        change T.toOpenPartialHomeomorph.symm (segSub 0, (T y).2) = z
        rw [h0, ← hz2]
        have := T.proj_toFun z hz_src
        have hpair : (p z, (T z).2) = T.toOpenPartialHomeomorph z := Prod.ext this.symm rfl
        rw [hpair]; exact T.toOpenPartialHomeomorph.left_inv hz_src
      target' := by
        have hy_src : y ∈ T.source := T.mem_source.mpr hpyV.1
        have h1 : segSub 1 = p y := Subtype.ext (by change (1 - (1 : ℝ)) • (p z).1 + (1 : ℝ) • (p y).1 = (p y).1; simp)
        change T.toOpenPartialHomeomorph.symm (segSub 1, (T y).2) = y
        rw [h1]
        have := T.proj_toFun y hy_src
        have hpair : (p y, (T y).2) = T.toOpenPartialHomeomorph y := Prod.ext this.symm rfl
        rw [hpair]; exact T.toOpenPartialHomeomorph.left_inv hy_src
    }, fun t => by change p (αfun t) ∈ Wset; rw [hpα t]; exact (hB_sub_V (hseg_B t)).2⟩
  -- `p` restricted to each component is a bijection onto `Wset`.
  have hcomp_surj : ∀ C : Comp, ∀ x ∈ Wset, ∃ y : PW, compOf y = C ∧ p y.1 = x := by
    intro C x hx
    induction C using Quotient.ind with
    | _ y0 =>
      obtain ⟨γ, hγ⟩ := Wset_joined (p y0.1) x y0.2 hx
      let l := hp.liftPath γ.toContinuousMap y0.1 γ.source
      have hl_PW : ∀ t, l t ∈ PW := fun t => by
        change p (l t) ∈ Wset
        rw [show p (l t) = γ t from congr_fun (hp.liftPath_lifts _ _ _) t]
        exact hγ t
      refine ⟨⟨l 1, hl_PW 1⟩, ?_, ?_⟩
      · apply Quotient.sound
        let lp : Path y0.1 (l 1) := ⟨l, hp.liftPath_zero _ _ _, rfl⟩
        exact ⟨lp.symm, fun t => hl_PW (unitInterval.symm t)⟩
      · exact (congr_fun (hp.liftPath_lifts _ _ _) 1).trans γ.target
  have hcomp_inj : ∀ y₁ y₂ : PW, compOf y₁ = compOf y₂ → p y₁.1 = p y₂.1 → y₁ = y₂ := by
    intro y₁ y₂ hc hpeq
    obtain ⟨α, hα⟩ := Quotient.exact hc
    let γ : Path (p y₁.1) (p y₁.1) :=
      ⟨⟨fun t => p (α t), hp.continuous.comp α.continuous⟩,
        by simp [α.source], by simp [α.target, hpeq]⟩
    have hγW : ∀ t, γ t ∈ Wset := fun t => hα t
    have hhom := Wset_loop_homotopic_refl y₁.2 γ hγW
    have hlift_eq : hp.liftPath γ.toContinuousMap y₁.1 γ.source = α.toContinuousMap := by
      have := hp.eq_of_comp_eq (hp.liftPath γ.toContinuousMap y₁.1 γ.source).continuous
        α.continuous (hp.liftPath_lifts _ _ _) 0 (by rw [hp.liftPath_zero, α.source])
      ext t; exact congr_fun this t
    have hconst_eq : hp.liftPath (ContinuousMap.const I (p y₁.1)) y₁.1 rfl =
        ContinuousMap.const I y₁.1 := by
      have := hp.eq_of_comp_eq (hp.liftPath (ContinuousMap.const I (p y₁.1)) y₁.1 rfl).continuous
        continuous_const (hp.liftPath_lifts _ _ _) 0 (by exact hp.liftPath_zero (ContinuousMap.const I (p y₁.1)) y₁.1 rfl)
      ext t; exact congr_fun this t
    have h1 := hp.liftPath_apply_one_eq_of_homotopicRel hhom y₁.1 γ.source rfl
    rw [hlift_eq, hconst_eq] at h1
    apply Subtype.ext
    simpa [α.target] using h1.symm
  -- Build `Ybar = Y ⊕ Comp` and its topology
  let Ybar : Type := Y ⊕ Comp
  let isOpenBar : Set Ybar → Prop := fun S =>
    IsOpen (Sum.inl ⁻¹' S) ∧
    ∀ C : Comp, Sum.inr C ∈ S →
      ∃ B : Set S3minusS1, IsOpen B ∧ infPt ∈ B ∧ B ⊆ Uinf ∧
        ∀ y : PW, compOf y = C → (stereoHomeo (p y.1)).1 ∈ B → Sum.inl y.1 ∈ S
  let topYbar : TopologicalSpace Ybar := {
    IsOpen := isOpenBar
    isOpen_univ := ⟨isOpen_univ, fun _ _ => ⟨Uinf, Uinf_isOpen, infPt_mem_Uinf, subset_rfl,
      fun _ _ _ => trivial⟩⟩
    isOpen_inter := fun S T hS hT => ⟨hS.1.inter hT.1, fun C ⟨hCS, hCT⟩ => by
      obtain ⟨B1, hB1o, hB1i, hB1u, hB1⟩ := hS.2 C hCS
      obtain ⟨B2, hB2o, hB2i, hB2u, hB2⟩ := hT.2 C hCT
      exact ⟨B1 ∩ B2, hB1o.inter hB2o, ⟨hB1i, hB2i⟩, Set.inter_subset_left.trans hB1u,
        fun y hy ⟨hb1, hb2⟩ => ⟨hB1 y hy hb1, hB2 y hy hb2⟩⟩⟩
    isOpen_sUnion := fun Ss hSs => ⟨by
        rw [Set.preimage_sUnion]
        exact isOpen_biUnion fun S hS => (hSs S hS).1,
      fun C ⟨S, hS, hCS⟩ => by
        obtain ⟨B, hBo, hBi, hBu, hB⟩ := (hSs S hS).2 C hCS
        exact ⟨B, hBo, hBi, hBu, fun y hy hb => ⟨S, hS, hB y hy hb⟩⟩⟩
  }
  let pbar : Ybar → S3minusS1 := Sum.elim (fun y => (stereoHomeo (p y)).1) (fun _ => infPt)
  have hpbar_cont : Continuous pbar := by
    rw [continuous_def]
    intro O hO
    refine ⟨(continuous_subtype_val.comp (stereoHomeo.continuous.comp hp.continuous)).isOpen_preimage O hO,
      fun C hC => ⟨O ∩ Uinf, hO.inter Uinf_isOpen, ⟨hC, infPt_mem_Uinf⟩, Set.inter_subset_right,
        fun _ _ ⟨h1, _⟩ => h1⟩⟩
  have hι_cont : Continuous (Sum.inl : Y → Ybar) := by
    rw [continuous_def]; intro S hS; exact hS.1
  refine ⟨Ybar, topYbar, pbar, Sum.inl, ?_, hι_cont, Sum.inl_injective, fun _ => rfl⟩
  intro q
  by_cases hq : q = infPt
  · subst hq
    let _ : TopologicalSpace Comp := ⊥
    have _ : DiscreteTopology Comp := ⟨rfl⟩
    let invF : Uinf × Comp → pbar ⁻¹' Uinf := fun ⟨u, C⟩ =>
      if h : u.1 = infPt then ⟨Sum.inr C, infPt_mem_Uinf⟩
      else
        let x := stereoHomeo.symm ⟨u.1, h⟩
        have hxW : x ∈ Wset := (stereoHomeo_mem_Uinf_iff x).mp (by simp [x, u.2])
        let y := (hcomp_surj C x hxW).choose
        ⟨Sum.inl y.1, (stereoHomeo_mem_Uinf_iff _).mpr y.2⟩
    let fwdF : pbar ⁻¹' Uinf → Uinf × Comp := fun z =>
      match z with
      | ⟨Sum.inl y, hy⟩ =>
          (⟨(stereoHomeo (p y)).1, hy⟩, compOf ⟨y, (stereoHomeo_mem_Uinf_iff _).mp hy⟩)
      | ⟨Sum.inr C, _⟩ => (⟨infPt, infPt_mem_Uinf⟩, C)
    have hinv_fwd : ∀ z, invF (fwdF z) = z := by
      rintro ⟨y | C, hy⟩
      · apply Subtype.ext
        have hne : (stereoHomeo (p y)).1 ≠ infPt := (stereoHomeo (p y)).2
        simp only [fwdF, invF, hne, ↓reduceDIte]
        congr 1
        let x := stereoHomeo.symm ⟨(stereoHomeo (p y)).1, hne⟩
        have hxeq : x = p y := stereoHomeo.symm_apply_apply (p y)
        have hxW : x ∈ Wset := (stereoHomeo_mem_Uinf_iff x).mp (by rw [hxeq]; exact hy)
        have hspec := (hcomp_surj (compOf ⟨y, (stereoHomeo_mem_Uinf_iff _).mp hy⟩) x hxW).choose_spec
        exact congr_arg Subtype.val
          (hcomp_inj _ ⟨y, (stereoHomeo_mem_Uinf_iff _).mp hy⟩ hspec.1 (hspec.2.trans hxeq))
      · simp [fwdF, invF]
    have hfwd_inv : ∀ uC, fwdF (invF uC) = uC := by
      rintro ⟨u, C⟩
      by_cases h : u.1 = infPt
      · simp only [invF, h, ↓reduceDIte, fwdF]
        exact Prod.ext (Subtype.ext h.symm) rfl
      · simp only [invF, h, ↓reduceDIte, fwdF]
        let x := stereoHomeo.symm ⟨u.1, h⟩
        have hxW : x ∈ Wset := (stereoHomeo_mem_Uinf_iff x).mp (by simp [x, u.2])
        have hspec := (hcomp_surj C x hxW).choose_spec
        apply Prod.ext
        · apply Subtype.ext
          change (stereoHomeo (p _)).1 = u.1
          rw [hspec.2]; simp [x]
        · exact hspec.1
    have hfwd_cont : Continuous fwdF := by
      rw [continuous_def]
      intro W hW
      rw [isOpen_induced_iff]
      let S : Set Ybar := {z |
        match z with
        | Sum.inl y => ∃ hy : (stereoHomeo (p y)).1 ∈ Uinf,
            (⟨(stereoHomeo (p y)).1, hy⟩, compOf ⟨y, (stereoHomeo_mem_Uinf_iff _).mp hy⟩) ∈ W
        | Sum.inr C => (⟨infPt, infPt_mem_Uinf⟩, C) ∈ W}
      refine ⟨S, ⟨?_, ?_⟩, ?_⟩
      · change IsOpen {y : Y | ∃ hy : (stereoHomeo (p y)).1 ∈ Uinf,
          (⟨(stereoHomeo (p y)).1, hy⟩, compOf ⟨y, (stereoHomeo_mem_Uinf_iff _).mp hy⟩) ∈ W}
        rw [isOpen_iff_forall_mem_open]
        rintro y ⟨hy, hyW⟩
        let C := compOf ⟨y, (stereoHomeo_mem_Uinf_iff _).mp hy⟩
        have hslice : IsOpen {u : Uinf | (u, C) ∈ W} :=
          hW.preimage (continuous_id.prodMk continuous_const)
        obtain ⟨B, hBo, hB_eq⟩ := isOpen_induced_iff.mp hslice
        have hyB : (stereoHomeo (p y)).1 ∈ B := by
          have : (⟨(stereoHomeo (p y)).1, hy⟩ : Uinf) ∈ Subtype.val ⁻¹' B := by
            rw [hB_eq]; exact hyW
          exact this
        refine ⟨(fun y => (stereoHomeo (p y)).1) ⁻¹' (B ∩ Uinf) ∩
            {z : Y | ∃ hz : z ∈ PW, compOf ⟨z, hz⟩ = C}, ?_, ?_, ?_⟩
        · rintro z ⟨⟨hzB, hzU⟩, hzW, hzC⟩
          refine ⟨hzU, ?_⟩
          rw [show compOf ⟨z, (stereoHomeo_mem_Uinf_iff _).mp hzU⟩ = C from hzC]
          have : (⟨(stereoHomeo (p z)).1, hzU⟩ : Uinf) ∈ Subtype.val ⁻¹' B := hzB
          rw [hB_eq] at this; exact this
        · exact ((continuous_subtype_val.comp (stereoHomeo.continuous.comp hp.continuous)).isOpen_preimage
            _ (hBo.inter Uinf_isOpen)).inter (hcomp_open C)
        · exact ⟨⟨hyB, hy⟩, (stereoHomeo_mem_Uinf_iff _).mp hy, rfl⟩
      · intro C hCW
        have hslice : IsOpen {u : Uinf | (u, C) ∈ W} :=
          hW.preimage (continuous_id.prodMk continuous_const)
        obtain ⟨B, hBo, hB_eq⟩ := isOpen_induced_iff.mp hslice
        have hinfB : infPt ∈ B := by
          have : (⟨infPt, infPt_mem_Uinf⟩ : Uinf) ∈ Subtype.val ⁻¹' B := by
            rw [hB_eq]; exact hCW
          exact this
        refine ⟨B ∩ Uinf, hBo.inter Uinf_isOpen, ⟨hinfB, infPt_mem_Uinf⟩, Set.inter_subset_right,
          fun y hy ⟨hb, hu⟩ => ⟨hu, ?_⟩⟩
        rw [show compOf ⟨y.1, (stereoHomeo_mem_Uinf_iff _).mp hu⟩ = C from hy]
        have : (⟨(stereoHomeo (p y.1)).1, hu⟩ : Uinf) ∈ Subtype.val ⁻¹' B := hb
        rw [hB_eq] at this; exact this
      · ext ⟨y | C, hy⟩
        · change (∃ h : (stereoHomeo (p y)).1 ∈ Uinf, _) ↔ _
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hy, h⟩⟩
        · rfl
    have hinv_cont : Continuous invF := by
      rw [continuous_def]
      intro V hV
      obtain ⟨S, hS, hS_eq⟩ := isOpen_induced_iff.mp hV
      rw [isOpen_prod_iff]
      rintro u C huC
      have huC' : invF (u, C) ∈ Subtype.val ⁻¹' S := by rw [hS_eq]; exact huC
      by_cases h : u.1 = infPt
      · simp only [invF, h, ↓reduceDIte, Set.mem_preimage] at huC'
        obtain ⟨B, hBo, hBi, _, hB⟩ := hS.2 C huC'
        refine ⟨Subtype.val ⁻¹' B, {C}, hBo.preimage continuous_subtype_val, isOpen_discrete _,
          by show u.1 ∈ B; rw [h]; exact hBi, rfl, ?_⟩
        rintro ⟨v, D⟩ ⟨hvB, hD⟩
        have hDC : D = C := hD
        change invF (v, D) ∈ V
        rw [hDC, ← hS_eq]
        by_cases hv : v.1 = infPt
        · simp only [invF, hv, ↓reduceDIte, Set.mem_preimage]; exact huC'
        · simp only [invF, hv, ↓reduceDIte, Set.mem_preimage]
          let x := stereoHomeo.symm ⟨v.1, hv⟩
          have hxW : x ∈ Wset := (stereoHomeo_mem_Uinf_iff x).mp (by simp [x, v.2])
          have hspec := (hcomp_surj C x hxW).choose_spec
          apply hB _ hspec.1
          rw [hspec.2]; simp [x]; exact hvB
      · simp only [invF, h, ↓reduceDIte, Set.mem_preimage] at huC'
        let x := stereoHomeo.symm ⟨u.1, h⟩
        have hxW : x ∈ Wset := (stereoHomeo_mem_Uinf_iff x).mp (by simp [x, u.2])
        let y := (hcomp_surj C x hxW).choose
        have hy_spec := (hcomp_surj C x hxW).choose_spec
        let Gy : Set Y := Sum.inl ⁻¹' S ∩ {z : Y | ∃ hz : z ∈ PW, compOf ⟨z, hz⟩ = C}
        have hGy_open : IsOpen Gy := hS.1.inter (hcomp_open C)
        have hy_in_Gy : y.1 ∈ Gy := ⟨huC', y.2, hy_spec.1⟩
        have hImg_open : IsOpen (p '' Gy) := hp.isOpenMap Gy hGy_open
        let B : Set S3minusS1 :=
          {q | ∃ hq : q ≠ infPt, stereoHomeo.symm ⟨q, hq⟩ ∈ p '' Gy}
        have hB_open : IsOpen B := by
          obtain ⟨O, hOo, hO_eq⟩ := isOpen_induced_iff.mp (hImg_open.preimage stereoHomeo.symm.continuous)
          have hBeq : B = O ∩ {infPt}ᶜ := by
            ext q; simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
              Set.mem_singleton_iff]
            constructor
            · rintro ⟨hq, hmem⟩
              exact ⟨by
                have : (⟨q, hq⟩ : {q : S3minusS1 // q ≠ infPt}) ∈ Subtype.val ⁻¹' O := by
                  rw [hO_eq]; exact hmem
                exact this, hq⟩
            · rintro ⟨hOmem, hq⟩
              refine ⟨hq, ?_⟩
              have : (⟨q, hq⟩ : {q : S3minusS1 // q ≠ infPt}) ∈ Subtype.val ⁻¹' O := hOmem
              rw [hO_eq] at this; exact this
          rw [hBeq]; exact hOo.inter isOpen_compl_singleton
        have huB : u.1 ∈ B := ⟨h, ⟨y.1, hy_in_Gy, hy_spec.2⟩⟩
        refine ⟨Subtype.val ⁻¹' B, {C}, hB_open.preimage continuous_subtype_val, isOpen_discrete _,
          huB, rfl, ?_⟩
        rintro ⟨v, D⟩ ⟨hvB, hD⟩
        have hDC : D = C := hD
        obtain ⟨hv, z, ⟨hzS, hzW, hzC⟩, hzp⟩ := hvB
        change invF (v, D) ∈ V
        rw [hDC, ← hS_eq]
        simp only [invF, hv, ↓reduceDIte, Set.mem_preimage]
        let xv := stereoHomeo.symm ⟨v.1, hv⟩
        have hxvW : xv ∈ Wset := (stereoHomeo_mem_Uinf_iff xv).mp (by simp [xv, v.2])
        have hspec := (hcomp_surj C xv hxvW).choose_spec
        have heq : (hcomp_surj C xv hxvW).choose = ⟨z, hzW⟩ :=
          hcomp_inj _ ⟨z, hzW⟩ (hspec.1.trans hzC.symm) (hspec.2.trans hzp.symm)
        rw [heq]; exact hzS
    let H : pbar ⁻¹' Uinf ≃ₜ Uinf × Comp := {
      toFun := fwdF
      invFun := invF
      left_inv := hinv_fwd
      right_inv := hfwd_inv
      continuous_toFun := hfwd_cont
      continuous_invFun := hinv_cont
    }
    have hcov : IsEvenlyCovered pbar infPt Comp := ⟨inferInstance, Uinf, infPt_mem_Uinf, Uinf_isOpen,
      Uinf_isOpen.preimage hpbar_cont, H, by
        rintro ⟨y | C, hy⟩ <;> simp [H, fwdF, pbar]⟩
    exact hcov.to_isEvenlyCovered_preimage
  · let x := stereoHomeo.symm ⟨q, hq⟩
    obtain ⟨hdisc, V, hxV, hVo, hpVo, H, hH⟩ := hp x
    let V' : Set S3minusS1 := {r | ∃ hr : r ≠ infPt, stereoHomeo.symm ⟨r, hr⟩ ∈ V}
    have hV'_open : IsOpen V' := by
      obtain ⟨O, hOo, hO_eq⟩ := isOpen_induced_iff.mp (hVo.preimage stereoHomeo.symm.continuous)
      have heq : V' = O ∩ {infPt}ᶜ := by
        ext r; simp only [V', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hr, hmem⟩
          exact ⟨by
            have : (⟨r, hr⟩ : {r : S3minusS1 // r ≠ infPt}) ∈ Subtype.val ⁻¹' O := by
              rw [hO_eq]; exact hmem
            exact this, hr⟩
        · rintro ⟨hOmem, hr⟩
          refine ⟨hr, ?_⟩
          have : (⟨r, hr⟩ : {r : S3minusS1 // r ≠ infPt}) ∈ Subtype.val ⁻¹' O := hOmem
          rw [hO_eq] at this; exact this
      rw [heq]; exact hOo.inter isOpen_compl_singleton
    have hqV' : q ∈ V' := ⟨hq, hxV⟩
    have hpbarV'_open : IsOpen (pbar ⁻¹' V') := hV'_open.preimage hpbar_cont
    have hsymm_eq : ∀ y : Y, stereoHomeo.symm ⟨(stereoHomeo (p y)).1, (stereoHomeo (p y)).2⟩ = p y :=
      fun y => stereoHomeo.symm_apply_apply (p y)
    let fwd : pbar ⁻¹' V' → V' × ↥(p ⁻¹' {x}) := fun z =>
      match z with
      | ⟨Sum.inl y, hy⟩ =>
          have hyV : p y ∈ V := by
            have hm : stereoHomeo.symm ⟨(stereoHomeo (p y)).1, (stereoHomeo (p y)).2⟩ ∈ V := hy.2
            rwa [hsymm_eq y] at hm
          (⟨(stereoHomeo (p y)).1, hy⟩, (H ⟨y, hyV⟩).2)
      | ⟨Sum.inr _, hy⟩ => absurd rfl hy.1
    let inv : V' × ↥(p ⁻¹' {x}) → pbar ⁻¹' V' := fun ⟨r, i⟩ =>
      ⟨Sum.inl (H.symm (⟨stereoHomeo.symm ⟨r.1, r.2.1⟩, r.2.2⟩, i)).1, by
        have hpeq : p (H.symm (⟨stereoHomeo.symm ⟨r.1, r.2.1⟩, r.2.2⟩, i)).1 =
            stereoHomeo.symm ⟨r.1, r.2.1⟩ := by
          have h1 := hH (H.symm (⟨stereoHomeo.symm ⟨r.1, r.2.1⟩, r.2.2⟩, i))
          rw [H.apply_symm_apply] at h1
          exact h1.symm
        refine ⟨(stereoHomeo _).2, ?_⟩
        change stereoHomeo.symm ⟨(stereoHomeo (p _)).1, _⟩ ∈ V
        rw [hsymm_eq, hpeq]; exact r.2.2⟩
    let H' : pbar ⁻¹' V' ≃ₜ V' × ↥(p ⁻¹' {x}) := {
      toFun := fwd
      invFun := inv
      left_inv := by
        rintro ⟨y | C, hy⟩
        · apply Subtype.ext; simp only [fwd, inv]
          congr 1
          have hyV : p y ∈ V := by
            have hm : stereoHomeo.symm ⟨(stereoHomeo (p y)).1, (stereoHomeo (p y)).2⟩ ∈ V := hy.2
            rwa [hsymm_eq y] at hm
          have h1 : (⟨stereoHomeo.symm ⟨(stereoHomeo (p y)).1, hy.1⟩, hy.2⟩ : V) =
              (H ⟨y, hyV⟩).1 := Subtype.ext (by
                change stereoHomeo.symm ⟨(stereoHomeo (p y)).1, hy.1⟩ = ((H ⟨y, hyV⟩).1).1
                rw [hsymm_eq y, hH ⟨y, hyV⟩])
          rw [h1]; exact congr_arg Subtype.val (H.symm_apply_apply ⟨y, hyV⟩)
        · exact absurd rfl hy.1
      right_inv := by
        rintro ⟨r, i⟩
        simp only [inv, fwd]
        have hpeq : p (H.symm (⟨stereoHomeo.symm ⟨r.1, r.2.1⟩, r.2.2⟩, i)).1 =
            stereoHomeo.symm ⟨r.1, r.2.1⟩ := by
          have h1 := hH (H.symm (⟨stereoHomeo.symm ⟨r.1, r.2.1⟩, r.2.2⟩, i))
          rw [H.apply_symm_apply] at h1
          exact h1.symm
        apply Prod.ext
        · apply Subtype.ext; change (stereoHomeo (p _)).1 = r.1
          rw [hpeq]; exact congr_arg Subtype.val (stereoHomeo.apply_symm_apply ⟨r.1, r.2.1⟩)
        · dsimp only [inv, fwd]
          have h2 : (⟨(H.symm (⟨stereoHomeo.symm ⟨r.1, r.2.1⟩, r.2.2⟩, i)).1, _⟩ : p ⁻¹' V) =
              H.symm (⟨stereoHomeo.symm ⟨r.1, r.2.1⟩, r.2.2⟩, i) := Subtype.ext rfl
          exact congr_arg Prod.snd (H.apply_symm_apply (⟨stereoHomeo.symm ⟨r.1, r.2.1⟩, r.2.2⟩, i))
      continuous_toFun := by
        rw [continuous_def]; intro W hW
        rw [isOpen_induced_iff]
        let S : Set Ybar := {z | match z with
          | Sum.inl y => ∃ hy : p y ∈ V,
              (⟨(stereoHomeo (p y)).1, ⟨(stereoHomeo (p y)).2, by
                  rw [hsymm_eq y]; exact hy⟩⟩,
                (H ⟨y, hy⟩).2) ∈ W
          | Sum.inr _ => False}
        refine ⟨S, ⟨?_, fun _ h => h.elim⟩, ?_⟩
        · change IsOpen {y : Y | ∃ hy : p y ∈ V,
            (⟨(stereoHomeo (p y)).1, ⟨(stereoHomeo (p y)).2, by
                rw [hsymm_eq y]; exact hy⟩⟩,
              (H ⟨y, hy⟩).2) ∈ W}
          let g : p ⁻¹' V → V' × ↥(p ⁻¹' {x}) := fun y =>
            (⟨(stereoHomeo (p y.1)).1, ⟨(stereoHomeo (p y.1)).2, by
                rw [hsymm_eq y.1]; exact y.2⟩⟩, (H y).2)
          have hg_cont : Continuous g :=
            Continuous.prodMk
              (Continuous.subtype_mk
                (continuous_subtype_val.comp (stereoHomeo.continuous.comp
                  (hp.continuous.comp continuous_subtype_val))) _)
              (continuous_snd.comp H.continuous)
          obtain ⟨O, hOo, hO_eq⟩ := isOpen_induced_iff.mp (hW.preimage hg_cont)
          have heq : {y : Y | ∃ hy : p y ∈ V, g ⟨y, hy⟩ ∈ W} = O ∩ p ⁻¹' V := by
            ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
            constructor
            · rintro ⟨hy, hg⟩
              exact ⟨by
                have : (⟨y, hy⟩ : p ⁻¹' V) ∈ Subtype.val ⁻¹' O := by rw [hO_eq]; exact hg
                exact this, hy⟩
            · rintro ⟨hOy, hy⟩
              refine ⟨hy, ?_⟩
              have : (⟨y, hy⟩ : p ⁻¹' V) ∈ Subtype.val ⁻¹' O := hOy
              rw [hO_eq] at this; exact this
          rw [heq]; exact hOo.inter hpVo
        · ext ⟨y | C, hy⟩
          · have hyV : p y ∈ V := by
              have hm : stereoHomeo.symm ⟨(stereoHomeo (p y)).1, (stereoHomeo (p y)).2⟩ ∈ V := hy.2
              rwa [hsymm_eq y] at hm
            simp [S, fwd, hyV]
          · exact (hy.1 rfl).elim
      continuous_invFun := by
        apply Continuous.subtype_mk
        refine hι_cont.comp (continuous_subtype_val.comp (H.symm.continuous.comp ?_))
        refine Continuous.prodMk ?_ continuous_snd
        apply Continuous.subtype_mk
        exact stereoHomeo.symm.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) fun p => p.1.2.1)
    }
    have hcov : IsEvenlyCovered pbar q ↥(p ⁻¹' {x}) :=
      ⟨hdisc, V', hqV', hV'_open, hpbarV'_open, H', by
        rintro ⟨y | C, hy⟩
        · rfl
        · exact absurd rfl hy.1⟩
    exact hcov.to_isEvenlyCovered_preimage

/-! ### Section 3: Universal cover of `S3minusS1` and commuting loops -/

private abbrev Disk := {z : ℂ // ‖z‖ < 1}

private lemma circle_exp_isCoveringMap : IsCoveringMap (fun θ : ℝ => Circle.exp θ) :=
  Circle.isCoveringMap_exp

private lemma isCoveringMap_prod_id {A E X : Type*} [TopologicalSpace A]
    [TopologicalSpace E] [TopologicalSpace X] {f : E → X} (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map (id : A → A) f) := by
  intro ⟨a, x⟩
  obtain ⟨hdisc, U, hxU, hUo, hfUo, H, hH⟩ := hf x
  let SU : Set (A × X) := (Set.univ : Set A) ×ˢ U
  let fwd : Prod.map (id : A → A) f ⁻¹' SU → SU × ↥(f ⁻¹' {x}) :=
    fun z => (⟨(z.1.1, f z.1.2), trivial, z.2.2⟩, (H ⟨z.1.2, z.2.2⟩).2)
  let inv : SU × ↥(f ⁻¹' {x}) → Prod.map (id : A → A) f ⁻¹' SU :=
    fun w => ⟨(w.1.1.1, (H.symm (⟨w.1.1.2, w.1.2.2⟩, w.2)).1), trivial, (H.symm (⟨w.1.1.2, w.1.2.2⟩, w.2)).2⟩
  let H' : Prod.map (id : A → A) f ⁻¹' SU ≃ₜ SU × ↥(f ⁻¹' {x}) := {
    toFun := fwd
    invFun := inv
    left_inv := fun z => by
      apply Subtype.ext
      dsimp only [fwd, inv]
      refine Prod.ext rfl ?_
      have h1 : (⟨f z.1.2, z.2.2⟩ : U) = (H ⟨z.1.2, z.2.2⟩).1 := Subtype.ext (hH ⟨z.1.2, z.2.2⟩).symm
      rw [h1]; exact congr_arg Subtype.val (H.symm_apply_apply ⟨z.1.2, z.2.2⟩)
    right_inv := fun w => by
      dsimp only [fwd, inv]
      have h1 := hH (H.symm (⟨w.1.1.2, w.1.2.2⟩, w.2))
      rw [H.apply_symm_apply] at h1
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext rfl h1.symm
      · change (H (H.symm (⟨w.1.1.2, w.1.2.2⟩, w.2))).2 = w.2
        exact congr_arg Prod.snd (H.apply_symm_apply (⟨w.1.1.2, w.1.2.2⟩, w.2))
    continuous_toFun := by
      have hc1 : Continuous fun z : Prod.map (id : A → A) f ⁻¹' SU => z.1.1 :=
        continuous_fst.comp continuous_subtype_val
      have hc2 : Continuous fun z : Prod.map (id : A → A) f ⁻¹' SU => z.1.2 :=
        continuous_snd.comp continuous_subtype_val
      exact ((hc1.prodMk (hf.continuous.comp hc2)).subtype_mk _).prodMk
        (continuous_snd.comp (H.continuous.comp (hc2.subtype_mk _)))
    continuous_invFun := by
      have hc1 : Continuous fun w : SU × ↥(f ⁻¹' {x}) => w.1.1.1 :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
      have hc2 : Continuous fun w : SU × ↥(f ⁻¹' {x}) => w.1.1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
      have hU : Continuous fun w : SU × ↥(f ⁻¹' {x}) => (⟨w.1.1.2, w.1.2.2⟩ : U) :=
        hc2.subtype_mk (fun w => w.1.2.2)
      exact (hc1.prodMk (continuous_subtype_val.comp (H.symm.continuous.comp
        (hU.prodMk continuous_snd)))).subtype_mk _
  }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨hdisc, SU, ⟨trivial, hxU⟩, isOpen_univ.prod hUo,
      isOpen_univ.prod hfUo, H', fun _ => rfl⟩

private noncomputable def diskCircleHomeo : Disk × Circle ≃ₜ S3minusS1 where
  toFun := fun ⟨z, w⟩ =>
    ⟨(z.1, (Real.sqrt (1 - ‖z.1‖ ^ 2) : ℂ) * (w : ℂ)), by
      have hz : ‖z.1‖ ^ 2 ≤ 1 := by nlinarith [z.2, norm_nonneg z.1]
      have hpos : 0 ≤ 1 - ‖z.1‖ ^ 2 := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        show ‖(w : ℂ)‖ = 1 from w.norm_coe, mul_one, Real.sq_sqrt hpos]
      ring,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr
      (by nlinarith [z.2, norm_nonneg z.1])))) w.coe_ne_zero⟩
  invFun p :=
    (⟨p.1.1, by
        have hpos : 0 < ‖p.1.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr p.2.2)
        have hsq : ‖p.1.1‖ ^ 2 < 1 := by linarith [p.2.1]
        nlinarith [norm_nonneg p.1.1]⟩,
     ⟨p.1.2 / (‖p.1.2‖ : ℂ), by
        change p.1.2 / (‖p.1.2‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr p.2.2), div_self (norm_ne_zero_iff.mpr p.2.2)]⟩)
  left_inv := by
    rintro ⟨z, w⟩
    have hpos : 0 < 1 - ‖z.1‖ ^ 2 := by nlinarith [z.2, norm_nonneg z.1]
    have hsqrt_pos : 0 < Real.sqrt (1 - ‖z.1‖ ^ 2) := Real.sqrt_pos.mpr hpos
    apply Prod.ext
    · exact Subtype.ext rfl
    · apply Subtype.ext
      change ((Real.sqrt (1 - ‖z.1‖ ^ 2) : ℂ) * (w : ℂ)) /
        (‖(Real.sqrt (1 - ‖z.1‖ ^ 2) : ℂ) * (w : ℂ)‖ : ℂ) = (w : ℂ)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos,
        show ‖(w : ℂ)‖ = 1 from w.norm_coe, mul_one,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt_pos))]
  right_inv := by
    rintro ⟨⟨z, u⟩, hnorm, hu⟩
    have hsqrt : Real.sqrt (1 - ‖z‖ ^ 2) = ‖u‖ := by
      have : 1 - ‖z‖ ^ 2 = ‖u‖ ^ 2 := by linarith
      rw [this, Real.sqrt_sq (norm_nonneg u)]
    apply Subtype.ext; dsimp only; refine Prod.ext rfl ?_
    change (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) * (u / (‖u‖ : ℂ)) = u
    rw [hsqrt, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))]
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk (continuous_subtype_val.comp continuous_fst) ?_
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_subtype_val.comp continuous_fst).norm.pow 2)))).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _) ?_
    apply Continuous.subtype_mk
    exact (continuous_snd.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val).norm)
      (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr p.2.2))

private lemma s3minusS1_loops_comm {b : S3minusS1} (γ₁ γ₂ : Path b b) :
    (γ₁.trans γ₂).toContinuousMap.HomotopicRel (γ₂.trans γ₁).toContinuousMap {0, 1} := by
  let q : Disk × ℝ → S3minusS1 := diskCircleHomeo ∘ Prod.map id (fun θ : ℝ => Circle.exp θ)
  have hq : IsCoveringMap q :=
    (isCoveringMap_prod_id circle_exp_isCoveringMap).homeomorph_comp diskCircleHomeo
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, Circle.exp θ₀ = (diskCircleHomeo.symm b).2 := by
    use Complex.arg ((diskCircleHomeo.symm b).2 : ℂ)
    apply Subtype.ext
    change Complex.exp (Complex.arg ((diskCircleHomeo.symm b).2 : ℂ) * Complex.I) =
      ((diskCircleHomeo.symm b).2 : ℂ)
    have := Complex.norm_mul_exp_arg_mul_I ((diskCircleHomeo.symm b).2 : ℂ)
    rw [show ‖((diskCircleHomeo.symm b).2 : ℂ)‖ = 1 from (diskCircleHomeo.symm b).2.norm_coe,
      Complex.ofReal_one, one_mul] at this
    exact this
  let d₀ : Disk × ℝ := ((diskCircleHomeo.symm b).1, θ₀)
  have hd₀ : q d₀ = b := by
    change diskCircleHomeo ((diskCircleHomeo.symm b).1, Circle.exp θ₀) = b
    rw [hθ₀]; simp
  let α₁ := hq.liftPath γ₁.toContinuousMap d₀ (γ₁.source.trans hd₀.symm)
  let α₂ := hq.liftPath γ₂.toContinuousMap d₀ (γ₂.source.trans hd₀.symm)
  have hshift_eq : ∀ d : Disk × ℝ, q d = q d₀ →
      ∃ n : ℤ, d = (d₀.1, d₀.2 + n * (2 * π)) := by
    intro d hd
    have hprod : (d.1, Circle.exp d.2) = (d₀.1, Circle.exp d₀.2) := diskCircleHomeo.injective hd
    have hz : d.1 = d₀.1 := (Prod.mk.inj hprod).1
    have hexp : Circle.exp d.2 = Circle.exp d₀.2 := (Prod.mk.inj hprod).2
    have hcexp : Complex.exp ((d.2 - d₀.2 : ℝ) * Complex.I) = 1 := by
      have h1 : Complex.exp (d.2 * Complex.I) = Complex.exp (d₀.2 * Complex.I) :=
        congr_arg Subtype.val hexp
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1,
        div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hcexp
    refine ⟨n, Prod.ext hz ?_⟩
    have hre : d.2 - d₀.2 = (n : ℝ) * (2 * π) := by
      have him := congr_arg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im] at him
      have hmul : (n : ℝ) * (2 * π) = d.2 - d₀.2 := by
        simpa [Complex.mul_im, mul_assoc] using him.symm
      linarith
    linarith
  have hq1 : q (α₁ 1) = q d₀ := by
    rw [show q (α₁ 1) = γ₁ 1 from congr_fun (hq.liftPath_lifts _ _ _) 1, γ₁.target, hd₀]
  have hq2 : q (α₂ 1) = q d₀ := by
    rw [show q (α₂ 1) = γ₂ 1 from congr_fun (hq.liftPath_lifts _ _ _) 1, γ₂.target, hd₀]
  obtain ⟨n₁, hn₁⟩ := hshift_eq (α₁ 1) hq1
  obtain ⟨n₂, hn₂⟩ := hshift_eq (α₂ 1) hq2
  let shift : ℤ → Disk × ℝ → Disk × ℝ := fun n d => (d.1, d.2 + n * (2 * π))
  have hq_shift : ∀ n d, q (shift n d) = q d := by
    intro n d
    change diskCircleHomeo (d.1, Circle.exp (d.2 + n * (2 * π))) = diskCircleHomeo (d.1, Circle.exp d.2)
    congr 2; apply Subtype.ext
    change Complex.exp ((d.2 + (n : ℝ) * (2 * π) : ℝ) * Complex.I) = Complex.exp (d.2 * Complex.I)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have : Complex.exp (((n : ℝ) * (2 * π) : ℝ) * Complex.I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    rw [this, mul_one]
  let p₁ : Path d₀ (α₁ 1) := ⟨α₁, hq.liftPath_zero _ _ _, rfl⟩
  let p₂ : Path d₀ (α₂ 1) := ⟨α₂, hq.liftPath_zero _ _ _, rfl⟩
  let p₂' : Path (α₁ 1) (shift n₁ (α₂ 1)) :=
    ⟨⟨fun t => shift n₁ (α₂ t),
      (continuous_fst.comp α₂.continuous).prodMk ((continuous_snd.comp α₂.continuous).add continuous_const)⟩,
      by change shift n₁ (α₂ 0) = α₁ 1; rw [hq.liftPath_zero, hn₁], rfl⟩
  let p₁' : Path (α₂ 1) (shift n₂ (α₁ 1)) :=
    ⟨⟨fun t => shift n₂ (α₁ t),
      (continuous_fst.comp α₁.continuous).prodMk ((continuous_snd.comp α₁.continuous).add continuous_const)⟩,
      by change shift n₂ (α₁ 0) = α₂ 1; rw [hq.liftPath_zero, hn₂], rfl⟩
  let β₁ : Path d₀ (shift n₁ (α₂ 1)) := p₁.trans p₂'
  let β₂ : Path d₀ (shift n₂ (α₁ 1)) := p₂.trans p₁'
  have hend : shift n₁ (α₂ 1) = shift n₂ (α₁ 1) := by
    rw [hn₁, hn₂]; dsimp only [shift]; ext <;> [rfl; ring]
  have hdisk_lt : ∀ (s : I) (z₁ z₂ : Disk),
      ‖(1 - (s : ℝ)) • z₁.1 + (s : ℝ) • z₂.1‖ < 1 := by
    intro s z₁ z₂
    calc ‖(1 - (s : ℝ)) • z₁.1 + (s : ℝ) • z₂.1‖
        ≤ (1 - (s : ℝ)) * ‖z₁.1‖ + (s : ℝ) * ‖z₂.1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [s.2.2]), abs_of_nonneg s.2.1]
      _ < (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 := by
          by_cases hs : (s : ℝ) = 0
          · rw [hs]; linarith [z₁.2]
          · have hpos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
            nlinarith [z₁.2, z₂.2, s.2.2]
      _ = 1 := by ring
  let Hdisk : I × I → Disk × ℝ := fun p =>
    (⟨(1 - (p.1 : ℝ)) • (β₁ p.2).1.1 + (p.1 : ℝ) • (β₂ p.2).1.1,
        hdisk_lt p.1 (β₁ p.2).1 (β₂ p.2).1⟩,
     (1 - (p.1 : ℝ)) * (β₁ p.2).2 + (p.1 : ℝ) * (β₂ p.2).2)
  have hHdisk_cont : Continuous Hdisk := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_fst.comp (β₁.continuous.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (continuous_fst.comp (β₂.continuous.comp continuous_snd))))
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_snd.comp (β₁.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_snd.comp (β₂.continuous.comp continuous_snd)))
  have hqβ₁ : ∀ t, q (β₁ t) = (γ₁.trans γ₂) t := by
    intro t
    change q (if (t : ℝ) ≤ 1 / 2 then α₁ _ else shift n₁ (α₂ _)) =
      if (t : ℝ) ≤ 1 / 2 then γ₁ _ else γ₂ _
    split_ifs
    · exact congr_fun (hq.liftPath_lifts _ _ _) _
    · rw [hq_shift]; exact congr_fun (hq.liftPath_lifts _ _ _) _
  have hqβ₂ : ∀ t, q (β₂ t) = (γ₂.trans γ₁) t := by
    intro t
    change q (if (t : ℝ) ≤ 1 / 2 then α₂ _ else shift n₂ (α₁ _)) =
      if (t : ℝ) ≤ 1 / 2 then γ₂ _ else γ₁ _
    split_ifs
    · exact congr_fun (hq.liftPath_lifts _ _ _) _
    · rw [hq_shift]; exact congr_fun (hq.liftPath_lifts _ _ _) _
  refine ⟨{
    toFun := fun p => q (Hdisk p)
    continuous_toFun := hq.continuous.comp hHdisk_cont
    map_zero_left := fun t => by
      have : Hdisk (0, t) = β₁ t := Prod.ext (Subtype.ext (by simp [Hdisk])) (by simp [Hdisk])
      change q (Hdisk (0, t)) = (γ₁.trans γ₂) t
      rw [this, hqβ₁]
    map_one_left := fun t => by
      have : Hdisk (1, t) = β₂ t := Prod.ext (Subtype.ext (by simp [Hdisk])) (by simp [Hdisk])
      change q (Hdisk (1, t)) = (γ₂.trans γ₁) t
      rw [this, hqβ₂]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · have h0eq : Hdisk (s, 0) = β₁ 0 := by
          dsimp only [Hdisk]
          rw [show β₂ 0 = β₁ 0 by rw [β₁.source, β₂.source]]
          apply Prod.ext
          · apply Subtype.ext; simp only [← add_smul, sub_add_cancel, one_smul]
          · ring
        change q (Hdisk (s, 0)) = (γ₁.trans γ₂) 0
        rw [h0eq, hqβ₁]
      · have h1eq : Hdisk (s, 1) = β₁ 1 := by
          dsimp only [Hdisk]
          rw [show β₂ 1 = β₁ 1 by rw [β₁.target, β₂.target, hend]]
          apply Prod.ext
          · apply Subtype.ext; simp only [← add_smul, sub_add_cancel, one_smul]
          · ring
        change q (Hdisk (s, 1)) = (γ₁.trans γ₂) 1
        rw [h1eq, hqβ₁]
  }⟩

end UnknotAbelianAux

/-- Main theorem matching `UnknotInterface.lean` verbatim. -/
theorem unknot_covering_comm : UnknotCoveringCommProp := by
  intro K hK Y _ p hp x₀ γ₁ γ₂ y₀ l₁ l₂ hpy0 hl10 hl20 hl1 hl2
  obtain ⟨h, _, _, _, himg⟩ := hK
  let φ : E3I ≃ₜ E3I := h ⟨1, by simp⟩
  have hmem_iff : ∀ x : E3I, φ x ∈ roundCircleIᶜ ↔ x ∈ Kᶜ := by
    intro x
    simp only [Set.mem_compl_iff]
    constructor
    · intro hx hxK; exact hx (himg ▸ ⟨x, hxK, rfl⟩)
    · intro hx hxR
      rw [← himg] at hxR
      obtain ⟨x', hx', heq⟩ := hxR
      exact hx (φ.injective heq ▸ hx')
  let ψ : ↥(Kᶜ) ≃ₜ ↥(roundCircleIᶜ) := {
    toFun := fun x => ⟨φ x.1, (hmem_iff x.1).mpr x.2⟩
    invFun := fun y => ⟨φ.symm y.1, (hmem_iff (φ.symm y.1)).mp (by simp [y.2])⟩
    left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
    continuous_toFun := Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk (φ.symm.continuous.comp continuous_subtype_val) _
  }
  let p' : Y → ↥(roundCircleIᶜ) := ψ ∘ p
  have hp' : IsCoveringMap p' := hp.homeomorph_comp ψ
  obtain ⟨Ybar, topYbar, pbar, ι, hpbar, hι_cont, hι_inj, hpbar_ι⟩ :=
    UnknotAbelianAux.exists_covering_extension hp'
  let _ : TopologicalSpace Ybar := topYbar
  let emb : ↥(roundCircleIᶜ) → UnknotAbelianAux.S3minusS1 :=
    fun x => (UnknotAbelianAux.stereoHomeo x).1
  have hemb_cont : Continuous emb :=
    continuous_subtype_val.comp UnknotAbelianAux.stereoHomeo.continuous
  let η₁ : Path (emb (ψ x₀)) (emb (ψ x₀)) :=
    γ₁.map (hemb_cont.comp ψ.continuous)
  let η₂ : Path (emb (ψ x₀)) (emb (ψ x₀)) :=
    γ₂.map (hemb_cont.comp ψ.continuous)
  have hhom := UnknotAbelianAux.s3minusS1_loops_comm η₁ η₂
  have hpbar_y0 : pbar (ι y₀) = emb (ψ x₀) := by rw [hpbar_ι]; simp [p', emb, hpy0]
  have hη1_0 : (η₁.trans η₂).toContinuousMap 0 = pbar (ι y₀) :=
    (η₁.trans η₂).source.trans hpbar_y0.symm
  have hη2_0 : (η₂.trans η₁).toContinuousMap 0 = pbar (ι y₀) :=
    (η₂.trans η₁).source.trans hpbar_y0.symm
  have hιl1_lifts : pbar ∘ (ι ∘ l₁) = (η₁.trans η₂).toContinuousMap := by
    funext t
    simp only [Function.comp_apply, hpbar_ι, p', hl1 t]
    show emb (ψ ((γ₁.trans γ₂) t)) = (η₁.trans η₂) t
    change emb (ψ (if (t : ℝ) ≤ 1 / 2 then γ₁ _ else γ₂ _)) =
      if (t : ℝ) ≤ 1 / 2 then emb (ψ (γ₁ _)) else emb (ψ (γ₂ _))
    split_ifs <;> rfl
  have hιl2_lifts : pbar ∘ (ι ∘ l₂) = (η₂.trans η₁).toContinuousMap := by
    funext t
    simp only [Function.comp_apply, hpbar_ι, p', hl2 t]
    show emb (ψ ((γ₂.trans γ₁) t)) = (η₂.trans η₁) t
    change emb (ψ (if (t : ℝ) ≤ 1 / 2 then γ₂ _ else γ₁ _)) =
      if (t : ℝ) ≤ 1 / 2 then emb (ψ (γ₂ _)) else emb (ψ (γ₁ _))
    split_ifs <;> rfl
  have heq1 : hpbar.liftPath (η₁.trans η₂).toContinuousMap (ι y₀) hη1_0 =
      (⟨ι ∘ l₁, hι_cont.comp l₁.continuous⟩ : C(I, Ybar)) := by
    have hl1_0 : (η₁.trans η₂).toContinuousMap 0 = pbar ((ι ∘ l₁) 0) :=
      hη1_0.trans (congr_arg (fun y => pbar (ι y)) hl10.symm)
    have huniq := hpbar.eq_of_comp_eq (hpbar.liftPath (η₁.trans η₂).toContinuousMap (ι y₀) hη1_0).continuous
      (hι_cont.comp l₁.continuous) ((hpbar.liftPath_lifts _ _ _).trans hιl1_lifts.symm) 0
      (by
        rw [hpbar.liftPath_zero]
        exact congr_arg ι hl10.symm)
    ext t; exact congr_fun huniq t
  have heq2 : hpbar.liftPath (η₂.trans η₁).toContinuousMap (ι y₀) hη2_0 =
      (⟨ι ∘ l₂, hι_cont.comp l₂.continuous⟩ : C(I, Ybar)) := by
    have huniq := hpbar.eq_of_comp_eq (hpbar.liftPath (η₂.trans η₁).toContinuousMap (ι y₀) hη2_0).continuous
      (hι_cont.comp l₂.continuous) ((hpbar.liftPath_lifts _ _ _).trans hιl2_lifts.symm) 0
      (by
        rw [hpbar.liftPath_zero]
        exact congr_arg ι hl20.symm)
    ext t; exact congr_fun huniq t
  have h1 := hpbar.liftPath_apply_one_eq_of_homotopicRel hhom (ι y₀) hη1_0 hη2_0
  rw [heq1, heq2] at h1
  exact hι_inj h1

end Proof2310

end UnknotPart

section BandAndFoxPart

open scoped ContDiff
open Real MeasureTheory intervalIntegral

namespace Proof2310

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def strip : Set (E 2) := {x | x 1 ∈ Set.Icc (0 : ℝ) 1}

def sameStripOrbit (L : ℝ) (x y : E 2) : Prop :=
  ∃ m : ℤ, y 0 = x 0 + (m : ℝ) * L ∧
    y 1 = if Even m then x 1 else 1 - x 1

def isPaperBand (L : ℝ) (f : E 2 → E 3) : Prop :=
  ContDiffOn ℝ ∞ f strip ∧
    (∀ x ∈ strip, ∃ D : E 2 →L[ℝ] E 3,
      HasFDerivWithinAt f D strip x ∧ ∀ v : E 2, ‖D v‖ = ‖v‖) ∧
    ∀ x ∈ strip, ∀ y ∈ strip, f x = f y ↔ sameStripOrbit L x y

def bandBoundary (f : E 2 → E 3) : Set (E 3) := f '' {x | x 1 = 0}

/-! ## Section 1: The smooth unit-speed fold profile -/

lemma smoothTransition_one_sub (u : ℝ) :
    Real.smoothTransition (1 - u) = 1 - Real.smoothTransition u := by
  have hd : 0 < expNegInvGlue u + expNegInvGlue (1 - u) :=
    Real.smoothTransition.pos_denom u
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel]
  have hd' : expNegInvGlue (1 - u) + expNegInvGlue u ≠ 0 := by linarith
  field_simp [hd.ne', hd']
  ring

def profTheta (u : ℝ) : ℝ := π * Real.smoothTransition u

def profX (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, Real.cos (profTheta t)

def profY (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, Real.sin (profTheta t)

def profEta : ℝ := profY 1

lemma contDiff_profTheta : ContDiff ℝ ∞ profTheta :=
  contDiff_const.mul (Real.smoothTransition.contDiff : ContDiff ℝ ∞ _)

lemma cont_cos_profTheta : Continuous (fun t => Real.cos (profTheta t)) :=
  Real.continuous_cos.comp contDiff_profTheta.continuous

lemma cont_sin_profTheta : Continuous (fun t => Real.sin (profTheta t)) :=
  Real.continuous_sin.comp contDiff_profTheta.continuous

lemma profTheta_of_nonpos {u : ℝ} (hu : u ≤ 0) : profTheta u = 0 := by
  simp [profTheta, Real.smoothTransition.zero_of_nonpos hu]

lemma profTheta_of_one_le {u : ℝ} (hu : 1 ≤ u) : profTheta u = π := by
  simp [profTheta, Real.smoothTransition.one_of_one_le hu]

lemma profTheta_one_sub (u : ℝ) : profTheta (1 - u) = π - profTheta u := by
  unfold profTheta; rw [smoothTransition_one_sub]; ring

lemma profTheta_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < profTheta u :=
  mul_pos Real.pi_pos (Real.smoothTransition.pos_of_pos hu)

lemma profTheta_lt_pi_of_lt_one {u : ℝ} (hu : u < 1) : profTheta u < π := by
  unfold profTheta
  have hlt : Real.smoothTransition u < 1 := Real.smoothTransition.lt_one_of_lt_one hu
  nlinarith [Real.pi_pos]

lemma hasDerivAt_profX (u : ℝ) : HasDerivAt profX (Real.cos (profTheta u)) u :=
  intervalIntegral.integral_hasDerivAt_right
    (cont_cos_profTheta.intervalIntegrable _ _)
    (cont_cos_profTheta.stronglyMeasurableAtFilter volume (nhds u))
    cont_cos_profTheta.continuousAt

lemma hasDerivAt_profY (u : ℝ) : HasDerivAt profY (Real.sin (profTheta u)) u :=
  intervalIntegral.integral_hasDerivAt_right
    (cont_sin_profTheta.intervalIntegrable _ _)
    (cont_sin_profTheta.stronglyMeasurableAtFilter volume (nhds u))
    cont_sin_profTheta.continuousAt

lemma contDiff_profX : ContDiff ℝ ∞ profX := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (hasDerivAt_profX u).differentiableAt, ?_⟩
  have h : deriv profX = fun u => Real.cos (profTheta u) := funext fun u => (hasDerivAt_profX u).deriv
  rw [h]
  exact Real.contDiff_cos.comp contDiff_profTheta

lemma contDiff_profY : ContDiff ℝ ∞ profY := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (hasDerivAt_profY u).differentiableAt, ?_⟩
  have h : deriv profY = fun u => Real.sin (profTheta u) := funext fun u => (hasDerivAt_profY u).deriv
  rw [h]
  exact Real.contDiff_sin.comp contDiff_profTheta

lemma profX_zero : profX 0 = 0 := by simp [profX]
lemma profY_zero : profY 0 = 0 := by simp [profY]

lemma profX_of_nonpos {u : ℝ} (hu : u ≤ 0) : profX u = u := by
  unfold profX
  have h : ∀ t ∈ Set.uIoc 0 u, Real.cos (profTheta t) = 1 := by
    intro t ht; rw [Set.uIoc_of_ge hu] at ht
    rw [profTheta_of_nonpos ht.2, Real.cos_zero]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h)]
  simp

lemma profY_of_nonpos {u : ℝ} (hu : u ≤ 0) : profY u = 0 := by
  unfold profY
  have h : ∀ t ∈ Set.uIoc 0 u, Real.sin (profTheta t) = 0 := by
    intro t ht; rw [Set.uIoc_of_ge hu] at ht
    rw [profTheta_of_nonpos ht.2, Real.sin_zero]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h)]
  simp

lemma profX_one : profX 1 = 0 := by
  unfold profX
  have h := intervalIntegral.integral_comp_sub_left (fun t => Real.cos (profTheta t)) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at h
  have hneg : ∀ t : ℝ, Real.cos (profTheta (1 - t)) = -Real.cos (profTheta t) := by
    intro t; rw [profTheta_one_sub, Real.cos_pi_sub]
  simp_rw [hneg, intervalIntegral.integral_neg] at h
  linarith

lemma profX_of_one_le {u : ℝ} (hu : 1 ≤ u) : profX u = 1 - u := by
  unfold profX
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (cont_cos_profTheta.intervalIntegrable (μ := volume) 0 1)
    (cont_cos_profTheta.intervalIntegrable (μ := volume) 1 u)
  have h1 : ∫ t in (0 : ℝ)..1, Real.cos (profTheta t) = 0 := profX_one
  have h2 : ∫ t in (1 : ℝ)..u, Real.cos (profTheta t) = ∫ _ in (1 : ℝ)..u, (-1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hu] at ht
    rw [profTheta_of_one_le ht.1.le, Real.cos_pi]
  rw [← hadd, h1, h2]
  simp [sub_eq_add_neg]

lemma profY_of_one_le {u : ℝ} (hu : 1 ≤ u) : profY u = profEta := by
  unfold profY profEta profY
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (cont_sin_profTheta.intervalIntegrable (μ := volume) 0 1)
    (cont_sin_profTheta.intervalIntegrable (μ := volume) 1 u)
  have h2 : ∫ t in (1 : ℝ)..u, Real.sin (profTheta t) = ∫ _ in (1 : ℝ)..u, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hu] at ht
    rw [profTheta_of_one_le ht.1.le, Real.sin_pi]
  rw [← hadd, h2]
  simp

lemma profX_one_sub (u : ℝ) : profX (1 - u) = profX u := by
  have hd : ∀ t, HasDerivAt (fun s => profX (1 - s) - profX s) 0 t := by
    intro t
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ => profX (1 - s)) (Real.cos (profTheta (1 - t)) * (-1)) t :=
      (hasDerivAt_profX (1 - t)).comp t hsub
    have h2 : HasDerivAt (fun s : ℝ => profX (1 - s) - profX s)
        (Real.cos (profTheta (1 - t)) * (-1) - Real.cos (profTheta t)) t :=
      h1.sub (hasDerivAt_profX t)
    have h0 : Real.cos (profTheta (1 - t)) * (-1) - Real.cos (profTheta t) = 0 := by
      rw [profTheta_one_sub, Real.cos_pi_sub]; ring
    rwa [h0] at h2
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) u 0
  simp only [sub_zero, profX_one, profX_zero] at hconst
  linarith

lemma profX_nonneg {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ profX u := by
  have hmono : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ Real.cos (profTheta t) := by
    intro t ht
    apply Real.cos_nonneg_of_mem_Icc
    have hhalf : Real.smoothTransition (1 / 2) = 1 / 2 := by
      have := smoothTransition_one_sub (1 / 2)
      norm_num at this; linarith
    have hle : Real.smoothTransition t ≤ 1 / 2 :=
      (Real.smoothTransition.monotone ht.2).trans hhalf.le
    have hnn := Real.smoothTransition.nonneg t
    unfold profTheta
    constructor <;> nlinarith [Real.pi_pos]
  by_cases h : u ≤ 1 / 2
  · exact intervalIntegral.integral_nonneg hu.1 fun t ht => hmono t ⟨ht.1, ht.2.trans h⟩
  · rw [← profX_one_sub]
    exact intervalIntegral.integral_nonneg (by linarith [hu.2])
      fun t ht => hmono t ⟨ht.1, ht.2.trans (by linarith)⟩

lemma profX_le_half {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : profX u ≤ 1 / 2 := by
  have hle_half : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), profX s ≤ 1 / 2 := by
    intro s hs
    calc profX s = ∫ t in (0 : ℝ)..s, Real.cos (profTheta t) := rfl
      _ ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hs.1
            (cont_cos_profTheta.intervalIntegrable _ _)
            intervalIntegrable_const
            (fun t _ => Real.cos_le_one _)
      _ = s := by simp
      _ ≤ 1 / 2 := hs.2
  by_cases h : u ≤ 1 / 2
  · exact hle_half u ⟨hu.1, h⟩
  · rw [← profX_one_sub]
    exact hle_half (1 - u) ⟨by linarith [hu.2], by linarith⟩

lemma profY_strictMonoOn : StrictMonoOn profY (Set.Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) contDiff_profY.continuous.continuousOn
  intro u hu
  rw [interior_Icc] at hu
  rw [(hasDerivAt_profY u).deriv]
  exact Real.sin_pos_of_pos_of_lt_pi (profTheta_pos_of_pos hu.1) (profTheta_lt_pi_of_lt_one hu.2)

lemma profEta_pos : 0 < profEta := by
  simpa [profEta, profY_zero] using profY_strictMonoOn
    (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0 : ℝ) < 1)

/-! ## Section 2: Rational data for the 5-crease THREE folding (Yaromych 2026, Section 4) -/

def dot2 (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2
def left2 (a : ℝ × ℝ) : ℝ × ℝ := (-a.2, a.1)
def add2 (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 + b.1, a.2 + b.2)
def sub2 (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 - b.1, a.2 - b.2)
def smul2 (t : ℝ) (a : ℝ × ℝ) : ℝ × ℝ := (t * a.1, t * a.2)

def next5 : Fin 5 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0

def prev5 : Fin 5 → Fin 5
  | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3

def dArr : Fin 5 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (-117 / 125, 44 / 125)
  | 2 => (-105 / 233, -208 / 233)
  | 3 => (195 / 773, 748 / 773)
  | 4 => (29 / 421, -420 / 421)

def LArr : Fin 5 → ℝ
  | 0 => 59377195369 / 94557225000
  | 1 => 13 / 20
  | 2 => 101 / 200
  | 3 => 7 / 10
  | 4 => 21579359927 / 47278612500

def zArr : Fin 5 → ℤ
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 4 | 4 => 1

def lam : ℝ := ∑ i : Fin 5, LArr i

lemma dArr_unit (i : Fin 5) : dot2 (dArr i) (dArr i) = 1 := by
  fin_cases i <;> norm_num [dArr, dot2]

lemma LArr_pos (i : Fin 5) : 0 < LArr i := by
  fin_cases i <;> norm_num [LArr]

lemma closure_eq : (∑ i : Fin 5, LArr i * (dArr i).1 = 0) ∧
    (∑ i : Fin 5, LArr i * (dArr i).2 = 0) := by
  constructor <;> norm_num [Fin.sum_univ_five, LArr, dArr]

lemma lam_eq : lam = 19852826257 / 6754087500 := by
  norm_num [lam, Fin.sum_univ_five, LArr]

def wParam : ℝ := 1 / 2000

def wiArr (i : Fin 5) : ℝ :=
  wParam * |(zArr (next5 i) - zArr i : ℝ)| / 3

def epsArr (i : Fin 5) : ℝ :=
  if zArr i < zArr (next5 i) then 1 else -1

lemma wiArr_eq (i : Fin 5) :
    wiArr i = match i with
      | 0 => 1 / 2000 | 1 => 1 / 6000 | 2 => 1 / 3000 | 3 => 1 / 2000 | 4 => 1 / 6000 := by
  fin_cases i <;> norm_num [wiArr, wParam, zArr, next5]

lemma wiArr_pos (i : Fin 5) : 0 < wiArr i := by
  rw [wiArr_eq]; fin_cases i <;> norm_num

lemma wiArr_le (i : Fin 5) : wiArr i ≤ wParam := by
  rw [wiArr_eq]; fin_cases i <;> norm_num [wParam]

lemma epsArr_mul_wiArr (i : Fin 5) :
    epsArr i * wiArr i = wParam * ((zArr (next5 i) - zArr i : ℝ)) / 3 := by
  fin_cases i <;> norm_num [epsArr, wiArr, wParam, zArr, next5]

def Wprime : ℝ := ∑ i : Fin 5, wiArr i

lemma Wprime_eq : Wprime = 1 / 600 := by
  simp only [Wprime, Fin.sum_univ_five, wiArr_eq]; norm_num

lemma aspect_lt_three : (lam + Wprime) / (1 - 4 * Wprime) < 3 := by
  rw [lam_eq, Wprime_eq]; norm_num

/-! ## Section 3: Unfolded trapezoids, crease lines, normals, and periodic lifts -/

def mod5 (i : ℤ) : Fin 5 :=
  ⟨(i % 5).toNat, by omega⟩

lemma mod5_add_five (i : ℤ) : mod5 (i + 5) = mod5 i := by
  ext; simp [mod5]

lemma mod5_add_one (i : ℤ) : mod5 (i + 1) = next5 (mod5 i) := by
  have h : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> (ext; simp [mod5, next5, h]; omega)

lemma mod5_sub_one (i : ℤ) : mod5 (i - 1) = prev5 (mod5 i) := by
  have h : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> (ext; simp [mod5, prev5, h]; omega)

def dZ (i : ℤ) : ℝ × ℝ := dArr (mod5 i)
def LZ (i : ℤ) : ℝ := LArr (mod5 i)
def zZ (i : ℤ) : ℤ := zArr (mod5 i)
def wiZ (i : ℤ) : ℝ := wiArr (mod5 i)
def epsZ (i : ℤ) : ℝ := epsArr (mod5 i)
def nZ (i : ℤ) : ℝ × ℝ := if Even i then left2 (dZ i) else smul2 (-1) (left2 (dZ i))

lemma dZ_add_five (i : ℤ) : dZ (i + 5) = dZ i := by simp [dZ, mod5_add_five]
lemma LZ_add_five (i : ℤ) : LZ (i + 5) = LZ i := by simp [LZ, mod5_add_five]
lemma zZ_add_five (i : ℤ) : zZ (i + 5) = zZ i := by simp [zZ, mod5_add_five]
lemma wiZ_add_five (i : ℤ) : wiZ (i + 5) = wiZ i := by simp [wiZ, mod5_add_five]
lemma epsZ_add_five (i : ℤ) : epsZ (i + 5) = epsZ i := by simp [epsZ, mod5_add_five]

lemma nZ_add_five (i : ℤ) : nZ (i + 5) = smul2 (-1) (nZ i) := by
  unfold nZ
  rw [dZ_add_five]
  by_cases h : Even i
  · have hodd : ¬ Even (i + 5) := by
      rcases h with ⟨k, rfl⟩; intro ⟨m, hm⟩; omega
    simp [h, hodd]
  · have hev : Even (i + 5) := by
      have : i % 2 = 1 := by
        rw [Int.even_iff] at h; omega
      refine ⟨(i + 5) / 2, by omega⟩
    simp [h, hev, smul2]

def X5 : Fin 5 → ℝ
  | 0 => 0
  | 1 => LArr 0
  | 2 => LArr 0 + LArr 1
  | 3 => LArr 0 + LArr 1 + LArr 2
  | 4 => LArr 0 + LArr 1 + LArr 2 + LArr 3

def XZ (i : ℤ) : ℝ := ((i / 5 : ℤ) : ℝ) * lam + X5 (mod5 i)

lemma XZ_add_five (i : ℤ) : XZ (i + 5) = XZ i + lam := by
  unfold XZ
  rw [mod5_add_five, show (i + 5) / 5 = i / 5 + 1 by omega]
  push_cast; ring

lemma XZ_succ (i : ℤ) : XZ (i + 1) = XZ i + LZ i := by
  unfold XZ LZ
  have hr : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr
  · have hq : (i + 1) / 5 = i / 5 := by omega
    have h1 : mod5 i = 0 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 1 := by rw [mod5_add_one, h1]; rfl
    rw [hq, h1, h2]; simp [X5]
  · have hq : (i + 1) / 5 = i / 5 := by omega
    have h1 : mod5 i = 1 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 2 := by rw [mod5_add_one, h1]; rfl
    rw [hq, h1, h2]; simp [X5]; ring
  · have hq : (i + 1) / 5 = i / 5 := by omega
    have h1 : mod5 i = 2 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 3 := by rw [mod5_add_one, h1]; rfl
    rw [hq, h1, h2]; simp [X5]; ring
  · have hq : (i + 1) / 5 = i / 5 := by omega
    have h1 : mod5 i = 3 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 4 := by rw [mod5_add_one, h1]; rfl
    rw [hq, h1, h2]; simp [X5]; ring
  · have hq : (i + 1) / 5 = i / 5 + 1 := by omega
    have h1 : mod5 i = 4 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 0 := by rw [mod5_add_one, h1]; rfl
    rw [hq, h1, h2]; push_cast; simp [X5, lam, Fin.sum_univ_five]; ring

def V5 : Fin 5 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => smul2 (LArr 0) (dArr 0)
  | 2 => add2 (smul2 (LArr 0) (dArr 0)) (smul2 (LArr 1) (dArr 1))
  | 3 => add2 (add2 (smul2 (LArr 0) (dArr 0)) (smul2 (LArr 1) (dArr 1))) (smul2 (LArr 2) (dArr 2))
  | 4 => add2 (add2 (add2 (smul2 (LArr 0) (dArr 0)) (smul2 (LArr 1) (dArr 1)))
              (smul2 (LArr 2) (dArr 2))) (smul2 (LArr 3) (dArr 3))

def VZ (i : ℤ) : ℝ × ℝ := V5 (mod5 i)

lemma VZ_add_five (i : ℤ) : VZ (i + 5) = VZ i := by simp [VZ, mod5_add_five]

lemma VZ_succ (i : ℤ) : VZ (i + 1) = add2 (VZ i) (smul2 (LZ i) (dZ i)) := by
  unfold VZ LZ dZ
  have hr : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr
  · have h1 : mod5 i = 0 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 1 := by rw [mod5_add_one, h1]; rfl
    rw [h1, h2]; simp [V5, add2, smul2]
  · have h1 : mod5 i = 1 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 2 := by rw [mod5_add_one, h1]; rfl
    rw [h1, h2]; rfl
  · have h1 : mod5 i = 2 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 3 := by rw [mod5_add_one, h1]; rfl
    rw [h1, h2]; rfl
  · have h1 : mod5 i = 3 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 4 := by rw [mod5_add_one, h1]; rfl
    rw [h1, h2]; rfl
  · have h1 : mod5 i = 4 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 0 := by rw [mod5_add_one, h1]; rfl
    rw [h1, h2]
    have ⟨cx, cy⟩ := closure_eq
    simp only [Fin.sum_univ_five] at cx cy
    ext <;> simp [V5, add2, smul2] <;> linarith

/-- The planar affine isometry `A_i(x, y) = V_i + (x - X_i) d_i + y n_i`. -/
def AZ (i : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  add2 (VZ i) (add2 (smul2 (p.1 - XZ i) (dZ i)) (smul2 p.2 (nZ i)))

lemma AZ_add_five_g0 (i : ℤ) (p : ℝ × ℝ) :
    AZ (i + 5) (p.1 + lam, -p.2) = AZ i p := by
  unfold AZ
  rw [VZ_add_five, XZ_add_five, dZ_add_five, nZ_add_five]
  ext <;> simp [add2, smul2]

/-- Crease bisector direction `e_i = d_i + d_{i+1}` and unit normal `hatNuZ i` in strip coords. -/
def eZ (i : ℤ) : ℝ × ℝ := add2 (dZ i) (dZ (i + 1))

def n5 (r : Fin 5) : ℝ × ℝ :=
  if r.val % 2 = 0 then left2 (dArr r) else smul2 (-1) (left2 (dArr r))

lemma nZ_eq_n5 (i : ℤ) :
    nZ i = if Even (i / 5) then n5 (mod5 i) else smul2 (-1) (n5 (mod5 i)) := by
  unfold nZ dZ n5
  have hr : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  have hdec : i = 5 * (i / 5) + i % 5 := by omega
  rcases hr with hr | hr | hr | hr | hr
  · have hm : mod5 i = 0 := by ext; simp [mod5, hr]
    rw [hm]; by_cases hq : Even (i / 5)
    · have : Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this]
    · have : ¬ Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this]
  · have hm : mod5 i = 1 := by ext; simp [mod5, hr]
    rw [hm]; by_cases hq : Even (i / 5)
    · have : ¬ Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this]
    · have : Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this, smul2]
  · have hm : mod5 i = 2 := by ext; simp [mod5, hr]
    rw [hm]; by_cases hq : Even (i / 5)
    · have : Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this]
    · have : ¬ Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this]
  · have hm : mod5 i = 3 := by ext; simp [mod5, hr]
    rw [hm]; by_cases hq : Even (i / 5)
    · have : ¬ Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this]
    · have : Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this, smul2]
  · have hm : mod5 i = 4 := by ext; simp [mod5, hr]
    rw [hm]; by_cases hq : Even (i / 5)
    · have : Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this]
    · have : ¬ Even i := by rw [Int.even_iff] at hq ⊢; omega
      simp [hq, this]

def hatNu5 (r : Fin 5) : ℝ × ℝ :=
  let e := add2 (dArr r) (dArr (next5 r))
  let a := dot2 e (dArr r)
  let b := dot2 e (n5 r)
  let norm := Real.sqrt (a * a + b * b)
  (|b| / norm, (if 0 ≤ b then -a else a) / norm)

def hatNuZ (i : ℤ) : ℝ × ℝ :=
  let v := hatNu5 (mod5 i)
  if Even (i / 5) then v else (v.1, -v.2)

lemma not_even_add_one_of_even {n : ℤ} (h : Even n) : ¬ Even (n + 1) := by
  rw [Int.even_iff] at h ⊢; omega

lemma even_add_one_of_not_even {n : ℤ} (h : ¬ Even n) : Even (n + 1) := by
  rw [Int.even_iff] at h ⊢; omega

lemma hatNuZ_add_five (i : ℤ) :
    hatNuZ (i + 5) = ((hatNuZ i).1, -(hatNuZ i).2) := by
  unfold hatNuZ
  rw [mod5_add_five, show (i + 5) / 5 = i / 5 + 1 by omega]
  by_cases h : Even (i / 5)
  · simp [h, not_even_add_one_of_even h]
  · simp [h, even_add_one_of_not_even h]

lemma e5_b_ne_zero (r : Fin 5) : dot2 (add2 (dArr r) (dArr (next5 r))) (n5 r) ≠ 0 := by
  fin_cases r <;> norm_num [dArr, next5, n5, add2, left2, smul2, dot2]

lemma hatNu5_pos_fst (r : Fin 5) : 0 < (hatNu5 r).1 := by
  dsimp [hatNu5]
  have hb := e5_b_ne_zero r
  have h1 : 0 < |dot2 (add2 (dArr r) (dArr (next5 r))) (n5 r)| := abs_pos.mpr hb
  have h2 : 0 < Real.sqrt (dot2 (add2 (dArr r) (dArr (next5 r))) (dArr r) ^ 2 +
      dot2 (add2 (dArr r) (dArr (next5 r))) (n5 r) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hb])
  exact div_pos h1 (by simpa [sq] using h2)

lemma hatNu5_unit (r : Fin 5) : dot2 (hatNu5 r) (hatNu5 r) = 1 := by
  have hb : dot2 (add2 (dArr r) (dArr (next5 r))) (n5 r) ≠ 0 := e5_b_ne_zero r
  have aux : ∀ a b : ℝ, b ≠ 0 →
      (|b| / Real.sqrt (a * a + b * b)) * (|b| / Real.sqrt (a * a + b * b)) +
      ((if 0 ≤ b then -a else a) / Real.sqrt (a * a + b * b)) *
      ((if 0 ≤ b then -a else a) / Real.sqrt (a * a + b * b)) = 1 := by
    intro a b hb0
    have hpos : 0 < a * a + b * b := by nlinarith [sq_pos_of_ne_zero hb0]
    have hsq : Real.sqrt (a * a + b * b) * Real.sqrt (a * a + b * b) = a * a + b * b :=
      Real.mul_self_sqrt hpos.le
    have hne : Real.sqrt (a * a + b * b) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    by_cases h : 0 ≤ b
    · rw [if_pos h, abs_of_nonneg h]; field_simp [hne]; rw [show a ^ 2 + b ^ 2 = a * a + b * b by ring, Real.sq_sqrt hpos.le]; ring
    · push Not at h; rw [if_neg (not_le.mpr h), abs_of_neg h]; field_simp [hne]; rw [show a ^ 2 + b ^ 2 = a * a + b * b by ring, Real.sq_sqrt hpos.le]; ring
  exact aux _ _ hb

lemma hatNuZ_unit (i : ℤ) : dot2 (hatNuZ i) (hatNuZ i) = 1 := by
  unfold hatNuZ
  by_cases h : Even (i / 5)
  · simp [h, hatNu5_unit]
  · simp only [h, ↓reduceIte, dot2]
    have := hatNu5_unit (mod5 i)
    dsimp [dot2] at this; linarith

lemma hatNuZ_pos_fst (i : ℤ) : 0 < (hatNuZ i).1 := by
  unfold hatNuZ; split_ifs <;> exact hatNu5_pos_fst (mod5 i)

lemma hatNuZ_perp_eZ (i : ℤ) :
    (hatNuZ i).1 * dot2 (eZ i) (dZ i) + (hatNuZ i).2 * dot2 (eZ i) (nZ i) = 0 := by
  have he : eZ i = add2 (dArr (mod5 i)) (dArr (next5 (mod5 i))) := by
    simp [eZ, dZ, mod5_add_one]
  rw [he, show dZ i = dArr (mod5 i) from rfl, nZ_eq_n5]
  unfold hatNuZ
  by_cases h : Even (i / 5)
  · simp only [h, ↓reduceIte, hatNu5]
    set a := dot2 (add2 (dArr (mod5 i)) (dArr (next5 (mod5 i)))) (dArr (mod5 i))
    set b := dot2 (add2 (dArr (mod5 i)) (dArr (next5 (mod5 i)))) (n5 (mod5 i))
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte, abs_of_nonneg hb]; ring
    · push Not at hb; simp only [not_le.mpr hb, ↓reduceIte, abs_of_neg hb]; ring
  · simp only [h, ↓reduceIte, hatNu5]
    set a := dot2 (add2 (dArr (mod5 i)) (dArr (next5 (mod5 i)))) (dArr (mod5 i))
    set b := dot2 (add2 (dArr (mod5 i)) (dArr (next5 (mod5 i)))) (n5 (mod5 i))
    have hneg : dot2 (add2 (dArr (mod5 i)) (dArr (next5 (mod5 i)))) (smul2 (-1) (n5 (mod5 i))) = -b := by
      dsimp [dot2, smul2, b]; ring
    rw [hneg]
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte, abs_of_nonneg hb]; ring
    · push Not at hb; simp only [not_le.mpr hb, ↓reduceIte, abs_of_neg hb]; ring

/-- World-space unit normal `nu_i` to crease `c_i`, pointing away from both `P_i` and `P_{i+1}`. -/
def nuZ (i : ℤ) : ℝ × ℝ :=
  add2 (smul2 (hatNuZ i).1 (dZ i)) (smul2 (hatNuZ i).2 (nZ i))

lemma nuZ_add_five (i : ℤ) : nuZ (i + 5) = nuZ i := by
  unfold nuZ
  rw [hatNuZ_add_five, dZ_add_five, nZ_add_five]
  ext <;> simp [add2, smul2]

lemma dot2_dZ_nZ (i : ℤ) : dot2 (dZ i) (nZ i) = 0 := by
  unfold nZ; split_ifs <;> simp [dot2, left2, smul2] <;> ring

lemma dot2_nZ_nZ (i : ℤ) : dot2 (nZ i) (nZ i) = 1 := by
  have hu := dArr_unit (mod5 i)
  unfold nZ dZ; split_ifs <;> (dsimp [dot2, left2, smul2] at hu ⊢; linarith)

lemma nuZ_unit (i : ℤ) : dot2 (nuZ i) (nuZ i) = 1 := by
  have h1 : dot2 (dZ i) (dZ i) = 1 := dArr_unit (mod5 i)
  have h2 := dot2_nZ_nZ i
  have h3 := dot2_dZ_nZ i
  have h4 := hatNuZ_unit i
  unfold nuZ
  dsimp [dot2, add2, smul2] at h1 h2 h3 h4 ⊢
  linear_combination (hatNuZ i).1 ^ 2 * h1 + (hatNuZ i).2 ^ 2 * h2 +
    2 * (hatNuZ i).1 * (hatNuZ i).2 * h3 + h4

lemma nuZ_perp_eZ (i : ℤ) : dot2 (eZ i) (nuZ i) = 0 := by
  have hp := hatNuZ_perp_eZ i
  unfold nuZ; dsimp [dot2, add2, smul2] at hp ⊢; linarith

/-- Unshifted cumulative offset `t5 r` for `r = 0..4` and total shift `(shiftA, shiftB) = t_5`. -/
def stepVec5 (r : Fin 5) : ℝ × ℝ := smul2 (wiArr r) (hatNu5 r)

def t5 : Fin 5 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => stepVec5 0
  | 2 => add2 (stepVec5 0) (stepVec5 1)
  | 3 => add2 (add2 (stepVec5 0) (stepVec5 1)) (stepVec5 2)
  | 4 => add2 (add2 (add2 (stepVec5 0) (stepVec5 1)) (stepVec5 2)) (stepVec5 3)

def tTotal : ℝ × ℝ := add2 (t5 4) (stepVec5 4)
def shiftA : ℝ := tTotal.1
def shiftB : ℝ := tTotal.2

def tZ (i : ℤ) : ℝ × ℝ :=
  let q := i / 5
  let r := t5 (mod5 i)
  ((q : ℝ) * shiftA + r.1, if Even q then r.2 else shiftB - r.2)

lemma tZ_add_five (i : ℤ) : tZ (i + 5) = ((tZ i).1 + shiftA, shiftB - (tZ i).2) := by
  unfold tZ
  rw [mod5_add_five, show (i + 5) / 5 = i / 5 + 1 by omega]
  by_cases h : Even (i / 5)
  · simp only [h, not_even_add_one_of_even h, ↓reduceIte]; push_cast; ext <;> ring
  · simp only [h, even_add_one_of_not_even h, ↓reduceIte]; push_cast; ext <;> ring

lemma tZ_succ (i : ℤ) : tZ (i + 1) = add2 (tZ i) (smul2 (wiZ i) (hatNuZ i)) := by
  unfold tZ wiZ hatNuZ
  have hr : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr
  · have hq' : (i + 1) / 5 = i / 5 := by omega
    have h1 : mod5 i = 0 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 1 := by rw [mod5_add_one, h1]; rfl
    rw [hq', h1, h2]; by_cases hq : Even (i / 5) <;>
      (simp only [hq, ↓reduceIte]; ext <;> (simp [t5, stepVec5, add2, smul2]; try ring))
  · have hq' : (i + 1) / 5 = i / 5 := by omega
    have h1 : mod5 i = 1 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 2 := by rw [mod5_add_one, h1]; rfl
    rw [hq', h1, h2]; by_cases hq : Even (i / 5) <;>
      (simp only [hq, ↓reduceIte]; ext <;> (simp [t5, stepVec5, add2, smul2]; try ring))
  · have hq' : (i + 1) / 5 = i / 5 := by omega
    have h1 : mod5 i = 2 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 3 := by rw [mod5_add_one, h1]; rfl
    rw [hq', h1, h2]; by_cases hq : Even (i / 5) <;>
      (simp only [hq, ↓reduceIte]; ext <;> (simp [t5, stepVec5, add2, smul2]; try ring))
  · have hq' : (i + 1) / 5 = i / 5 := by omega
    have h1 : mod5 i = 3 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 4 := by rw [mod5_add_one, h1]; rfl
    rw [hq', h1, h2]; by_cases hq : Even (i / 5) <;>
      (simp only [hq, ↓reduceIte]; ext <;> (simp [t5, stepVec5, add2, smul2]; try ring))
  · have hq' : (i + 1) / 5 = i / 5 + 1 := by omega
    have h1 : mod5 i = 4 := by ext; simp [mod5, hr]
    have h2 : mod5 (i + 1) = 0 := by rw [mod5_add_one, h1]; rfl
    rw [hq', h1, h2]; by_cases hq : Even (i / 5)
    · simp only [hq, not_even_add_one_of_even hq, ↓reduceIte]; push_cast
      ext <;> (simp [t5, tTotal, shiftA, shiftB, stepVec5, add2, smul2]; try ring)
    · simp only [hq, even_add_one_of_not_even hq, ↓reduceIte]; push_cast
      ext <;> (simp [t5, tTotal, shiftA, shiftB, stepVec5, add2, smul2]; try ring)

lemma shiftA_pos : 0 < shiftA := by
  unfold shiftA tTotal t5 stepVec5 add2 smul2
  have : ∀ r : Fin 5, 0 < wiArr r * (hatNu5 r).1 := fun r => mul_pos (wiArr_pos r) (hatNu5_pos_fst r)
  linarith [this 0, this 1, this 2, this 3, this 4]

lemma shiftA_le_Wprime : shiftA ≤ Wprime := by
  have hbound : ∀ r : Fin 5, (hatNu5 r).1 ≤ 1 := by
    intro r
    have hu := hatNu5_unit r
    dsimp [dot2] at hu
    nlinarith [sq_nonneg (hatNu5 r).2]
  unfold shiftA tTotal t5 stepVec5 add2 smul2
  simp only [Wprime, Fin.sum_univ_five]
  have hle : ∀ r : Fin 5, wiArr r * (hatNu5 r).1 ≤ wiArr r := fun r => by
    nlinarith [wiArr_pos r, hbound r]
  linarith [hle 0, hle 1, hle 2, hle 3, hle 4]

lemma abs_shiftB_le_Wprime : |shiftB| ≤ Wprime := by
  have hbound : ∀ r : Fin 5, |(hatNu5 r).2| ≤ 1 := by
    intro r
    have hu := hatNu5_unit r
    dsimp [dot2] at hu
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (hatNu5 r).1]
  unfold shiftB tTotal t5 stepVec5 add2 smul2
  simp only [Wprime, Fin.sum_univ_five]
  have hle : ∀ r : Fin 5, |wiArr r * (hatNu5 r).2| ≤ wiArr r := fun r => by
    rw [abs_mul, abs_of_pos (wiArr_pos r)]
    nlinarith [wiArr_pos r, hbound r]
  calc |wiArr 0 * (hatNu5 0).2 + wiArr 1 * (hatNu5 1).2 + wiArr 2 * (hatNu5 2).2 +
        wiArr 3 * (hatNu5 3).2 + wiArr 4 * (hatNu5 4).2|
      ≤ |wiArr 0 * (hatNu5 0).2| + |wiArr 1 * (hatNu5 1).2| + |wiArr 2 * (hatNu5 2).2| +
        |wiArr 3 * (hatNu5 3).2| + |wiArr 4 * (hatNu5 4).2| := by
          linarith [abs_add_le (wiArr 0 * (hatNu5 0).2 + wiArr 1 * (hatNu5 1).2 + wiArr 2 * (hatNu5 2).2 + wiArr 3 * (hatNu5 3).2) (wiArr 4 * (hatNu5 4).2),
                    abs_add_le (wiArr 0 * (hatNu5 0).2 + wiArr 1 * (hatNu5 1).2 + wiArr 2 * (hatNu5 2).2) (wiArr 3 * (hatNu5 3).2),
                    abs_add_le (wiArr 0 * (hatNu5 0).2 + wiArr 1 * (hatNu5 1).2) (wiArr 2 * (hatNu5 2).2),
                    abs_add_le (wiArr 0 * (hatNu5 0).2) (wiArr 1 * (hatNu5 1).2)]
    _ ≤ wiArr 0 + wiArr 1 + wiArr 2 + wiArr 3 + wiArr 4 := by
          linarith [hle 0, hle 1, hle 2, hle 3, hle 4]

/-- Height scale `h = w * η / 3 > 0`, so `h * |z_{i+1} - z_i| = w_i * η`. -/
def hScale : ℝ := wParam * profEta / 3

lemma hScale_pos : 0 < hScale := div_pos (mul_pos (by norm_num [wParam]) profEta_pos) (by norm_num)

lemma hScale_step (i : ℤ) :
    hScale * (zZ i : ℝ) + epsZ i * wiZ i * profEta = hScale * (zZ (i + 1) : ℝ) := by
  have he : epsZ i * wiZ i = wParam * ((zZ (i + 1) - zZ i : ℝ)) / 3 := by
    unfold epsZ wiZ zZ; rw [mod5_add_one]; exact epsArr_mul_wiArr (mod5 i)
  rw [he]; unfold hScale; ring

/-- Deck transformation `g(x, y) = (x + λ + a, b - y)`. -/
def gDeck (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + lam + shiftA, shiftB - q.2)

/-- Local smooth bend coordinate `s_i(q) = ⟨q - ((X_{i+1}, 0) + t_i), hatNuZ i⟩`. -/
def sCoord (i : ℤ) (q : ℝ × ℝ) : ℝ :=
  dot2 (sub2 q (add2 (XZ (i + 1), 0) (tZ i))) (hatNuZ i)

/-- Local smooth bend coordinate `τ_i(q) = ⟨q - ((X_{i+1}, 0) + t_i), left2 (hatNuZ i)⟩`. -/
def tauCoord (i : ℤ) (q : ℝ × ℝ) : ℝ :=
  dot2 (sub2 q (add2 (XZ (i + 1), 0) (tZ i))) (left2 (hatNuZ i))

lemma sCoord_add_five_gDeck (i : ℤ) (q : ℝ × ℝ) :
    sCoord (i + 5) (gDeck q) = sCoord i q := by
  unfold sCoord gDeck
  rw [show i + 5 + 1 = (i + 1) + 5 by omega, XZ_add_five, tZ_add_five, hatNuZ_add_five]
  dsimp [dot2, sub2, add2]; ring

lemma tauCoord_add_five_gDeck (i : ℤ) (q : ℝ × ℝ) :
    tauCoord (i + 5) (gDeck q) = -tauCoord i q := by
  unfold tauCoord gDeck
  rw [show i + 5 + 1 = (i + 1) + 5 by omega, XZ_add_five, tZ_add_five, hatNuZ_add_five]
  dsimp [dot2, sub2, add2, left2]; ring

/-- World-space tangent unit vector `tanZ i` along crease `c_i` (image of `left2 (hatNuZ i)` under `A_i`). -/
def tanZ (i : ℤ) : ℝ × ℝ :=
  add2 (smul2 (-(hatNuZ i).2) (dZ i)) (smul2 (hatNuZ i).1 (nZ i))

lemma tanZ_add_five (i : ℤ) : tanZ (i + 5) = smul2 (-1) (tanZ i) := by
  unfold tanZ
  rw [hatNuZ_add_five, dZ_add_five, nZ_add_five]
  ext <;> simp [add2, smul2] <;> ring

lemma dot2_nuZ_tanZ (i : ℤ) : dot2 (nuZ i) (tanZ i) = 0 := by
  have h1 : dot2 (dZ i) (dZ i) = 1 := dArr_unit (mod5 i)
  have h2 := dot2_nZ_nZ i
  have h3 := dot2_dZ_nZ i
  unfold nuZ tanZ; dsimp [dot2, add2, smul2] at h1 h2 h3 ⊢
  linear_combination -(hatNuZ i).1 * (hatNuZ i).2 * h1 +
    (hatNuZ i).1 * (hatNuZ i).2 * h2 +
    ((hatNuZ i).1 ^ 2 - (hatNuZ i).2 ^ 2) * h3

lemma tanZ_unit (i : ℤ) : dot2 (tanZ i) (tanZ i) = 1 := by
  have h1 : dot2 (dZ i) (dZ i) = 1 := dArr_unit (mod5 i)
  have h2 := dot2_nZ_nZ i
  have h3 := dot2_dZ_nZ i
  have h4 := hatNuZ_unit i
  unfold tanZ; dsimp [dot2, add2, smul2] at h1 h2 h3 h4 ⊢
  linear_combination (hatNuZ i).2 ^ 2 * h1 + (hatNuZ i).1 ^ 2 * h2 -
    2 * (hatNuZ i).1 * (hatNuZ i).2 * h3 + h4

/-- Image of the crease base point `(X_{i+1}, 0) + τ • left2 (hatNuZ i)` under `A_i`. -/
def creasePt (i : ℤ) (tau : ℝ) : ℝ × ℝ :=
  add2 (VZ (i + 1)) (smul2 tau (tanZ i))

lemma AZ_eq_decomp (i : ℤ) (q : ℝ × ℝ) :
    AZ i (sub2 q (tZ i)) =
      add2 (creasePt i (tauCoord i q)) (smul2 (sCoord i q) (nuZ i)) := by
  have hu := hatNuZ_unit i
  dsimp [dot2] at hu
  set dx := q.1 - (XZ (i + 1) + (tZ i).1)
  set dy := q.2 - (tZ i).2
  have hdx : dx = sCoord i q * (hatNuZ i).1 + tauCoord i q * (-(hatNuZ i).2) := by
    dsimp [sCoord, tauCoord, dot2, sub2, add2, left2]
    linear_combination -dx * hu
  have hdy : dy = sCoord i q * (hatNuZ i).2 + tauCoord i q * (hatNuZ i).1 := by
    dsimp [sCoord, tauCoord, dot2, sub2, add2, left2]
    linear_combination -dy * hu
  have hxq : q.1 - (tZ i).1 - XZ i = LZ i + dx := by
    have := XZ_succ i; dsimp [dx]; linarith
  have hv := VZ_succ i
  unfold AZ creasePt nuZ tanZ
  rw [show (sub2 q (tZ i)).1 - XZ i = LZ i + dx from hxq,
      show (sub2 q (tZ i)).2 = dy from rfl, hdx, hdy, hv]
  ext <;> simp [add2, smul2] <;> ring

private lemma dot2_comm (a b : ℝ × ℝ) : dot2 a b = dot2 b a := by dsimp [dot2]; ring

private lemma onb_sq {u v : ℝ × ℝ} (hu : dot2 u u = 1) (hv : dot2 v v = 1)
    (huv : dot2 u v = 0) (w : ℝ × ℝ) :
    dot2 w w = (dot2 w u) ^ 2 + (dot2 w v) ^ 2 := by
  dsimp [dot2] at hu hv huv ⊢
  have hdet : (u.1 * v.2 - u.2 * v.1) ^ 2 = 1 := by
    have : (u.1 * v.2 - u.2 * v.1) ^ 2 + (u.1 * v.1 + u.2 * v.2) ^ 2 =
        (u.1 * u.1 + u.2 * u.2) * (v.1 * v.1 + v.2 * v.2) := by ring
    rw [huv, hu, hv] at this; linarith
  have hsign : (v.1 = -u.2 ∧ v.2 = u.1) ∨ (v.1 = u.2 ∧ v.2 = -u.1) := by
    have h1 : (v.1 + u.2) ^ 2 + (v.2 - u.1) ^ 2 = 2 - 2 * (u.1 * v.2 - u.2 * v.1) := by
      linear_combination hu + hv
    have h2 : (v.1 - u.2) ^ 2 + (v.2 + u.1) ^ 2 = 2 + 2 * (u.1 * v.2 - u.2 * v.1) := by
      linear_combination hu + hv
    rcases sq_eq_one_iff.mp hdet with hd | hd
    · left; rw [hd] at h1; constructor <;> nlinarith [sq_nonneg (v.1 + u.2), sq_nonneg (v.2 - u.1)]
    · right; rw [hd] at h2; constructor <;> nlinarith [sq_nonneg (v.1 - u.2), sq_nonneg (v.2 + u.1)]
  rcases hsign with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
    (rw [hv1, hv2]; linear_combination -(w.1 ^ 2 + w.2 ^ 2) * hu)

private lemma onb_eq {u v : ℝ × ℝ} (hu : dot2 u u = 1) (hv : dot2 v v = 1)
    (huv : dot2 u v = 0) {a b : ℝ × ℝ} (h1 : dot2 a u = dot2 b u) (h2 : dot2 a v = dot2 b v) :
    a = b := by
  have hs := onb_sq hu hv huv (sub2 a b)
  have hu0 : dot2 (sub2 a b) u = 0 := by dsimp [dot2, sub2] at h1 ⊢; linarith
  have hv0 : dot2 (sub2 a b) v = 0 := by dsimp [dot2, sub2] at h2 ⊢; linarith
  rw [hu0, hv0] at hs; simp [dot2, sub2] at hs
  ext <;> nlinarith

lemma AZ_succ_eq_decomp (i : ℤ) (q : ℝ × ℝ) :
    AZ (i + 1) (sub2 q (tZ (i + 1))) =
      add2 (creasePt i (tauCoord i q)) (smul2 (-(sCoord i q - wiZ i)) (nuZ i)) := by
  have h1 : dot2 (dZ i) (dZ i) = 1 := dArr_unit (mod5 i)
  have h2 : dot2 (dZ (i + 1)) (dZ (i + 1)) = 1 := dArr_unit (mod5 (i + 1))
  have hdn := dot2_dZ_nZ i
  have hnn := dot2_nZ_nZ i
  have hnu := nuZ_unit i
  have htu := tanZ_unit i
  have hnt := dot2_nuZ_tanZ i
  have he_nu := nuZ_perp_eZ i
  have hu := hatNuZ_unit i
  have hd_nu : dot2 (dZ i) (nuZ i) = (hatNuZ i).1 := by
    unfold nuZ; dsimp [dot2, add2, smul2] at h1 hdn ⊢; linear_combination (hatNuZ i).1 * h1 + (hatNuZ i).2 * hdn
  have hd_tan : dot2 (dZ i) (tanZ i) = -(hatNuZ i).2 := by
    unfold tanZ; dsimp [dot2, add2, smul2] at h1 hdn ⊢; linear_combination -(hatNuZ i).2 * h1 + (hatNuZ i).1 * hdn
  have hn_nu0 : dot2 (nZ i) (nuZ i) = (hatNuZ i).2 := by
    unfold nuZ; dsimp [dot2, add2, smul2] at hnn hdn ⊢; linear_combination (hatNuZ i).1 * hdn + (hatNuZ i).2 * hnn
  have hn_tan0 : dot2 (nZ i) (tanZ i) = (hatNuZ i).1 := by
    unfold tanZ; dsimp [dot2, add2, smul2] at hnn hdn ⊢; linear_combination -(hatNuZ i).2 * hdn + (hatNuZ i).1 * hnn
  have hlin_nu : dot2 (dZ (i + 1)) (nuZ i) = -(hatNuZ i).1 := by
    unfold eZ at he_nu; dsimp [dot2, add2] at he_nu hd_nu ⊢; linarith
  have ht_ne : dot2 (eZ i) (tanZ i) ≠ 0 := by
    intro h0
    have hsq := onb_sq hnu htu hnt (eZ i)
    rw [he_nu, h0] at hsq
    simp only [dot2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    have he0 : (eZ i).1 = 0 ∧ (eZ i).2 = 0 := by constructor <;> nlinarith
    have hb0 : dot2 (eZ i) (nZ i) = 0 := by dsimp [dot2]; rw [he0.1, he0.2]; ring
    apply e5_b_ne_zero (mod5 i)
    have he' : eZ i = add2 (dArr (mod5 i)) (dArr (next5 (mod5 i))) := by simp [eZ, dZ, mod5_add_one]
    rw [← he']; rw [nZ_eq_n5] at hb0
    by_cases hq : Even (i / 5)
    · simpa [hq] using hb0
    · simp only [hq, ↓reduceIte, dot2, smul2] at hb0; dsimp [dot2]; linarith
  have hsplit : ∀ v : ℝ × ℝ, dot2 v (eZ i) = dot2 v (tanZ i) * dot2 (eZ i) (tanZ i) := by
    intro v
    have hsq := onb_sq hnu htu hnt (add2 v (eZ i))
    have hsq1 := onb_sq hnu htu hnt v
    have hsq2 := onb_sq hnu htu hnt (eZ i)
    have hadd_nu : dot2 (add2 v (eZ i)) (nuZ i) = dot2 v (nuZ i) := by
      dsimp [dot2, add2] at he_nu ⊢; linarith
    have hadd_tan : dot2 (add2 v (eZ i)) (tanZ i) = dot2 v (tanZ i) + dot2 (eZ i) (tanZ i) := by
      dsimp [dot2, add2]; ring
    rw [hadd_nu, hadd_tan] at hsq
    rw [he_nu] at hsq2
    dsimp [dot2, add2] at hsq hsq1 hsq2 ⊢
    linear_combination (hsq - hsq1 - hsq2) / 2
  have hlin_tan : dot2 (dZ (i + 1)) (tanZ i) = -(hatNuZ i).2 := by
    have hs1 := hsplit (dZ i)
    have hs2 := hsplit (dZ (i + 1))
    have hcomm : dot2 (dZ i) (eZ i) = dot2 (dZ (i + 1)) (eZ i) := by
      unfold eZ; dsimp [dot2, add2] at h1 h2 ⊢; linarith
    have heq : dot2 (dZ (i + 1)) (tanZ i) = dot2 (dZ i) (tanZ i) :=
      mul_right_cancel₀ ht_ne (by linarith)
    linarith
  have hn_nu : dot2 (nZ (i + 1)) (nuZ i) = -(hatNuZ i).2 := by
    unfold nZ
    by_cases h : Even i
    · have ho := not_even_add_one_of_even h
      simp only [ho, ↓reduceIte]
      have hlt : left2 (nuZ i) = tanZ i := by
        unfold nuZ tanZ; dsimp [nZ]; rw [if_pos h]; ext <;> (simp [left2, add2, smul2]; try ring)
      have hcross : dot2 (smul2 (-1) (left2 (dZ (i + 1)))) (nuZ i) = dot2 (dZ (i + 1)) (left2 (nuZ i)) := by
        dsimp [dot2, smul2, left2]; ring
      rw [hcross, hlt, hlin_tan]
    · have he := even_add_one_of_not_even h
      simp only [he, ↓reduceIte]
      have hlt : left2 (nuZ i) = smul2 (-1) (tanZ i) := by
        unfold nuZ tanZ; dsimp [nZ]; rw [if_neg h]; ext <;> (simp [left2, add2, smul2]; try ring)
      have hcross : dot2 (left2 (dZ (i + 1))) (nuZ i) = -dot2 (dZ (i + 1)) (left2 (nuZ i)) := by
        dsimp [dot2, left2]; ring
      rw [hcross, hlt]
      have hsm : dot2 (dZ (i + 1)) (smul2 (-1) (tanZ i)) = -dot2 (dZ (i + 1)) (tanZ i) := by
        dsimp [dot2, smul2]; ring
      rw [hsm, neg_neg, hlin_tan]
  have hn_tan : dot2 (nZ (i + 1)) (tanZ i) = (hatNuZ i).1 := by
    unfold nZ
    by_cases h : Even i
    · have ho := not_even_add_one_of_even h
      simp only [ho, ↓reduceIte]
      have hlt : left2 (tanZ i) = smul2 (-1) (nuZ i) := by
        unfold nuZ tanZ; dsimp [nZ]; rw [if_pos h]; ext <;> (simp [left2, add2, smul2]; try ring)
      have hcross : dot2 (smul2 (-1) (left2 (dZ (i + 1)))) (tanZ i) = dot2 (dZ (i + 1)) (left2 (tanZ i)) := by
        dsimp [dot2, smul2, left2]; ring
      rw [hcross, hlt]
      have hsm : dot2 (dZ (i + 1)) (smul2 (-1) (nuZ i)) = -dot2 (dZ (i + 1)) (nuZ i) := by
        dsimp [dot2, smul2]; ring
      rw [hsm, hlin_nu]; ring
    · have he := even_add_one_of_not_even h
      simp only [he, ↓reduceIte]
      have hlt : left2 (tanZ i) = nuZ i := by
        unfold nuZ tanZ; dsimp [nZ]; rw [if_neg h]; ext <;> (simp [left2, add2, smul2]; try ring)
      have hcross : dot2 (left2 (dZ (i + 1))) (tanZ i) = -dot2 (dZ (i + 1)) (left2 (tanZ i)) := by
        dsimp [dot2, left2]; ring
      rw [hcross, hlt, hlin_nu]; ring
  set dx := (sub2 q (tZ (i + 1))).1 - XZ (i + 1)
  set dy := (sub2 q (tZ (i + 1))).2
  have hdx : dx = (sCoord i q - wiZ i) * (hatNuZ i).1 + tauCoord i q * (-(hatNuZ i).2) := by
    have ht := tZ_succ i
    have hdx0 : dx = q.1 - (XZ (i + 1) + (tZ i).1) - wiZ i * (hatNuZ i).1 := by
      dsimp [dx, sub2]
      rw [show (tZ (i + 1)).1 = (tZ i).1 + wiZ i * (hatNuZ i).1 from congrArg Prod.fst ht]; ring
    rw [hdx0]; dsimp [sCoord, tauCoord, dot2, sub2, add2, left2] at hu ⊢
    linear_combination -(q.1 - (XZ (i + 1) + (tZ i).1)) * hu
  have hdy : dy = (sCoord i q - wiZ i) * (hatNuZ i).2 + tauCoord i q * (hatNuZ i).1 := by
    have ht := tZ_succ i
    have hdy0 : dy = q.2 - (tZ i).2 - wiZ i * (hatNuZ i).2 := by
      dsimp [dy, sub2]
      rw [show (tZ (i + 1)).2 = (tZ i).2 + wiZ i * (hatNuZ i).2 from congrArg Prod.snd ht]; ring
    rw [hdy0]; dsimp [sCoord, tauCoord, dot2, sub2, add2, left2] at hu ⊢
    linear_combination -(q.2 - (tZ i).2) * hu
  apply onb_eq hnu htu hnt
  · unfold AZ creasePt
    change dot2 (add2 (VZ (i + 1)) (add2 (smul2 dx (dZ (i + 1))) (smul2 dy (nZ (i + 1))))) (nuZ i) =
           dot2 (add2 (add2 (VZ (i + 1)) (smul2 (tauCoord i q) (tanZ i))) (smul2 (-(sCoord i q - wiZ i)) (nuZ i))) (nuZ i)
    have : ∀ a b : ℝ × ℝ, dot2 (add2 a b) (nuZ i) = dot2 a (nuZ i) + dot2 b (nuZ i) := fun _ _ => by dsimp [dot2, add2]; ring
    have hs : ∀ (c : ℝ) (a : ℝ × ℝ), dot2 (smul2 c a) (nuZ i) = c * dot2 a (nuZ i) := fun _ _ => by dsimp [dot2, smul2]; ring
    simp only [this, hs, hlin_nu, hn_nu, hnt, hnu, hdx, hdy, dot2_comm (tanZ i) (nuZ i)]
    dsimp [dot2] at hu; linear_combination -(sCoord i q - wiZ i) * hu
  · unfold AZ creasePt
    change dot2 (add2 (VZ (i + 1)) (add2 (smul2 dx (dZ (i + 1))) (smul2 dy (nZ (i + 1))))) (tanZ i) =
           dot2 (add2 (add2 (VZ (i + 1)) (smul2 (tauCoord i q) (tanZ i))) (smul2 (-(sCoord i q - wiZ i)) (nuZ i))) (tanZ i)
    have : ∀ a b : ℝ × ℝ, dot2 (add2 a b) (tanZ i) = dot2 a (tanZ i) + dot2 b (tanZ i) := fun _ _ => by dsimp [dot2, add2]; ring
    have hs : ∀ (c : ℝ) (a : ℝ × ℝ), dot2 (smul2 c a) (tanZ i) = c * dot2 a (tanZ i) := fun _ _ => by dsimp [dot2, smul2]; ring
    simp only [this, hs, hlin_tan, hn_tan, hnt, htu, hdx, hdy]
    dsimp [dot2] at hu; linear_combination tauCoord i q * hu

/-! ## Section 4: Smooth fold extension `bendFun i`, flat extension `flatFun i`, and exact matching -/

def flatFun (i : ℤ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let p := AZ i (sub2 q (tZ i))
  (p.1, p.2, hScale * (zZ i : ℝ))

def bendFun (i : ℤ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let s := sCoord i q
  let tau := tauCoord i q
  let w := wiZ i
  let p := add2 (creasePt i tau) (smul2 (w * profX (s / w)) (nuZ i))
  let z := hScale * (zZ i : ℝ) + epsZ i * w * profY (s / w)
  (p.1, p.2, z)

lemma bendFun_eq_flat_left {i : ℤ} {q : ℝ × ℝ} (hs : sCoord i q ≤ 0) :
    bendFun i q = flatFun i q := by
  have hw : 0 < wiZ i := wiArr_pos (mod5 i)
  have hu : sCoord i q / wiZ i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hw.le
  dsimp only [bendFun, flatFun]
  rw [profX_of_nonpos hu, profY_of_nonpos hu, mul_div_cancel₀ _ hw.ne', mul_zero, add_zero,
      ← AZ_eq_decomp]

lemma bendFun_eq_flat_right {i : ℤ} {q : ℝ × ℝ} (hs : wiZ i ≤ sCoord i q) :
    bendFun i q = flatFun (i + 1) q := by
  have hw : 0 < wiZ i := wiArr_pos (mod5 i)
  have hu : 1 ≤ sCoord i q / wiZ i := (one_le_div hw).mpr hs
  dsimp only [bendFun, flatFun]
  rw [profX_of_one_le hu, profY_of_one_le hu, hScale_step]
  have h1 : wiZ i * (1 - sCoord i q / wiZ i) = -(sCoord i q - wiZ i) := by
    field_simp [hw.ne']; ring
  rw [h1, ← AZ_succ_eq_decomp]

lemma bendFun_add_five_gDeck (i : ℤ) (q : ℝ × ℝ) :
    bendFun (i + 5) (gDeck q) = bendFun i q := by
  dsimp only [bendFun]
  rw [sCoord_add_five_gDeck, tauCoord_add_five_gDeck, wiZ_add_five, zZ_add_five, epsZ_add_five,
      nuZ_add_five]
  have hc : creasePt (i + 5) (-tauCoord i q) = creasePt i (tauCoord i q) := by
    unfold creasePt
    rw [show i + 5 + 1 = (i + 1) + 5 by omega, VZ_add_five, tanZ_add_five]
    ext <;> simp [add2, smul2]
  rw [hc]

lemma contDiff_bendFun (i : ℤ) : ContDiff ℝ ∞ (bendFun i) := by
  have hs : ContDiff ℝ ∞ (sCoord i) := by
    unfold sCoord dot2 sub2 add2; fun_prop
  have ht : ContDiff ℝ ∞ (tauCoord i) := by
    unfold tauCoord dot2 sub2 add2 left2; fun_prop
  have hpx : ContDiff ℝ ∞ (fun q => profX (sCoord i q / wiZ i)) :=
    contDiff_profX.comp (hs.div_const _)
  have hpy : ContDiff ℝ ∞ (fun q => profY (sCoord i q / wiZ i)) :=
    contDiff_profY.comp (hs.div_const _)
  have hc1 : ContDiff ℝ ∞ (fun q =>
      ((creasePt i (tauCoord i q)).1 + (wiZ i * profX (sCoord i q / wiZ i)) * (nuZ i).1)) := by
    unfold creasePt add2 smul2; fun_prop
  have hc2 : ContDiff ℝ ∞ (fun q =>
      ((creasePt i (tauCoord i q)).2 + (wiZ i * profX (sCoord i q / wiZ i)) * (nuZ i).2)) := by
    unfold creasePt add2 smul2; fun_prop
  have hc3 : ContDiff ℝ ∞ (fun q =>
      hScale * (zZ i : ℝ) + epsZ i * wiZ i * profY (sCoord i q / wiZ i)) := by
    fun_prop
  exact hc1.prodMk (hc2.prodMk hc3)

/-! ## Section 5: Trimmed strip covering, global `F`, `C^∞` isometry, and embeddedness -/

def Wstrip : ℝ := 1 - 4 * Wprime
def yLow : ℝ := shiftB / 2 - Wstrip / 2
def Lband : ℝ := (lam + shiftA) / Wstrip

lemma Wstrip_eq : Wstrip = 149 / 150 := by rw [Wstrip, Wprime_eq]; norm_num
lemma Wstrip_pos : 0 < Wstrip := by rw [Wstrip_eq]; norm_num
lemma Lband_pos : 0 < Lband := by
  unfold Lband; exact div_pos (by linarith [show 0 < lam by rw [lam_eq]; norm_num, shiftA_pos]) Wstrip_pos
lemma Lband_lt_three : Lband < 3 := by
  unfold Lband Wstrip
  have h1 : lam + shiftA ≤ lam + Wprime := by linarith [shiftA_le_Wprime]
  calc (lam + shiftA) / (1 - 4 * Wprime)
      ≤ (lam + Wprime) / (1 - 4 * Wprime) :=
        div_le_div_of_nonneg_right h1 (by rw [Wprime_eq]; norm_num)
    _ < 3 := aspect_lt_three

/-- Strip-coord `x`-value on crease line `κ_i` at height `y`. -/
def kSlope5 (r : Fin 5) : ℝ :=
  let e := add2 (dArr r) (dArr (next5 r))
  dot2 e (dArr r) / dot2 e (n5 r)

def kappaX5 (r : Fin 5) (y : ℝ) : ℝ := X5 r + LArr r + y * kSlope5 r

lemma kappaX_gap_pos (r : Fin 5) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    let prevX := match r with
      | 0 => kappaX5 4 (-y) - lam
      | 1 => kappaX5 0 y
      | 2 => kappaX5 1 y
      | 3 => kappaX5 2 y
      | 4 => kappaX5 3 y
    prevX < kappaX5 r y := by
  rw [abs_le] at hy
  fin_cases r
  · dsimp only [kappaX5, kSlope5, X5, LArr, dArr, next5, n5, add2, left2, smul2, dot2]
    rw [lam_eq]; norm_num; linarith [hy.1, hy.2]
  · dsimp only [kappaX5, kSlope5, X5, LArr, dArr, next5, n5, add2, left2, smul2, dot2]
    norm_num; linarith [hy.1, hy.2]
  · dsimp only [kappaX5, kSlope5, X5, LArr, dArr, next5, n5, add2, left2, smul2, dot2]
    norm_num; linarith [hy.1, hy.2]
  · dsimp only [kappaX5, kSlope5, X5, LArr, dArr, next5, n5, add2, left2, smul2, dot2]
    norm_num; linarith [hy.1, hy.2]
  · dsimp only [kappaX5, kSlope5, X5, LArr, dArr, next5, n5, add2, left2, smul2, dot2]
    norm_num; linarith [hy.1, hy.2]

/-- Sign of `sCoord i q` equals sign of `q.1 - (tZ i).1 - kappaX i (q.2 - (tZ i).2)`. -/
lemma sCoord_eq_mul_x_diff (i : ℤ) (q : ℝ × ℝ) :
    sCoord i q = (hatNuZ i).1 * (q.1 - (tZ i).1 - (XZ (i + 1) +
      (q.2 - (tZ i).2) * (dot2 (eZ i) (dZ i) / dot2 (eZ i) (nZ i)))) := by
  have hb : dot2 (eZ i) (nZ i) ≠ 0 := by
    have hne := e5_b_ne_zero (mod5 i)
    have he' : eZ i = add2 (dArr (mod5 i)) (dArr (next5 (mod5 i))) := by simp [eZ, dZ, mod5_add_one]
    rw [he', nZ_eq_n5]; by_cases hq : Even (i / 5)
    · simpa [hq] using hne
    · simp only [hq, ↓reduceIte, dot2, smul2]; dsimp [dot2] at hne; intro h0; apply hne; linarith
  have hp := hatNuZ_perp_eZ i
  have hr : (hatNuZ i).2 = -(hatNuZ i).1 * (dot2 (eZ i) (dZ i) / dot2 (eZ i) (nZ i)) := by
    field_simp [hb]; linarith
  have hs0 : sCoord i q = (q.1 - (XZ (i + 1) + (tZ i).1)) * (hatNuZ i).1 +
      (q.2 - (tZ i).2) * (hatNuZ i).2 := by
    unfold sCoord; dsimp [dot2, sub2, add2]; ring
  rw [hs0, hr]; ring

lemma kappaX_eq_XZ (i : ℤ) (y : ℝ) :
    XZ (i + 1) + y * (dot2 (eZ i) (dZ i) / dot2 (eZ i) (nZ i)) =
      ((i / 5 : ℤ) : ℝ) * lam + kappaX5 (mod5 i) (if Even (i / 5) then y else -y) := by
  have hxz : XZ (i + 1) = ((i / 5 : ℤ) : ℝ) * lam + (X5 (mod5 i) + LArr (mod5 i)) := by
    rw [XZ_succ]; unfold XZ LZ; ring
  have he' : eZ i = add2 (dArr (mod5 i)) (dArr (next5 (mod5 i))) := by simp [eZ, dZ, mod5_add_one]
  have hd' : dZ i = dArr (mod5 i) := rfl
  rw [hxz, he', hd', nZ_eq_n5]
  by_cases hq : Even (i / 5)
  · simp only [hq, ↓reduceIte, kappaX5, kSlope5]; ring
  · simp only [hq, ↓reduceIte, kappaX5, kSlope5]
    have hneg : dot2 (add2 (dArr (mod5 i)) (dArr (next5 (mod5 i)))) (smul2 (-1) (n5 (mod5 i))) =
        -dot2 (add2 (dArr (mod5 i)) (dArr (next5 (mod5 i)))) (n5 (mod5 i)) := by
      dsimp [dot2, smul2]; ring
    rw [hneg]; ring

lemma sCoord_neg_of_prev_le {i : ℤ} {q : ℝ × ℝ}
    (hy : |q.2 - (tZ i).2| ≤ 1 / 2) (hprev : sCoord (i - 1) q ≤ wiZ (i - 1)) :
    sCoord i q < 0 := by
  have ht : tZ i = add2 (tZ (i - 1)) (smul2 (wiZ (i - 1)) (hatNuZ (i - 1))) := by
    have := tZ_succ (i - 1); rwa [sub_add_cancel] at this
  have hprev' : sCoord (i - 1) q - wiZ (i - 1) ≤ 0 := by linarith
  have hs_shift : sCoord (i - 1) q - wiZ (i - 1) =
      (hatNuZ (i - 1)).1 * (q.1 - (tZ i).1 - (XZ i +
        (q.2 - (tZ i).2) * (dot2 (eZ (i - 1)) (dZ (i - 1)) / dot2 (eZ (i - 1)) (nZ (i - 1))))) := by
    have hu := hatNuZ_unit (i - 1)
    have h1 := sCoord_eq_mul_x_diff (i - 1) q
    rw [sub_add_cancel] at h1
    have ht1 : (tZ i).1 = (tZ (i - 1)).1 + wiZ (i - 1) * (hatNuZ (i - 1)).1 := by
      rw [ht]; rfl
    have ht2 : (tZ i).2 = (tZ (i - 1)).2 + wiZ (i - 1) * (hatNuZ (i - 1)).2 := by
      rw [ht]; rfl
    have hp := hatNuZ_perp_eZ (i - 1)
    have hb : dot2 (eZ (i - 1)) (nZ (i - 1)) ≠ 0 := by
      have hne := e5_b_ne_zero (mod5 (i - 1))
      have he' : eZ (i - 1) = add2 (dArr (mod5 (i - 1))) (dArr (next5 (mod5 (i - 1)))) := by
        unfold eZ dZ; rw [show i - 1 + 1 = i by omega, ← mod5_add_one (i - 1), show i - 1 + 1 = i by omega]
      rw [he', nZ_eq_n5]; by_cases hq : Even ((i - 1) / 5)
      · simpa [hq] using hne
      · simp only [hq, ↓reduceIte, dot2, smul2]; dsimp [dot2] at hne; intro h0; apply hne; linarith
    have hr : (hatNuZ (i - 1)).2 = -(hatNuZ (i - 1)).1 *
        (dot2 (eZ (i - 1)) (dZ (i - 1)) / dot2 (eZ (i - 1)) (nZ (i - 1))) := by
      field_simp [hb]; linarith
    rw [h1, ht1, ht2]
    dsimp [dot2] at hu
    rw [hr] at hu ⊢
    linear_combination wiZ (i - 1) * hu
  have hle_x : q.1 - (tZ i).1 ≤
      XZ i + (q.2 - (tZ i).2) * (dot2 (eZ (i - 1)) (dZ (i - 1)) / dot2 (eZ (i - 1)) (nZ (i - 1))) := by
    rw [hs_shift] at hprev'
    have hpos := hatNuZ_pos_fst (i - 1)
    nlinarith
  have hgap : XZ i + (q.2 - (tZ i).2) * (dot2 (eZ (i - 1)) (dZ (i - 1)) / dot2 (eZ (i - 1)) (nZ (i - 1))) <
      XZ (i + 1) + (q.2 - (tZ i).2) * (dot2 (eZ i) (dZ i) / dot2 (eZ i) (nZ i)) := by
    have hL := kappaX_eq_XZ (i - 1) (q.2 - (tZ i).2)
    rw [sub_add_cancel] at hL
    have hR := kappaX_eq_XZ i (q.2 - (tZ i).2)
    rw [hL, hR]
    set k := i / 5
    have hy' : |if Even k then q.2 - (tZ i).2 else -(q.2 - (tZ i).2)| ≤ 1 / 2 := by
      split_ifs
      · exact hy
      · rwa [abs_neg]
    have hg := kappaX_gap_pos (mod5 i) hy'
    have hr : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr
    · have hm0 : mod5 i = 0 := by ext; simp [mod5, hr]
      have hmp : mod5 (i - 1) = 4 := by rw [mod5_sub_one, hm0]; rfl
      have hkp : (i - 1) / 5 = k - 1 := by omega
      rw [hm0] at hg ⊢; rw [hmp, hkp]
      by_cases hk : Even k
      · have hko : ¬ Even (k - 1) := by rw [Int.even_iff] at hk ⊢; omega
        simp only [hk, hko, ↓reduceIte] at hg ⊢; push_cast; linarith
      · have hke : Even (k - 1) := by rw [Int.even_iff] at hk ⊢; omega
        simp only [hk, hke, ↓reduceIte, neg_neg] at hg ⊢; push_cast; linarith
    · have hm1 : mod5 i = 1 := by ext; simp [mod5, hr]
      have hmp : mod5 (i - 1) = 0 := by rw [mod5_sub_one, hm1]; rfl
      have hkp : (i - 1) / 5 = k := by omega
      rw [hm1] at hg ⊢; rw [hmp, hkp]; linarith
    · have hm2 : mod5 i = 2 := by ext; simp [mod5, hr]
      have hmp : mod5 (i - 1) = 1 := by rw [mod5_sub_one, hm2]; rfl
      have hkp : (i - 1) / 5 = k := by omega
      rw [hm2] at hg ⊢; rw [hmp, hkp]; linarith
    · have hm3 : mod5 i = 3 := by ext; simp [mod5, hr]
      have hmp : mod5 (i - 1) = 2 := by rw [mod5_sub_one, hm3]; rfl
      have hkp : (i - 1) / 5 = k := by omega
      rw [hm3] at hg ⊢; rw [hmp, hkp]; linarith
    · have hm4 : mod5 i = 4 := by ext; simp [mod5, hr]
      have hmp : mod5 (i - 1) = 3 := by rw [mod5_sub_one, hm4]; rfl
      have hkp : (i - 1) / 5 = k := by omega
      rw [hm4] at hg ⊢; rw [hmp, hkp]; linarith
  rw [sCoord_eq_mul_x_diff]
  exact mul_neg_of_pos_of_neg (hatNuZ_pos_fst i) (by linarith)

/-- Every `tZ i` satisfies `|(tZ i).2| ≤ Wprime`. -/
lemma abs_tZ_snd_le_Wprime (i : ℤ) : |(tZ i).2| ≤ Wprime := by
  have hbnd : ∀ r : Fin 5, |(hatNu5 r).2| ≤ 1 := by
    intro r; have hu := hatNu5_unit r; dsimp [dot2] at hu
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (hatNu5 r).1]
  have hle : ∀ r : Fin 5, |wiArr r * (hatNu5 r).2| ≤ wiArr r := fun r => by
    rw [abs_mul, abs_of_pos (wiArr_pos r)]; nlinarith [wiArr_pos r, hbnd r]
  have hsum : ∀ r : Fin 5, |(t5 r).2| ≤ Wprime ∧ |shiftB - (t5 r).2| ≤ Wprime := by
    intro r
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4
    have hw0 := wiArr_pos 0; have hw1 := wiArr_pos 1; have hw2 := wiArr_pos 2
    have hw3 := wiArr_pos 3; have hw4 := wiArr_pos 4
    rw [abs_le] at h0 h1 h2 h3 h4
    fin_cases r <;> (constructor <;> rw [abs_le] <;>
      simp only [t5, shiftB, tTotal, stepVec5, add2, smul2, Wprime, Fin.sum_univ_five] <;>
      constructor <;> linarith)
  dsimp only [tZ]; split_ifs
  · exact (hsum (mod5 i)).1
  · exact (hsum (mod5 i)).2

/-- Helper: strict margin on the strip `|q.2 - shiftB / 2| < 1/2 - 3/2 * Wprime`. -/
def wideStrip (q : ℝ × ℝ) : Prop := |q.2 - shiftB / 2| < 1 / 2 - 3 / 2 * Wprime

lemma wideStrip_sub_tZ {q : ℝ × ℝ} (hq : wideStrip q) (i : ℤ) :
    |q.2 - (tZ i).2| < 1 / 2 := by
  have hb := abs_shiftB_le_Wprime
  have ht := abs_tZ_snd_le_Wprime i
  dsimp only [wideStrip] at hq
  rw [abs_lt] at hq ⊢; rw [abs_le] at hb ht
  have hw : 0 < Wprime := by rw [Wprime_eq]; norm_num
  constructor <;> linarith

lemma sCoord_neg_of_prev_le_wide {i : ℤ} {q : ℝ × ℝ} (hq : wideStrip q)
    (hprev : sCoord (i - 1) q ≤ wiZ (i - 1)) : sCoord i q < 0 :=
  sCoord_neg_of_prev_le (wideStrip_sub_tZ hq i).le hprev

/-- Open patch `BendOpen i` covering `T_i^h ∪ R_i^h ∪ T_{i+1}^h`. -/
def BendOpen (i : ℤ) : Set (ℝ × ℝ) :=
  {q | wiZ (i - 1) < sCoord (i - 1) q ∧ sCoord (i + 1) q < 0}

lemma isOpen_BendOpen (i : ℤ) : IsOpen (BendOpen i) := by
  have hc : ∀ j : ℤ, Continuous (sCoord j) := fun j => by
    unfold sCoord dot2 sub2 add2; fun_prop
  exact (isOpen_lt continuous_const (hc (i - 1))).inter (isOpen_lt (hc (i + 1)) continuous_const)

lemma sCoord_neg_step {q : ℝ × ℝ} (hq : wideStrip q) {k : ℤ} (n : ℕ)
    (hk : sCoord k q ≤ wiZ k) : sCoord (k + 1 + n) q < 0 := by
  induction n with
  | zero =>
    simpa using sCoord_neg_of_prev_le_wide hq (i := k + 1) (by simpa using hk)
  | succ n ih =>
    have hw : 0 < wiZ (k + 1 + n) := wiArr_pos (mod5 _)
    have hnext := sCoord_neg_of_prev_le_wide hq (i := k + 1 + n + 1) (by simpa using (ih.le.trans hw.le))
    simpa [add_assoc] using hnext

lemma bendFun_eq_on_overlap {i j : ℤ} {q : ℝ × ℝ} (hq : wideStrip q)
    (hi : q ∈ BendOpen i) (hj : q ∈ BendOpen j) :
    bendFun i q = bendFun j q := by
  have hlt_ord : ∀ a b : ℤ, a + 2 ≤ b → wiZ (b - 1) < sCoord (b - 1) q →
      sCoord (a + 1) q < 0 → False := by
    intro a b hab hb ha
    have hw : 0 < wiZ (a + 1) := wiArr_pos (mod5 _)
    by_cases heq2 : a + 2 = b
    · have : b - 1 = a + 1 := by omega
      rw [this] at hb
      linarith [wiArr_pos (mod5 (a + 1))]
    · have h := sCoord_neg_step hq (b - 1 - (a + 2)).toNat (k := a + 1) (ha.le.trans hw.le)
      have heq : a + 1 + 1 + ((b - 1 - (a + 2)).toNat : ℤ) = b - 1 := by omega
      rw [heq] at h
      have hwb : 0 < wiZ (b - 1) := wiArr_pos (mod5 (b - 1))
      linarith
  by_cases heq : i = j
  · subst heq; rfl
  · by_cases h1 : j = i + 1
    · subst h1
      rw [bendFun_eq_flat_right (by simpa using hj.1.le),
          bendFun_eq_flat_left hi.2.le]
    · by_cases h2 : i = j + 1
      · subst h2
        rw [bendFun_eq_flat_left hj.2.le,
            bendFun_eq_flat_right (by simpa using hi.1.le)]
      · exfalso
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact hlt_ord i j (by omega) hj.1 hi.2
        · exact hlt_ord j i (by omega) hi.1 hj.2

/-! ## Section 6: Global `smoothF`, deck invariance, `C^∞` isometry, embeddedness, `aspect < 3` -/

def gDeckPow (m : ℤ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + (m : ℝ) * (lam + shiftA), if Even m then q.2 else shiftB - q.2)

lemma gDeckPow_zero (q : ℝ × ℝ) : gDeckPow 0 q = q := by
  simp [gDeckPow]

lemma gDeckPow_one (q : ℝ × ℝ) : gDeckPow 1 q = gDeck q := by
  simp [gDeckPow, gDeck]; ring

lemma gDeckPow_add (m n : ℤ) (q : ℝ × ℝ) :
    gDeckPow (m + n) q = gDeckPow m (gDeckPow n q) := by
  unfold gDeckPow
  by_cases hm : Even m <;> by_cases hn : Even n
  · have : Even (m + n) := hm.add hn
    simp [hm, hn, this]; ring
  · have : ¬ Even (m + n) := by rw [Int.even_iff] at hm hn ⊢; omega
    simp [hm, hn, this]; ring
  · have : ¬ Even (m + n) := by rw [Int.even_iff] at hm hn ⊢; omega
    simp [hm, hn, this]; ring
  · have : Even (m + n) := by rw [Int.even_iff] at hm hn ⊢; omega
    simp [hm, hn, this]; ring

lemma wideStrip_gDeckPow (m : ℤ) (q : ℝ × ℝ) :
    wideStrip (gDeckPow m q) ↔ wideStrip q := by
  unfold wideStrip gDeckPow
  split_ifs
  · rfl
  · rw [show shiftB - q.2 - shiftB / 2 = -(q.2 - shiftB / 2) by ring, abs_neg]

lemma sCoord_add_five_mul (i m : ℤ) (q : ℝ × ℝ) :
    sCoord (i + 5 * m) (gDeckPow m q) = sCoord i q := by
  induction m using Int.induction_on with
  | zero => simp [gDeckPow_zero]
  | succ k ih =>
    rw [show i + 5 * (k + 1) = (i + 5 * k) + 5 by ring,
        show (k : ℤ) + 1 = 1 + k by ring, gDeckPow_add, gDeckPow_one,
        sCoord_add_five_gDeck, ih]
  | pred k ih =>
    have h := sCoord_add_five_gDeck (i + 5 * (-(k : ℤ) - 1)) (gDeckPow (-(k : ℤ) - 1) q)
    rw [show i + 5 * (-(k : ℤ) - 1) + 5 = i + 5 * (-(k : ℤ)) by ring,
        ← gDeckPow_one, ← gDeckPow_add,
        show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring] at h
    rw [← h, ih]

lemma bendFun_add_five_mul (i m : ℤ) (q : ℝ × ℝ) :
    bendFun (i + 5 * m) (gDeckPow m q) = bendFun i q := by
  induction m using Int.induction_on with
  | zero => simp [gDeckPow_zero]
  | succ k ih =>
    rw [show i + 5 * (k + 1) = (i + 5 * k) + 5 by ring,
        show (k : ℤ) + 1 = 1 + k by ring, gDeckPow_add, gDeckPow_one,
        bendFun_add_five_gDeck, ih]
  | pred k ih =>
    have h := bendFun_add_five_gDeck (i + 5 * (-(k : ℤ) - 1)) (gDeckPow (-(k : ℤ) - 1) q)
    rw [show i + 5 * (-(k : ℤ) - 1) + 5 = i + 5 * (-(k : ℤ)) by ring,
        ← gDeckPow_one, ← gDeckPow_add,
        show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring] at h
    rw [← h, ih]

lemma exists_bendOpen {q : ℝ × ℝ} (hq : wideStrip q) : ∃ i : ℤ, q ∈ BendOpen i := by
  have hLpos : 0 < lam + shiftA := by linarith [show 0 < lam by rw [lam_eq]; norm_num, shiftA_pos]
  have hn0 : 0 < (hatNuZ 0).1 := hatNuZ_pos_fst 0
  have hs_shift : ∀ m : ℤ, sCoord (5 * m) q =
      sCoord 0 (gDeckPow (-m) q) := fun m => by
    have h := sCoord_add_five_mul 0 m (gDeckPow (-m) q)
    rw [← gDeckPow_add, add_neg_cancel, gDeckPow_zero, zero_add] at h
    exact h
  have hs_lin : ∀ m : ℤ,
      |sCoord (5 * m) q - (sCoord 0 q - (m : ℝ) * (lam + shiftA) * (hatNuZ 0).1)| ≤ 2 := by
    intro m
    rw [hs_shift]
    have hu : |(hatNuZ 0).2| ≤ 1 := by
      have h := hatNuZ_unit 0; dsimp [dot2] at h
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (hatNuZ 0).1]
    have hq_b : |q.2 - shiftB / 2| < 1 / 2 := by
      dsimp only [wideStrip] at hq; linarith [show 0 < Wprime by rw [Wprime_eq]; norm_num]
    unfold sCoord gDeckPow; dsimp [dot2, sub2, add2]
    split_ifs
    · push_cast
      have hrew : ((q.1 + -(m : ℝ) * (lam + shiftA) - (XZ 1 + (tZ 0).1)) * (hatNuZ 0).1 +
          (q.2 - (0 + (tZ 0).2)) * (hatNuZ 0).2) -
          ((q.1 - (XZ 1 + (tZ 0).1)) * (hatNuZ 0).1 + (q.2 - (0 + (tZ 0).2)) * (hatNuZ 0).2 -
          (m : ℝ) * (lam + shiftA) * (hatNuZ 0).1) = 0 := by ring
      rw [hrew]; norm_num
    · push_cast
      have h1 : |shiftB - 2 * q.2| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [(abs_lt.mp hq_b).1, (abs_lt.mp hq_b).2]
      have hmul : |(shiftB - 2 * q.2) * (hatNuZ 0).2| ≤ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg (shiftB - 2 * q.2), abs_nonneg (hatNuZ 0).2]
      have hrew : ((q.1 + -(m : ℝ) * (lam + shiftA) - (XZ 1 + (tZ 0).1)) * (hatNuZ 0).1 +
          (shiftB - q.2 - (0 + (tZ 0).2)) * (hatNuZ 0).2) -
          ((q.1 - (XZ 1 + (tZ 0).1)) * (hatNuZ 0).1 + (q.2 - (0 + (tZ 0).2)) * (hatNuZ 0).2 -
          (m : ℝ) * (lam + shiftA) * (hatNuZ 0).1) = (shiftB - 2 * q.2) * (hatNuZ 0).2 := by ring
      rw [hrew]; exact hmul
  -- Pick `K : ℕ` so `sCoord (5 * K) q < 0` and `wiZ (-5 * K) < sCoord (-5 * K) q`.
  have hstep_pos : 0 < (lam + shiftA) * (hatNuZ 0).1 := mul_pos hLpos hn0
  obtain ⟨K, hK⟩ := exists_nat_gt ((|sCoord 0 q| + 3) / ((lam + shiftA) * (hatNuZ 0).1))
  have hK' : |sCoord 0 q| + 3 < (K : ℝ) * ((lam + shiftA) * (hatNuZ 0).1) :=
    (div_lt_iff₀ hstep_pos).mp hK
  have hpos_K : sCoord (5 * (K : ℤ)) q < 0 := by
    have hb := (abs_le.mp (hs_lin K)).2
    have := (abs_le.mp (le_refl |sCoord 0 q|)).2
    push_cast at hb; linarith [le_abs_self (sCoord 0 q)]
  have hneg_K : wiZ (5 * (-(K : ℤ))) < sCoord (5 * (-(K : ℤ))) q := by
    have hb := (abs_le.mp (hs_lin (-(K : ℤ)))).1
    have hw : wiZ (5 * (-(K : ℤ))) ≤ 1 := by
      exact (wiArr_le _).trans (by norm_num [wParam])
    push_cast at hb; linarith [neg_abs_le (sCoord 0 q)]
  -- Find maximal `j ∈ [0, 2*K]` with `wiZ (5*(-K) + j) < sCoord (5*(-K) + j) q`.
  let P : ℕ → Prop := fun j => wiZ (5 * (-(K : ℤ)) + j) < sCoord (5 * (-(K : ℤ)) + j) q
  classical
  let S := (Finset.range (2 * (5 * K) + 1)).filter P
  have h0_mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, P]; exact ⟨by omega, by simpa using hneg_K⟩
  let jmax := S.max' ⟨0, h0_mem⟩
  have hj_mem : jmax ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hj_P : P jmax := (Finset.mem_filter.mp hj_mem).2
  have hj_lt : jmax < 2 * (5 * K) := by
    have hle := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    by_contra hge
    have heq : jmax = 2 * (5 * K) := by omega
    rw [heq] at hj_P
    dsimp only [P] at hj_P
    rw [show 5 * (-(K : ℤ)) + ↑(2 * (5 * K)) = 5 * (K : ℤ) by push_cast; ring] at hj_P
    have hwk : 0 < wiZ (5 * (K : ℤ)) := wiArr_pos (mod5 _)
    linarith
  have hnext_not : ¬ P (jmax + 1) := by
    intro hnp
    have hmem : jmax + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hnp⟩
    have := Finset.le_max' S (jmax + 1) hmem
    omega
  refine ⟨5 * (-(K : ℤ)) + jmax + 1, ?_, ?_⟩
  · rw [show 5 * (-(K : ℤ)) + jmax + 1 - 1 = 5 * (-(K : ℤ)) + jmax by omega]
    exact hj_P
  · dsimp only [P] at hnext_not; push Not at hnext_not
    have hnext_le : sCoord (5 * (-(K : ℤ)) + jmax + 1) q ≤ wiZ (5 * (-(K : ℤ)) + jmax + 1) := by
      simpa [add_assoc] using hnext_not
    have hlt := sCoord_neg_of_prev_le_wide hq (i := 5 * (-(K : ℤ)) + jmax + 1 + 1) (by simpa using hnext_le)
    simpa [add_assoc] using hlt

open Classical in
def smoothF (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if h : ∃ i : ℤ, q ∈ BendOpen i then bendFun (Classical.choose h) q else (0, 0, 0)

lemma smoothF_eq_bendFun {i : ℤ} {q : ℝ × ℝ} (hq : wideStrip q) (hi : q ∈ BendOpen i) :
    smoothF q = bendFun i q := by
  have hex : ∃ j : ℤ, q ∈ BendOpen j := ⟨i, hi⟩
  simp only [smoothF, dif_pos hex]
  exact bendFun_eq_on_overlap hq (Classical.choose_spec hex) hi

lemma smoothF_gDeckPow {q : ℝ × ℝ} (hq : wideStrip q) (m : ℤ) :
    smoothF (gDeckPow m q) = smoothF q := by
  obtain ⟨i, hi⟩ := exists_bendOpen hq
  have hi' : gDeckPow m q ∈ BendOpen (i + 5 * m) := by
    change wiZ (i + 5 * m - 1) < sCoord (i + 5 * m - 1) (gDeckPow m q) ∧
      sCoord (i + 5 * m + 1) (gDeckPow m q) < 0
    have h1 : i + 5 * m - 1 = (i - 1) + 5 * m := by omega
    have h2 : i + 5 * m + 1 = (i + 1) + 5 * m := by omega
    rw [h1, h2, sCoord_add_five_mul, sCoord_add_five_mul]
    have hw : wiZ ((i - 1) + 5 * m) = wiZ (i - 1) := by
      unfold wiZ; congr 1; ext; simp [mod5]
    rw [hw]; exact hi
  rw [smoothF_eq_bendFun ((wideStrip_gDeckPow m q).mpr hq) hi',
      smoothF_eq_bendFun hq hi, bendFun_add_five_mul]

lemma isOpen_wideStrip : IsOpen {q : ℝ × ℝ | wideStrip q} := by
  unfold wideStrip; exact isOpen_lt (by fun_prop) continuous_const

lemma contDiffAt_smoothF {q : ℝ × ℝ} (hq : wideStrip q) :
    ContDiffAt ℝ ∞ smoothF q := by
  obtain ⟨i, hi⟩ := exists_bendOpen hq
  have heq : smoothF =ᶠ[nhds q] bendFun i := by
    have hopen := (isOpen_wideStrip.inter (isOpen_BendOpen i)).mem_nhds ⟨hq, hi⟩
    filter_upwards [hopen] with p ⟨hpw, hpi⟩
    exact smoothF_eq_bendFun hpw hpi
  exact (contDiff_bendFun i).contDiffAt.congr_of_eventuallyEq heq

/-- Explicit derivative of `bendFun i` at `q` (linear map `ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ`). -/
def bendDeriv (i : ℤ) (q : ℝ × ℝ) (v : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let ds := dot2 v (hatNuZ i)
  let dtau := dot2 v (left2 (hatNuZ i))
  let th := profTheta (sCoord i q / wiZ i)
  let p := add2 (smul2 dtau (tanZ i)) (smul2 (ds * Real.cos th) (nuZ i))
  (p.1, p.2, epsZ i * ds * Real.sin th)

lemma bendDeriv_isometry (i : ℤ) (q v : ℝ × ℝ) :
    let w := bendDeriv i q v
    w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  have hnu := nuZ_unit i
  have htu := tanZ_unit i
  have hnt := dot2_nuZ_tanZ i
  have hhu := hatNuZ_unit i
  have heps : epsZ i ^ 2 = 1 := by unfold epsZ epsArr; split_ifs <;> norm_num
  have hcs := Real.cos_sq_add_sin_sq (profTheta (sCoord i q / wiZ i))
  dsimp only [bendDeriv, add2, smul2]
  set ds := dot2 v (hatNuZ i)
  set dtau := dot2 v (left2 (hatNuZ i))
  set th := profTheta (sCoord i q / wiZ i)
  have hp_sq : (dtau * (tanZ i).1 + ds * Real.cos th * (nuZ i).1) ^ 2 +
      (dtau * (tanZ i).2 + ds * Real.cos th * (nuZ i).2) ^ 2 =
      dtau ^ 2 + ds ^ 2 * Real.cos th ^ 2 := by
    dsimp [dot2] at hnu htu hnt
    linear_combination dtau ^ 2 * htu + (ds * Real.cos th) ^ 2 * hnu +
      2 * dtau * ds * Real.cos th * hnt
  have hds_dtau : ds ^ 2 + dtau ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
    have hperp : dot2 (left2 (hatNuZ i)) (left2 (hatNuZ i)) = 1 := by
      dsimp [dot2, left2] at hhu ⊢; linarith
    have horth : dot2 (hatNuZ i) (left2 (hatNuZ i)) = 0 := by
      dsimp [dot2, left2]; ring
    have := onb_sq hhu hperp horth v
    dsimp only [ds, dtau, dot2] at this ⊢; linarith
  have hlast : (epsZ i * ds * Real.sin th) ^ 2 = ds ^ 2 * Real.sin th ^ 2 := by
    linear_combination ds ^ 2 * Real.sin th ^ 2 * heps
  linear_combination hp_sq + hlast + ds ^ 2 * hcs + hds_dtau

lemma hasFDerivAt_bendFun (i : ℤ) (q : ℝ × ℝ) :
    HasFDerivAt (bendFun i)
      (LinearMap.toContinuousLinearMap
        { toFun := bendDeriv i q
          map_add' := fun u v => by
            ext <;> simp [bendDeriv, dot2, add2, smul2, left2] <;> ring
          map_smul' := fun (c : ℝ) v => by
            ext <;> simp [bendDeriv, dot2, add2, smul2, left2, smul_eq_mul] <;> ring }) q := by
  have hw : wiZ i ≠ 0 := (wiArr_pos (mod5 i)).ne'
  have hs_lin : HasFDerivAt (sCoord i)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v : ℝ × ℝ => dot2 v (hatNuZ i)
          map_add' := fun u v => by dsimp [dot2]; ring
          map_smul' := fun (c : ℝ) v => by simp [dot2, smul_eq_mul]; ring }) q := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
    have hd := ((h1.sub_const (XZ (i + 1) + (tZ i).1)).mul_const (hatNuZ i).1).add
      ((h2.sub_const (tZ i).2).mul_const (hatNuZ i).2)
    have hfun : ((fun p : ℝ × ℝ => (p.1 - (XZ (i + 1) + (tZ i).1)) * (hatNuZ i).1) +
        fun p : ℝ × ℝ => (p.2 - (tZ i).2) * (hatNuZ i).2) = sCoord i := by
      ext p; unfold sCoord; dsimp [dot2, sub2, add2]; ring
    have hd' := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => congrFun hfun.symm p)
    refine hd'.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp [dot2]; ring
  have ht_lin : HasFDerivAt (tauCoord i)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v : ℝ × ℝ => dot2 v (left2 (hatNuZ i))
          map_add' := fun u v => by dsimp [dot2]; ring
          map_smul' := fun (c : ℝ) v => by simp [dot2, smul_eq_mul]; ring }) q := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
    have hd := ((h1.sub_const (XZ (i + 1) + (tZ i).1)).mul_const (left2 (hatNuZ i)).1).add
      ((h2.sub_const (tZ i).2).mul_const (left2 (hatNuZ i)).2)
    have hfun : ((fun p : ℝ × ℝ => (p.1 - (XZ (i + 1) + (tZ i).1)) * (left2 (hatNuZ i)).1) +
        fun p : ℝ × ℝ => (p.2 - (tZ i).2) * (left2 (hatNuZ i)).2) = tauCoord i := by
      ext p; unfold tauCoord; dsimp [dot2, sub2, add2]; ring
    have hd' := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => congrFun hfun.symm p)
    refine hd'.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp [dot2]; ring
  have hs_div := (hs_lin.mul_const (wiZ i)⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => (div_eq_mul_inv (sCoord i p) (wiZ i)).symm)
  have hpx := ((hasDerivAt_profX (sCoord i q / wiZ i)).comp_hasFDerivAt q hs_div).const_mul (wiZ i)
  have hpy := ((hasDerivAt_profY (sCoord i q / wiZ i)).comp_hasFDerivAt q hs_div).const_mul (epsZ i * wiZ i)
  have hc1 := ((ht_lin.mul_const (tanZ i).1).const_add (VZ (i + 1)).1).add (hpx.mul_const (nuZ i).1)
  have hc2 := ((ht_lin.mul_const (tanZ i).2).const_add (VZ (i + 1)).2).add (hpx.mul_const (nuZ i).2)
  have hc3 := hpy.const_add (hScale * (zZ i : ℝ))
  have hprod := hc1.prodMk (hc2.prodMk hc3)
  have hfeq : (fun p : ℝ × ℝ => ((VZ (i + 1)).1 + tauCoord i p * (tanZ i).1 + wiZ i * profX (sCoord i p / wiZ i) * (nuZ i).1,
      (VZ (i + 1)).2 + tauCoord i p * (tanZ i).2 + wiZ i * profX (sCoord i p / wiZ i) * (nuZ i).2,
      hScale * (zZ i : ℝ) + epsZ i * wiZ i * profY (sCoord i p / wiZ i))) = bendFun i := by
    ext p <;> simp [bendFun, creasePt, add2, smul2]
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => congrFun hfeq.symm p)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; ext <;> simp [bendDeriv, add2, smul2] <;> field_simp [hw]

/-! ## Section 7: Exact rational separation certificates for embeddedness (Yaromych 2026, Table 1) -/

private lemma cauchy_le_sq {a b : ℝ × ℝ} {r : ℝ} (_hr : 0 ≤ r) (hb : dot2 b b = 1) :
    (dot2 a (smul2 r b)) ^ 2 ≤ r ^ 2 * dot2 a a := by
  have hcs : (dot2 a b) ^ 2 ≤ dot2 a a * dot2 b b := by
    dsimp [dot2]; nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
  rw [hb, mul_one] at hcs
  have hmul : dot2 a (smul2 r b) = r * dot2 a b := by dsimp [dot2, smul2]; ring
  rw [hmul, mul_pow]
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg r)

private lemma abs_dot_le_of_sq {N u : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) (hu : dot2 u u = 1)
    {M : ℝ} (hM : 0 ≤ M) (hsq : r ^ 2 * dot2 N N < M ^ 2) :
    |dot2 N (smul2 r u)| < M := by
  have hc := cauchy_le_sq (a := N) hr hu
  have hlt : (dot2 N (smul2 r u)) ^ 2 < M ^ 2 := lt_of_le_of_lt hc hsq
  nlinarith [sq_abs (dot2 N (smul2 r u))]

/-- The two crease endpoints `c_r(±1/2)` of piece `r : Fin 5`. -/
def cEnd5 (r : Fin 5) (sgn : ℝ) : ℝ × ℝ :=
  AZ (r.val) (X5 r + LArr r + sgn * (1 / 2) * kSlope5 r, sgn * (1 / 2))

/-- Lower `x`-boundary of flat piece `T_q` at height `y`. -/
private def loX5 (q : Fin 5) (y : ℝ) : ℝ :=
  match q with
  | 0 => kappaX5 4 (-y) - lam
  | 1 => kappaX5 0 y
  | 2 => kappaX5 1 y
  | 3 => kappaX5 2 y
  | 4 => kappaX5 3 y

private def loSlope5 (q : Fin 5) : ℝ :=
  match q with
  | 0 => -kSlope5 4
  | 1 => kSlope5 0
  | 2 => kSlope5 1
  | 3 => kSlope5 2
  | 4 => kSlope5 3

private lemma loX5_eq (q : Fin 5) (y : ℝ) : loX5 q y = loX5 q 0 + y * loSlope5 q := by
  fin_cases q <;> (dsimp [loX5, loSlope5, kappaX5]; ring)

private lemma cEnd5_eq (r : Fin 5) (sgn : ℝ) :
    cEnd5 r sgn = AZ r.val (X5 r + LArr r + (sgn / 2) * kSlope5 r, sgn / 2) := by
  unfold cEnd5; congr 2 <;> ring

lemma sep_c_P (r q : Fin 5) (hbtw : min (zArr r) (zArr (next5 r)) < zArr q ∧
    zArr q < max (zArr r) (zArr (next5 r))) :
    ∃ N : ℝ × ℝ, ∀ (y1 : ℝ) (y2 : ℝ) (x2 : ℝ) (dx : ℝ),
      |y1| ≤ 1 / 2 → |y2| ≤ 1 / 2 →
      loX5 q y2 ≤ x2 → x2 ≤ kappaX5 q y2 →
      0 ≤ dx → dx ≤ wiArr r / 2 →
      dot2 N (add2 (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) (smul2 dx (nuZ r.val))) <
      dot2 N (AZ q.val (x2, y2)) := by
  have hlin_ub : ∀ a b y : ℝ, |y| ≤ 1 / 2 → ∀ M : ℝ,
      a + (-1 / 2) * b ≤ M → a + (1 / 2) * b ≤ M → a + y * b ≤ M := by
    intro a b y hy M h1 h2; rw [abs_le] at hy; nlinarith
  have hlin_lb : ∀ a b y : ℝ, |y| ≤ 1 / 2 → ∀ M : ℝ,
      M ≤ a + (-1 / 2) * b → M ≤ a + (1 / 2) * b → M ≤ a + y * b := by
    intro a b y hy M h1 h2; rw [abs_le] at hy; nlinarith
  have hseg : ∀ (lo hi x : ℝ) (a b : ℝ), lo ≤ x → x ≤ hi → ∀ M : ℝ,
      M ≤ a + lo * b → M ≤ a + hi * b → M ≤ a + x * b := by
    intro lo hi x a b h1 h2 M hm1 hm2
    by_cases hb : 0 ≤ b <;> nlinarith
  have hz_cases : (r = 0 ∧ q = 2) ∨ (r = 0 ∧ q = 4) ∨ (r = 2 ∧ q = 1) ∨
      (r = 3 ∧ q = 1) ∨ (r = 3 ∧ q = 2) := by
    fin_cases r <;> fin_cases q <;> simp [zArr, next5] at hbtw ⊢
  have hcheck : ∀ (N : ℝ × ℝ) (M1 M2 : ℝ),
      M1 < M2 →
      (wiArr r / 2) ^ 2 * dot2 N N < (M2 - M1) ^ 2 →
      dot2 N (cEnd5 r (-1)) ≤ M1 →
      dot2 N (cEnd5 r 1) ≤ M1 →
      M2 ≤ dot2 N (AZ q.val (loX5 q (-1 / 2), -1 / 2)) →
      M2 ≤ dot2 N (AZ q.val (kappaX5 q (-1 / 2), -1 / 2)) →
      M2 ≤ dot2 N (AZ q.val (loX5 q (1 / 2), 1 / 2)) →
      M2 ≤ dot2 N (AZ q.val (kappaX5 q (1 / 2), 1 / 2)) →
      ∀ (y1 y2 x2 dx : ℝ), |y1| ≤ 1 / 2 → |y2| ≤ 1 / 2 →
        loX5 q y2 ≤ x2 → x2 ≤ kappaX5 q y2 → 0 ≤ dx → dx ≤ wiArr r / 2 →
        dot2 N (add2 (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) (smul2 dx (nuZ r.val))) <
        dot2 N (AZ q.val (x2, y2)) := by
    intro N M1 M2 hlt hgap hc1 hc2 hp1 hp2 hp3 hp4 y1 y2 x2 dx hy1 hy2 hx1 hx2 hdx0 hdx1
    have hdot_c : dot2 N (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) ≤ M1 := by
      have heq : ∀ y : ℝ, dot2 N (AZ r.val (X5 r + LArr r + y * kSlope5 r, y)) =
          dot2 N (AZ r.val (X5 r + LArr r, 0)) +
          y * (kSlope5 r * dot2 N (dZ r.val) + dot2 N (nZ r.val)) := fun y => by
        unfold AZ; dsimp [dot2, add2, smul2]; ring
      rw [heq y1]
      apply hlin_ub _ _ y1 hy1 M1
      · rw [cEnd5_eq, heq (-1 / 2)] at hc1; exact hc1
      · rw [cEnd5_eq, heq (1 / 2)] at hc2; exact hc2
    have hdot_p : M2 ≤ dot2 N (AZ q.val (x2, y2)) := by
      have ha_eq : ∀ x y : ℝ, dot2 N (AZ q.val (x, y)) =
          dot2 N (AZ q.val (0, 0)) + x * dot2 N (dZ q.val) + y * dot2 N (nZ q.val) := fun x y => by
        unfold AZ; dsimp [dot2, add2, smul2]; ring
      rw [ha_eq]
      have h1' : M2 ≤ dot2 N (AZ q.val (0, 0)) + loX5 q y2 * dot2 N (dZ q.val) + y2 * dot2 N (nZ q.val) := by
        rw [loX5_eq q y2]
        have h := hlin_lb (dot2 N (AZ q.val (0, 0)) + loX5 q 0 * dot2 N (dZ q.val))
          (loSlope5 q * dot2 N (dZ q.val) + dot2 N (nZ q.val)) y2 hy2 M2
          (by rw [ha_eq, loX5_eq q (-1 / 2)] at hp1; linarith)
          (by rw [ha_eq, loX5_eq q (1 / 2)] at hp3; linarith)
        linarith
      have h2' : M2 ≤ dot2 N (AZ q.val (0, 0)) + kappaX5 q y2 * dot2 N (dZ q.val) + y2 * dot2 N (nZ q.val) := by
        have hk : ∀ y : ℝ, kappaX5 q y = kappaX5 q 0 + y * kSlope5 q := fun y => by dsimp [kappaX5]; ring
        rw [hk y2]
        have h := hlin_lb (dot2 N (AZ q.val (0, 0)) + kappaX5 q 0 * dot2 N (dZ q.val))
          (kSlope5 q * dot2 N (dZ q.val) + dot2 N (nZ q.val)) y2 hy2 M2
          (by rw [ha_eq, hk (-1 / 2)] at hp2; linarith)
          (by rw [ha_eq, hk (1 / 2)] at hp4; linarith)
        linarith
      have hseg_res := hseg _ _ x2 (dot2 N (AZ q.val (0, 0)) + y2 * dot2 N (nZ q.val)) (dot2 N (dZ q.val)) hx1 hx2 M2
        (by linarith) (by linarith)
      linarith
    have hdisp : |dot2 N (smul2 dx (nuZ r.val))| < M2 - M1 := by
      have hsq' : dx ^ 2 * dot2 N N < (M2 - M1) ^ 2 := by
        have : dx ^ 2 ≤ (wiArr r / 2) ^ 2 := by nlinarith
        have hnn : 0 ≤ dot2 N N := by dsimp [dot2]; nlinarith [sq_nonneg N.1, sq_nonneg N.2]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right this hnn) hgap
      exact abs_dot_le_of_sq hdx0 (nuZ_unit r.val) (by linarith) hsq'
    have hadd_eq : dot2 N (add2 (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) (smul2 dx (nuZ r.val))) =
        dot2 N (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) + dot2 N (smul2 dx (nuZ r.val)) := by
      dsimp [dot2, add2]; ring
    rw [hadd_eq]; linarith [(abs_lt.mp hdisp).2]
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  rcases hz_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(-2, 1), hcheck (-2, 1) (-937/1000) (-934/1000) (by norm_num)
      (by rw [wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(-1, 0), hcheck (-1, 0) (-5369/10000) (-5358/10000) (by norm_num)
      (by rw [wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(17, 45), hcheck (17, 45) (-1352/100) (-1347/100) (by norm_num)
      (by rw [wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(5, -13), hcheck (5, -13) (-294/100) (-293/100) (by norm_num)
      (by rw [wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(5, -13), hcheck (5, -13) (-294/100) (-293/100) (by norm_num)
      (by rw [wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, loX5, kappaX5, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩

lemma sep_c_c (r s : Fin 5) (hlt : r.val < s.val)
    (hov : max (min (zArr r) (zArr (next5 r))) (min (zArr s) (zArr (next5 s))) <
           min (max (zArr r) (zArr (next5 r))) (max (zArr s) (zArr (next5 s)))) :
    ∃ N : ℝ × ℝ, ∀ (y1 y2 dx1 dx2 : ℝ),
      |y1| ≤ 1 / 2 → |y2| ≤ 1 / 2 →
      0 ≤ dx1 → dx1 ≤ wiArr r / 2 → 0 ≤ dx2 → dx2 ≤ wiArr s / 2 →
      dot2 N (add2 (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) (smul2 dx1 (nuZ r.val))) <
      dot2 N (add2 (AZ s.val (X5 s + LArr s + y2 * kSlope5 s, y2)) (smul2 dx2 (nuZ s.val))) := by
  have hlin_ub : ∀ a b y : ℝ, |y| ≤ 1 / 2 → ∀ M : ℝ,
      a + (-1 / 2) * b ≤ M → a + (1 / 2) * b ≤ M → a + y * b ≤ M := by
    intro a b y hy M h1 h2; rw [abs_le] at hy; nlinarith
  have hlin_lb : ∀ a b y : ℝ, |y| ≤ 1 / 2 → ∀ M : ℝ,
      M ≤ a + (-1 / 2) * b → M ≤ a + (1 / 2) * b → M ≤ a + y * b := by
    intro a b y hy M h1 h2; rw [abs_le] at hy; nlinarith
  have hcases : (r = 0 ∧ s = 1) ∨ (r = 0 ∧ s = 2) ∨ (r = 0 ∧ s = 3) ∨
      (r = 0 ∧ s = 4) ∨ (r = 1 ∧ s = 2) ∨ (r = 1 ∧ s = 3) ∨ (r = 2 ∧ s = 3) := by
    fin_cases r <;> fin_cases s <;> simp [zArr, next5] at hlt hov ⊢
  have hcheck : ∀ (N : ℝ × ℝ) (M1 M2 : ℝ),
      M1 < M2 →
      ((wiArr r + wiArr s) / 2) ^ 2 * dot2 N N < (M2 - M1) ^ 2 →
      dot2 N (cEnd5 r (-1)) ≤ M1 → dot2 N (cEnd5 r 1) ≤ M1 →
      M2 ≤ dot2 N (cEnd5 s (-1)) → M2 ≤ dot2 N (cEnd5 s 1) →
      ∀ (y1 y2 dx1 dx2 : ℝ), |y1| ≤ 1 / 2 → |y2| ≤ 1 / 2 →
        0 ≤ dx1 → dx1 ≤ wiArr r / 2 → 0 ≤ dx2 → dx2 ≤ wiArr s / 2 →
        dot2 N (add2 (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) (smul2 dx1 (nuZ r.val))) <
        dot2 N (add2 (AZ s.val (X5 s + LArr s + y2 * kSlope5 s, y2)) (smul2 dx2 (nuZ s.val))) := by
    intro N M1 M2 hlt' hgap ha1 ha2 hb1 hb2 y1 y2 dx1 dx2 hy1 hy2 hd10 hd11 hd20 hd21
    have heq : ∀ (k : Fin 5) (y : ℝ), dot2 N (AZ k.val (X5 k + LArr k + y * kSlope5 k, y)) =
        dot2 N (AZ k.val (X5 k + LArr k, 0)) +
        y * (kSlope5 k * dot2 N (dZ k.val) + dot2 N (nZ k.val)) := fun k y => by
      unfold AZ; dsimp [dot2, add2, smul2]; ring
    have h1 : dot2 N (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) ≤ M1 := by
      rw [heq r y1]; apply hlin_ub _ _ y1 hy1 M1
      · rw [cEnd5_eq, heq r (-1 / 2)] at ha1; exact ha1
      · rw [cEnd5_eq, heq r (1 / 2)] at ha2; exact ha2
    have h2 : M2 ≤ dot2 N (AZ s.val (X5 s + LArr s + y2 * kSlope5 s, y2)) := by
      rw [heq s y2]; apply hlin_lb _ _ y2 hy2 M2
      · rw [cEnd5_eq, heq s (-1 / 2)] at hb1; exact hb1
      · rw [cEnd5_eq, heq s (1 / 2)] at hb2; exact hb2
    have hdisp : |dot2 N (smul2 dx1 (nuZ r.val)) - dot2 N (smul2 dx2 (nuZ s.val))| < M2 - M1 := by
      have hm1 : |dot2 N (smul2 dx1 (nuZ r.val))| ≤ dx1 * Real.sqrt (dot2 N N) := by
        have : dot2 N (smul2 dx1 (nuZ r.val)) = dx1 * dot2 N (nuZ r.val) := by dsimp [dot2, smul2]; ring
        rw [this, abs_mul, abs_of_nonneg hd10]
        have hdot_le : |dot2 N (nuZ r.val)| ≤ Real.sqrt (dot2 N N) := by
          have hcs : (dot2 N (nuZ r.val)) ^ 2 ≤ dot2 N N := by
            have h := nuZ_unit r.val; dsimp [dot2] at h ⊢
            nlinarith [sq_nonneg (N.1 * (nuZ r.val).2 - N.2 * (nuZ r.val).1)]
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
        exact mul_le_mul_of_nonneg_left hdot_le hd10
      have hm2 : |dot2 N (smul2 dx2 (nuZ s.val))| ≤ dx2 * Real.sqrt (dot2 N N) := by
        have : dot2 N (smul2 dx2 (nuZ s.val)) = dx2 * dot2 N (nuZ s.val) := by dsimp [dot2, smul2]; ring
        rw [this, abs_mul, abs_of_nonneg hd20]
        have hdot_le : |dot2 N (nuZ s.val)| ≤ Real.sqrt (dot2 N N) := by
          have hcs : (dot2 N (nuZ s.val)) ^ 2 ≤ dot2 N N := by
            have h := nuZ_unit s.val; dsimp [dot2] at h ⊢
            nlinarith [sq_nonneg (N.1 * (nuZ s.val).2 - N.2 * (nuZ s.val).1)]
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
        exact mul_le_mul_of_nonneg_left hdot_le hd20
      have htot : (dx1 + dx2) * Real.sqrt (dot2 N N) < M2 - M1 := by
        have hnn : 0 ≤ dot2 N N := by dsimp [dot2]; nlinarith [sq_nonneg N.1, sq_nonneg N.2]
        have hsq : ((dx1 + dx2) * Real.sqrt (dot2 N N)) ^ 2 < (M2 - M1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hnn]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) hnn) hgap
        nlinarith [mul_nonneg (show 0 ≤ dx1 + dx2 by linarith) (Real.sqrt_nonneg (dot2 N N))]
      have habs : |dot2 N (smul2 dx1 (nuZ r.val)) - dot2 N (smul2 dx2 (nuZ s.val))| ≤
          |dot2 N (smul2 dx1 (nuZ r.val))| + |dot2 N (smul2 dx2 (nuZ s.val))| := abs_sub _ _
      linarith
    have hae : ∀ p v : ℝ × ℝ, dot2 N (add2 p v) = dot2 N p + dot2 N v := fun _ _ => by dsimp [dot2, add2]; ring
    rw [hae, hae]; linarith [(abs_lt.mp hdisp).2]
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(-117, 44), hcheck (-117, 44) (-621/10) (-6185/100) (by norm_num)
      (by rw [wiArr_eq, wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(-1, 0), hcheck (-1, 0) (-53/100) (-27/100) (by norm_num)
      (by rw [wiArr_eq, wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(-1, 1), hcheck (-1, 1) (-21/100) (-7/100) (by norm_num)
      (by rw [wiArr_eq, wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(-1, 0), hcheck (-1, 0) (-5370/10000) (-5358/10000) (by norm_num)
      (by rw [wiArr_eq, wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(-150, -397), hcheck (-150, -397) (1188/10) (1193/10) (by norm_num)
      (by rw [wiArr_eq, wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(-5, 13), hcheck (-5, 13) (293/100) (294/100) (by norm_num)
      (by rw [wiArr_eq, wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩
  · exact ⟨(195, 748), hcheck (195, 748) (-165) (271) (by norm_num)
      (by rw [wiArr_eq, wiArr_eq]; norm_num [dot2])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])
      (by norm_num [cEnd5, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, kSlope5, next5, n5, dot2, add2, smul2, left2, hm0, hm1, hm2, hm3, hm4])⟩

/-! ## Section 8: Global embeddedness and `paperBand_lt_three` -/

private lemma AZ_inj (r : Fin 5) : Function.Injective (AZ r.val) := by
  intro p1 p2 heq
  have hd := dArr_unit (mod5 r.val)
  have hn := dot2_nZ_nZ r.val
  have hdn := dot2_dZ_nZ r.val
  have hsub : add2 (smul2 p1.1 (dZ r.val)) (smul2 p1.2 (nZ r.val)) =
              add2 (smul2 p2.1 (dZ r.val)) (smul2 p2.2 (nZ r.val)) := by
    unfold AZ at heq; ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
      dsimp [add2, smul2] at this ⊢ <;> linarith
  have h1 : dot2 (add2 (smul2 p1.1 (dZ r.val)) (smul2 p1.2 (nZ r.val))) (dZ r.val) =
            dot2 (add2 (smul2 p2.1 (dZ r.val)) (smul2 p2.2 (nZ r.val))) (dZ r.val) :=
    congrArg (fun v => dot2 v (dZ r.val)) hsub
  have h2 : dot2 (add2 (smul2 p1.1 (dZ r.val)) (smul2 p1.2 (nZ r.val))) (nZ r.val) =
            dot2 (add2 (smul2 p2.1 (dZ r.val)) (smul2 p2.2 (nZ r.val))) (nZ r.val) :=
    congrArg (fun v => dot2 v (nZ r.val)) hsub
  have hx : p1.1 = p2.1 := by
    dsimp [dot2, add2, smul2, dZ] at hd hn hdn h1 h2
    linear_combination h1 - p1.1 * hd + p2.1 * hd - p1.2 * hdn + p2.2 * hdn
  have hy : p1.2 = p2.2 := by
    dsimp [dot2, add2, smul2, dZ] at hd hn hdn h1 h2
    linear_combination h2 - p1.2 * hn + p2.2 * hn - p1.1 * hdn + p2.1 * hdn
  exact Prod.ext hx hy

private lemma flat_trap_bounds (r : Fin 5) {q : ℝ × ℝ} (hq : wideStrip q)
    (hprev : wiZ (r.val - 1) ≤ sCoord (r.val - 1) q) (hcur : sCoord r.val q ≤ 0) :
    let p := sub2 q (tZ r.val)
    |p.2| ≤ 1 / 2 ∧ loX5 r p.2 ≤ p.1 ∧ p.1 ≤ kappaX5 r p.2 := by
  have hy : |q.2 - (tZ r.val).2| ≤ 1 / 2 := (wideStrip_sub_tZ hq r.val).le
  have hmod : mod5 (r.val : ℤ) = r := by fin_cases r <;> decide
  have hdiv : ((r.val : ℤ) / 5) = 0 := by fin_cases r <;> omega
  have hupper : q.1 - (tZ r.val).1 ≤ kappaX5 r (q.2 - (tZ r.val).2) := by
    rw [sCoord_eq_mul_x_diff] at hcur
    have hpos := hatNuZ_pos_fst r.val
    have hx : q.1 - (tZ r.val).1 ≤ XZ (r.val + 1) +
        (q.2 - (tZ r.val).2) * (dot2 (eZ r.val) (dZ r.val) / dot2 (eZ r.val) (nZ r.val)) := by
      nlinarith
    rw [kappaX_eq_XZ, hmod, hdiv] at hx
    simpa using hx
  have hlower : loX5 r (q.2 - (tZ r.val).2) ≤ q.1 - (tZ r.val).1 := by
    have ht : tZ r.val = add2 (tZ (r.val - 1)) (smul2 (wiZ (r.val - 1)) (hatNuZ (r.val - 1))) := by
      have := tZ_succ (r.val - 1); rwa [sub_add_cancel] at this
    have hu := hatNuZ_unit (r.val - 1)
    have h1 := sCoord_eq_mul_x_diff (r.val - 1) q
    rw [sub_add_cancel] at h1
    have ht1 : (tZ r.val).1 = (tZ (r.val - 1)).1 + wiZ (r.val - 1) * (hatNuZ (r.val - 1)).1 :=
      congrArg Prod.fst ht
    have ht2 : (tZ r.val).2 = (tZ (r.val - 1)).2 + wiZ (r.val - 1) * (hatNuZ (r.val - 1)).2 :=
      congrArg Prod.snd ht
    have hp := hatNuZ_perp_eZ (r.val - 1)
    have hb : dot2 (eZ (r.val - 1)) (nZ (r.val - 1)) ≠ 0 := by
      have hne := e5_b_ne_zero (mod5 (r.val - 1))
      have he' : eZ (r.val - 1) = add2 (dArr (mod5 (r.val - 1))) (dArr (next5 (mod5 (r.val - 1)))) := by
        unfold eZ dZ; rw [show (r.val : ℤ) - 1 + 1 = r.val by omega, ← mod5_add_one (r.val - 1),
          show (r.val : ℤ) - 1 + 1 = r.val by omega]
      rw [he', nZ_eq_n5]; by_cases hqv : Even (((r.val : ℤ) - 1) / 5)
      · simpa [hqv] using hne
      · simp only [hqv, ↓reduceIte, dot2, smul2]; dsimp [dot2] at hne; intro h0; apply hne; linarith
    have hr : (hatNuZ (r.val - 1)).2 = -(hatNuZ (r.val - 1)).1 *
        (dot2 (eZ (r.val - 1)) (dZ (r.val - 1)) / dot2 (eZ (r.val - 1)) (nZ (r.val - 1))) := by
      field_simp [hb]; linarith
    have hs_shift : sCoord (r.val - 1) q - wiZ (r.val - 1) =
        (hatNuZ (r.val - 1)).1 * (q.1 - (tZ r.val).1 - (XZ r.val +
          (q.2 - (tZ r.val).2) * (dot2 (eZ (r.val - 1)) (dZ (r.val - 1)) /
            dot2 (eZ (r.val - 1)) (nZ (r.val - 1))))) := by
      rw [h1, ht1, ht2]; dsimp [dot2] at hu; rw [hr] at hu ⊢; linear_combination wiZ (r.val - 1) * hu
    have hpos := hatNuZ_pos_fst (r.val - 1)
    have hge : XZ r.val + (q.2 - (tZ r.val).2) *
        (dot2 (eZ (r.val - 1)) (dZ (r.val - 1)) / dot2 (eZ (r.val - 1)) (nZ (r.val - 1))) ≤
        q.1 - (tZ r.val).1 := by nlinarith
    have hL := kappaX_eq_XZ (r.val - 1) (q.2 - (tZ r.val).2)
    rw [sub_add_cancel] at hL
    rw [hL] at hge
    fin_cases r
    · have hm4 : mod5 (-1) = 4 := by decide
      have hd1 : ((-1 : ℤ) / 5) = -1 := by decide
      have hodd : ¬ Even (-1 : ℤ) := by decide
      dsimp [loX5] at hge ⊢
      have hge' : (((-1 : ℤ) / 5 : ℤ) : ℝ) * lam + kappaX5 (mod5 (-1)) (if Even (-1 : ℤ) then q.2 - (tZ 0).2 else -(q.2 - (tZ 0).2)) ≤ q.1 - (tZ 0).1 := hge
      rw [hm4, hd1, if_neg hodd] at hge'; push_cast at hge'; linarith
    · have hm0 : mod5 0 = 0 := by decide
      dsimp [loX5] at hge ⊢; simp [hm0] at hge; exact hge
    · have hm1 : mod5 1 = 1 := by decide
      dsimp [loX5] at hge ⊢; simp [hm1] at hge; exact hge
    · have hm2 : mod5 2 = 2 := by decide
      dsimp [loX5] at hge ⊢; simp [hm2] at hge; exact hge
    · have hm3 : mod5 3 = 3 := by decide
      dsimp [loX5] at hge ⊢; simp [hm3] at hge; exact hge
  exact ⟨hy, hlower, hupper⟩

private lemma bend_xy_decomp (r : Fin 5) {q : ℝ × ℝ} (hq : wideStrip q)
    (hs0 : 0 ≤ sCoord r.val q) (hs1 : sCoord r.val q ≤ wiArr r) :
    ∃ y1 dx : ℝ, |y1| ≤ 1 / 2 ∧ 0 ≤ dx ∧ dx ≤ wiArr r / 2 ∧
      (bendFun r.val q).1 = (add2 (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) (smul2 dx (nuZ r.val))).1 ∧
      (bendFun r.val q).2.1 = (add2 (AZ r.val (X5 r + LArr r + y1 * kSlope5 r, y1)) (smul2 dx (nuZ r.val))).2 := by
  set s := sCoord r.val q
  set tau := tauCoord r.val q
  set qc : ℝ × ℝ := (q.1 - s * (hatNuZ r.val).1, q.2 - s * (hatNuZ r.val).2)
  have hmod : mod5 (r.val : ℤ) = r := by fin_cases r <;> decide
  have hdiv : ((r.val : ℤ) / 5) = 0 := by fin_cases r <;> omega
  have hwi : wiZ r.val = wiArr r := by unfold wiZ; rw [hmod]
  have hwpos : 0 < wiArr r := wiArr_pos r
  have hsc : sCoord r.val qc = 0 := by
    have hu := hatNuZ_unit r.val
    have hsd : s = (q.1 - (XZ (r.val + 1) + (tZ r.val).1)) * (hatNuZ r.val).1 + (q.2 - (tZ r.val).2) * (hatNuZ r.val).2 := by
      dsimp only [s, sCoord, dot2, sub2, add2]; ring
    dsimp only [sCoord, qc, dot2, sub2, add2] at hu ⊢
    linear_combination -hsd - s * hu
  have htc : tauCoord r.val qc = tau := by
    have horth : dot2 (hatNuZ r.val) (left2 (hatNuZ r.val)) = 0 := by dsimp [dot2, left2]; ring
    dsimp only [tauCoord, qc, tau, dot2, sub2, add2, left2] at horth ⊢
    linear_combination -s * horth
  have hcr : creasePt r.val tau = AZ r.val (sub2 qc (tZ r.val)) := by
    have h := AZ_eq_decomp r.val qc
    rw [hsc, htc] at h
    have hz : smul2 (0 : ℝ) (nuZ r.val) = (0, 0) := by ext <;> simp [smul2]
    rw [hz] at h
    simpa [add2, smul2] using h.symm
  have hx_eq : (sub2 qc (tZ r.val)).1 = X5 r + LArr r + (sub2 qc (tZ r.val)).2 * kSlope5 r := by
    rw [sCoord_eq_mul_x_diff] at hsc
    have hpos := hatNuZ_pos_fst r.val
    have hx : qc.1 - (tZ r.val).1 = XZ (r.val + 1) +
        (qc.2 - (tZ r.val).2) * (dot2 (eZ r.val) (dZ r.val) / dot2 (eZ r.val) (nZ r.val)) := by
      nlinarith
    rw [kappaX_eq_XZ, hmod, hdiv] at hx
    simpa [sub2, kappaX5] using hx
  have hy1_le : |(sub2 qc (tZ r.val)).2| ≤ 1 / 2 := by
    have ht : (tZ (r.val + 1)).2 = (tZ r.val).2 + wiArr r * (hatNuZ r.val).2 := by
      rw [← hwi]; exact congrArg Prod.snd (tZ_succ r.val)
    have hlam : 0 ≤ s / wiArr r ∧ s / wiArr r ≤ 1 :=
      ⟨div_nonneg hs0 hwpos.le, (div_le_one hwpos).mpr hs1⟩
    have hconv : (sub2 qc (tZ r.val)).2 =
        (1 - s / wiArr r) * (q.2 - (tZ r.val).2) + (s / wiArr r) * (q.2 - (tZ (r.val + 1)).2) := by
      dsimp [sub2, qc]; rw [ht]; field_simp [hwpos.ne']; ring
    have ha := (wideStrip_sub_tZ hq r.val).le
    have hb := (wideStrip_sub_tZ hq (r.val + 1)).le
    rw [hconv, abs_le]; rw [abs_le] at ha hb
    constructor <;> nlinarith
  refine ⟨(sub2 qc (tZ r.val)).2, wiArr r * profX (s / wiArr r), hy1_le, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hwpos.le (profX_nonneg ⟨div_nonneg hs0 hwpos.le, (div_le_one hwpos).mpr hs1⟩)
  · have hpx := profX_le_half ⟨div_nonneg hs0 hwpos.le, (div_le_one hwpos).mpr hs1⟩
    nlinarith
  · dsimp only [bendFun]; rw [hwi, hcr, show sub2 qc (tZ r.val) = (X5 r + LArr r + (sub2 qc (tZ r.val)).2 * kSlope5 r, (sub2 qc (tZ r.val)).2) from Prod.ext hx_eq rfl]
  · dsimp only [bendFun]; rw [hwi, hcr, show sub2 qc (tZ r.val) = (X5 r + LArr r + (sub2 qc (tZ r.val)).2 * kSlope5 r, (sub2 qc (tZ r.val)).2) from Prod.ext hx_eq rfl]

private lemma bend_z_bounds (r : Fin 5) {q : ℝ × ℝ}
    (hs0 : 0 < sCoord r.val q) (hs1 : sCoord r.val q < wiArr r) :
    hScale * (min (zArr r) (zArr (next5 r)) : ℝ) < (bendFun r.val q).2.2 ∧
    (bendFun r.val q).2.2 < hScale * (max (zArr r) (zArr (next5 r)) : ℝ) := by
  have hmod : mod5 (r.val : ℤ) = r := by fin_cases r <;> decide
  have hwi : wiZ r.val = wiArr r := by unfold wiZ; rw [hmod]
  have hwpos : 0 < wiArr r := wiArr_pos r
  have hu : sCoord r.val q / wiArr r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hs0 hwpos, (div_lt_one hwpos).mpr hs1⟩
  have hpy0 : 0 < profY (sCoord r.val q / wiArr r) := by
    simpa [profY_zero] using profY_strictMonoOn
      (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu.1.le, hu.2.le⟩ hu.1
  have hpy1 : profY (sCoord r.val q / wiArr r) < profEta := by
    simpa [profEta] using profY_strictMonoOn
      ⟨hu.1.le, hu.2.le⟩ (Set.right_mem_Icc.mpr (by norm_num)) hu.2
  have hstep : hScale * (zZ (r.val + 1) : ℝ) = hScale * (zZ r.val : ℝ) + epsZ r.val * wiArr r * profEta := by
    rw [← hwi]; exact (hScale_step r.val).symm
  have hzr : zZ r.val = zArr r := by unfold zZ; rw [hmod]
  have hzn : zZ (r.val + 1) = zArr (next5 r) := by unfold zZ; rw [mod5_add_one, hmod]
  rw [hzr] at hstep; rw [hzn] at hstep
  have hz : (bendFun r.val q).2.2 = hScale * (zArr r : ℝ) + epsZ r.val * wiArr r * profY (sCoord r.val q / wiArr r) := by
    dsimp only [bendFun]; rw [hwi, hzr]
  have heps : epsZ r.val = 1 ∨ epsZ r.val = -1 := by
    unfold epsZ epsArr; split_ifs <;> [left; right] <;> rfl
  rw [hz]
  rcases heps with he | he
  · rw [he] at hstep ⊢
    have hlt : (zArr r : ℝ) < (zArr (next5 r) : ℝ) := by
      have : 0 < hScale := hScale_pos
      nlinarith [profEta_pos]
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    constructor <;> nlinarith
  · rw [he] at hstep ⊢
    have hgt : (zArr (next5 r) : ℝ) < (zArr r : ℝ) := by
      have : 0 < hScale := hScale_pos
      nlinarith [profEta_pos]
    rw [min_eq_right hgt.le, max_eq_left hgt.le]
    constructor <;> nlinarith

private lemma classify_point {q : ℝ × ℝ} (hq : wideStrip q) :
    (∃ (m : ℤ) (r : Fin 5),
      let q' := gDeckPow (-m) q
      wiZ (r.val - 1) ≤ sCoord (r.val - 1) q' ∧ sCoord r.val q' ≤ 0 ∧
      smoothF q = flatFun r.val q') ∨
    (∃ (m : ℤ) (r : Fin 5),
      let q' := gDeckPow (-m) q
      0 < sCoord r.val q' ∧ sCoord r.val q' < wiArr r ∧
      smoothF q = bendFun r.val q') := by
  obtain ⟨i, hi⟩ := exists_bendOpen hq
  have hsf : smoothF q = bendFun i q := smoothF_eq_bendFun hq hi
  have hmod_val : ∀ k : ℤ, ((mod5 k).val : ℤ) = k % 5 := fun k => by
    unfold mod5; dsimp; exact Int.toNat_of_nonneg (Int.emod_nonneg k (by norm_num))
  have shift_flat : ∀ (j : ℤ), wiZ (j - 1) ≤ sCoord (j - 1) q → sCoord j q ≤ 0 →
      smoothF q = flatFun j q →
      ∃ (m : ℤ) (r : Fin 5),
        wiZ (r.val - 1) ≤ sCoord (r.val - 1) (gDeckPow (-m) q) ∧
        sCoord r.val (gDeckPow (-m) q) ≤ 0 ∧
        smoothF q = flatFun r.val (gDeckPow (-m) q) := by
    intro j hp hc hf
    refine ⟨j / 5, mod5 j, ?_, ?_, ?_⟩
    · have h1 := sCoord_add_five_mul ((mod5 j).val - 1) (j / 5) (gDeckPow (-(j / 5)) q)
      rw [← gDeckPow_add, add_neg_cancel, gDeckPow_zero] at h1
      have hj : ((mod5 j).val : ℤ) - 1 + 5 * (j / 5) = j - 1 := by rw [hmod_val]; omega
      rw [hj] at h1
      have hwi : wiZ (j - 1) = wiZ ((mod5 j).val - 1) := by
        unfold wiZ; congr 1; ext; simp [mod5]; omega
      rw [← hwi, ← h1]; exact hp
    · have h1 := sCoord_add_five_mul (mod5 j).val (j / 5) (gDeckPow (-(j / 5)) q)
      rw [← gDeckPow_add, add_neg_cancel, gDeckPow_zero] at h1
      have hj : ((mod5 j).val : ℤ) + 5 * (j / 5) = j := by rw [hmod_val]; omega
      rw [hj] at h1; rw [← h1]; exact hc
    · have hc' : sCoord (mod5 j).val (gDeckPow (-(j / 5)) q) ≤ 0 := by
        have h1 := sCoord_add_five_mul (mod5 j).val (j / 5) (gDeckPow (-(j / 5)) q)
        rw [← gDeckPow_add, add_neg_cancel, gDeckPow_zero] at h1
        have hj : ((mod5 j).val : ℤ) + 5 * (j / 5) = j := by rw [hmod_val]; omega
        rw [hj] at h1; rw [← h1]; exact hc
      have hb := bendFun_add_five_mul (mod5 j).val (j / 5) (gDeckPow (-(j / 5)) q)
      rw [← gDeckPow_add, add_neg_cancel, gDeckPow_zero] at hb
      have hj : ((mod5 j).val : ℤ) + 5 * (j / 5) = j := by rw [hmod_val]; omega
      rw [hj] at hb
      rw [hf, ← bendFun_eq_flat_left hc, hb, bendFun_eq_flat_left hc']
  by_cases h1 : sCoord i q ≤ 0
  · exact Or.inl (shift_flat i hi.1.le h1 (by rw [hsf, bendFun_eq_flat_left h1]))
  · by_cases h2 : wiZ i ≤ sCoord i q
    · exact Or.inl (shift_flat (i + 1) (by simpa using h2) hi.2.le (by rw [hsf, bendFun_eq_flat_right h2]))
    · right
      refine ⟨i / 5, mod5 i, ?_, ?_, ?_⟩
      · have hs := sCoord_add_five_mul (mod5 i).val (i / 5) (gDeckPow (-(i / 5)) q)
        rw [← gDeckPow_add, add_neg_cancel, gDeckPow_zero] at hs
        have hj : ((mod5 i).val : ℤ) + 5 * (i / 5) = i := by rw [hmod_val]; omega
        rw [hj] at hs; rw [← hs]; exact lt_of_not_ge h1
      · have hs := sCoord_add_five_mul (mod5 i).val (i / 5) (gDeckPow (-(i / 5)) q)
        rw [← gDeckPow_add, add_neg_cancel, gDeckPow_zero] at hs
        have hj : ((mod5 i).val : ℤ) + 5 * (i / 5) = i := by rw [hmod_val]; omega
        rw [hj] at hs; rw [← hs]; exact lt_of_not_ge h2
      · have hb := bendFun_add_five_mul (mod5 i).val (i / 5) (gDeckPow (-(i / 5)) q)
        rw [← gDeckPow_add, add_neg_cancel, gDeckPow_zero] at hb
        have hj : ((mod5 i).val : ℤ) + 5 * (i / 5) = i := by rw [hmod_val]; omega
        rw [hj] at hb; rw [hsf, hb]

lemma injective_smoothF {q1 q2 : ℝ × ℝ} (hq1 : wideStrip q1) (hq2 : wideStrip q2)
    (heq : smoothF q1 = smoothF q2) : ∃ m : ℤ, q2 = gDeckPow m q1 := by
  have hzArr_inj : ∀ r s : Fin 5, zArr r = zArr s → r = s := by decide
  have hflat_eq_z : ∀ (r : Fin 5) (p : ℝ × ℝ), (flatFun r.val p).2.2 = hScale * (zArr r : ℝ) := by
    intro r p; dsimp [flatFun]; unfold zZ
    rw [show mod5 (r.val : ℤ) = r by fin_cases r <;> decide]
  have hsep_flat_bend : ∀ (r q : Fin 5) (p1 p2 : ℝ × ℝ),
      wideStrip p1 → wideStrip p2 →
      0 < sCoord r.val p1 → sCoord r.val p1 < wiArr r →
      wiZ (q.val - 1) ≤ sCoord (q.val - 1) p2 → sCoord q.val p2 ≤ 0 →
      bendFun r.val p1 ≠ flatFun q.val p2 := by
    intro r q p1 p2 hp1 hp2 hs0 hs1 hf1 hf2 hb
    have hz1 := bend_z_bounds r hs0 hs1
    have hz2 : (flatFun q.val p2).2.2 = hScale * (zArr q : ℝ) := hflat_eq_z q p2
    have hzeq := congrArg (fun v => v.2.2) hb
    rw [hz2] at hzeq
    have hbtw : min (zArr r) (zArr (next5 r)) < zArr q ∧ zArr q < max (zArr r) (zArr (next5 r)) := by
      have hp := hScale_pos
      have h1 : (min (zArr r) (zArr (next5 r)) : ℝ) < (zArr q : ℝ) := by nlinarith
      have h2 : (zArr q : ℝ) < (max (zArr r) (zArr (next5 r)) : ℝ) := by nlinarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    obtain ⟨N, hN⟩ := sep_c_P r q hbtw
    obtain ⟨y1, dx, hy1, hdx0, hdx1, hx1, hy1'⟩ := bend_xy_decomp r hp1 hs0.le hs1.le
    obtain ⟨hy2, hlo2, hhi2⟩ := flat_trap_bounds q hp2 hf1 hf2
    have hlt := hN y1 (sub2 p2 (tZ q.val)).2 (sub2 p2 (tZ q.val)).1 dx hy1 hy2 hlo2 hhi2 hdx0 hdx1
    have hxy : ((bendFun r.val p1).1, (bendFun r.val p1).2.1) = ((flatFun q.val p2).1, (flatFun q.val p2).2.1) :=
      Prod.ext (congrArg (fun v : ℝ × ℝ × ℝ => v.1) hb) (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hb)
    have hdot := congrArg (dot2 N) hxy
    dsimp [flatFun] at hdot
    rw [hx1, hy1'] at hdot
    linarith
  rcases classify_point hq1 with ⟨m1, r1, hr1a, hr1b, hf1⟩ | ⟨m1, r1, hr1a, hr1b, hf1⟩ <;>
  rcases classify_point hq2 with ⟨m2, r2, hr2a, hr2b, hf2⟩ | ⟨m2, r2, hr2a, hr2b, hf2⟩
  · -- Flat vs Flat
    set p1 := gDeckPow (-m1) q1
    set p2 := gDeckPow (-m2) q2
    have hfeq : flatFun r1.val p1 = flatFun r2.val p2 := by rw [← hf1, ← hf2, heq]
    have hzeq : hScale * (zArr r1 : ℝ) = hScale * (zArr r2 : ℝ) := by
      have := congrArg (fun v => v.2.2) hfeq; rwa [hflat_eq_z, hflat_eq_z] at this
    have hz : zArr r1 = zArr r2 := by
      have : (zArr r1 : ℝ) = (zArr r2 : ℝ) := mul_left_cancel₀ hScale_pos.ne' hzeq
      exact_mod_cast this
    have hr : r1 = r2 := hzArr_inj r1 r2 hz
    subst hr
    have hA : AZ r1.val (sub2 p1 (tZ r1.val)) = AZ r1.val (sub2 p2 (tZ r1.val)) :=
      Prod.ext (congrArg (fun v : ℝ × ℝ × ℝ => v.1) hfeq) (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hfeq)
    have hsub : sub2 p1 (tZ r1.val) = sub2 p2 (tZ r1.val) := AZ_inj r1 hA
    have hp : p2 = p1 := by
      ext <;> [have := congrArg Prod.fst hsub; have := congrArg Prod.snd hsub] <;>
        dsimp [sub2] at this <;> linarith
    refine ⟨m2 - m1, ?_⟩
    have := congrArg (gDeckPow m2) hp
    dsimp [p1, p2] at this
    rw [← gDeckPow_add, ← gDeckPow_add, add_neg_cancel, gDeckPow_zero, show m2 + -m1 = m2 - m1 by omega] at this
    exact this
  · -- Flat vs Bend
    exfalso
    exact hsep_flat_bend r2 r1 (gDeckPow (-m2) q2) (gDeckPow (-m1) q1)
      ((wideStrip_gDeckPow _ _).mpr hq2) ((wideStrip_gDeckPow _ _).mpr hq1)
      hr2a hr2b hr1a hr1b (by rw [← hf2, ← hf1, heq])
  · -- Bend vs Flat
    exfalso
    exact hsep_flat_bend r1 r2 (gDeckPow (-m1) q1) (gDeckPow (-m2) q2)
      ((wideStrip_gDeckPow _ _).mpr hq1) ((wideStrip_gDeckPow _ _).mpr hq2)
      hr1a hr1b hr2a hr2b (by rw [← hf1, ← hf2, heq])
  · -- Bend vs Bend
    set p1 := gDeckPow (-m1) q1
    set p2 := gDeckPow (-m2) q2
    have hbeq : bendFun r1.val p1 = bendFun r2.val p2 := by rw [← hf1, ← hf2, heq]
    by_cases hr : r1 = r2
    · subst hr
      have hmod : mod5 (r1.val : ℤ) = r1 := by fin_cases r1 <;> decide
      have hwi : wiZ r1.val = wiArr r1 := by unfold wiZ; rw [hmod]
      have hwpos : 0 < wiArr r1 := wiArr_pos r1
      have hzeq := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hbeq
      dsimp only [bendFun] at hzeq
      rw [hwi] at hzeq
      have heps_ne : epsZ r1.val ≠ 0 := by unfold epsZ epsArr; split_ifs <;> norm_num
      have hpyeq : profY (sCoord r1.val p1 / wiArr r1) = profY (sCoord r1.val p2 / wiArr r1) := by
        have := add_left_cancel hzeq
        exact mul_left_cancel₀ (mul_ne_zero heps_ne hwpos.ne') this
      have hsu : sCoord r1.val p1 / wiArr r1 = sCoord r1.val p2 / wiArr r1 :=
        profY_strictMonoOn.injOn
          ⟨(div_pos hr1a hwpos).le, (div_lt_one hwpos).mpr hr1b |>.le⟩
          ⟨(div_pos hr2a hwpos).le, (div_lt_one hwpos).mpr hr2b |>.le⟩ hpyeq
      have hs : sCoord r1.val p1 = sCoord r1.val p2 :=
        (div_left_inj' hwpos.ne').mp hsu
      have hxy : ((bendFun r1.val p1).1, (bendFun r1.val p1).2.1) = ((bendFun r1.val p2).1, (bendFun r1.val p2).2.1) :=
        Prod.ext (congrArg (fun v : ℝ × ℝ × ℝ => v.1) hbeq) (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hbeq)
      dsimp only [bendFun] at hxy
      rw [hwi, hs] at hxy
      have hcr : creasePt r1.val (tauCoord r1.val p1) = creasePt r1.val (tauCoord r1.val p2) := by
        ext <;> [have := congrArg Prod.fst hxy; have := congrArg Prod.snd hxy] <;>
          dsimp [add2, smul2] at this <;> linarith
      have htu : dot2 (tanZ r1.val) (tanZ r1.val) = 1 := tanZ_unit r1.val
      have htau : tauCoord r1.val p1 = tauCoord r1.val p2 := by
        have hd := congrArg (fun v => dot2 v (tanZ r1.val)) hcr
        unfold creasePt at hd
        dsimp [dot2, add2, smul2] at hd htu
        linear_combination hd - tauCoord r1.val p1 * htu + tauCoord r1.val p2 * htu
      have hp : p2 = p1 := by
        have hu := hatNuZ_unit r1.val
        have hperp : dot2 (left2 (hatNuZ r1.val)) (left2 (hatNuZ r1.val)) = 1 := by
          dsimp [dot2, left2] at hu ⊢; linarith
        have horth : dot2 (hatNuZ r1.val) (left2 (hatNuZ r1.val)) = 0 := by dsimp [dot2, left2]; ring
        have hdiff : sub2 p2 (add2 (XZ (r1.val + 1), 0) (tZ r1.val)) =
                     sub2 p1 (add2 (XZ (r1.val + 1), 0) (tZ r1.val)) := by
          apply onb_eq hu hperp horth
          · exact hs.symm
          · exact htau.symm
        ext <;> [have := congrArg Prod.fst hdiff; have := congrArg Prod.snd hdiff] <;>
          dsimp [sub2, add2] at this <;> linarith
      refine ⟨m2 - m1, ?_⟩
      have := congrArg (gDeckPow m2) hp
      dsimp [p1, p2] at this
      rw [← gDeckPow_add, ← gDeckPow_add, add_neg_cancel, gDeckPow_zero, show m2 + -m1 = m2 - m1 by omega] at this
      exact this
    · exfalso
      have hpair : ∀ (a b : Fin 5) (pa pb : ℝ × ℝ),
          wideStrip pa → wideStrip pb → a.val < b.val →
          0 < sCoord a.val pa → sCoord a.val pa < wiArr a →
          0 < sCoord b.val pb → sCoord b.val pb < wiArr b →
          bendFun a.val pa ≠ bendFun b.val pb := by
        intro a b pa pb hpa hpb hlt hsa0 hsa1 hsb0 hsb1 hb
        have hza := bend_z_bounds a hsa0 hsa1
        have hzb := bend_z_bounds b hsb0 hsb1
        have hzeq := congrArg (fun v => v.2.2) hb
        have hov : max (min (zArr a) (zArr (next5 a))) (min (zArr b) (zArr (next5 b))) <
                   min (max (zArr a) (zArr (next5 a))) (max (zArr b) (zArr (next5 b))) := by
          have hp := hScale_pos
          have h1 : (min (zArr a) (zArr (next5 a)) : ℝ) < (max (zArr b) (zArr (next5 b)) : ℝ) := by nlinarith
          have h2 : (min (zArr b) (zArr (next5 b)) : ℝ) < (max (zArr a) (zArr (next5 a)) : ℝ) := by nlinarith
          have h3 : (min (zArr a) (zArr (next5 a)) : ℝ) < (max (zArr a) (zArr (next5 a)) : ℝ) := by nlinarith
          have h4 : (min (zArr b) (zArr (next5 b)) : ℝ) < (max (zArr b) (zArr (next5 b)) : ℝ) := by nlinarith
          exact lt_min (max_lt (by exact_mod_cast h3) (by exact_mod_cast h2))
                       (max_lt (by exact_mod_cast h1) (by exact_mod_cast h4))
        obtain ⟨N, hN⟩ := sep_c_c a b hlt hov
        obtain ⟨y1, dx1, hy1, hd10, hd11, hx1, hy1'⟩ := bend_xy_decomp a hpa hsa0.le hsa1.le
        obtain ⟨y2, dx2, hy2, hd20, hd21, hx2, hy2'⟩ := bend_xy_decomp b hpb hsb0.le hsb1.le
        have hsep := hN y1 y2 dx1 dx2 hy1 hy2 hd10 hd11 hd20 hd21
        have hdot : dot2 N ((bendFun a.val pa).1, (bendFun a.val pa).2.1) =
            dot2 N ((bendFun b.val pb).1, (bendFun b.val pb).2.1) := by rw [hb]
        rw [hx1, hy1', hx2, hy2'] at hdot
        linarith
      rcases lt_or_gt_of_ne (fun h => hr (Fin.ext h)) with hlt | hgt
      · exact hpair r1 r2 p1 p2 ((wideStrip_gDeckPow _ _).mpr hq1) ((wideStrip_gDeckPow _ _).mpr hq2)
          hlt hr1a hr1b hr2a hr2b hbeq
      · exact hpair r2 r1 p2 p1 ((wideStrip_gDeckPow _ _).mpr hq2) ((wideStrip_gDeckPow _ _).mpr hq1)
          hgt hr2a hr2b hr1a hr1b hbeq.symm

/-- Linear map `(ℝ × ℝ) ≃L[ℝ] E 2` and `(ℝ × ℝ × ℝ) ≃L[ℝ] E 3`. -/
def toE2 (q : ℝ × ℝ) : E 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1, q.2]
def toE3 (p : ℝ × ℝ × ℝ) : E 3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![p.1, p.2.1, p.2.2]

/-- The final `C^∞` embedded paper Möbius band `f : E 2 → E 3` of unit width and length `Lband < 3`. -/
def mobiusF (x : E 2) : E 3 :=
  let q : ℝ × ℝ := (x 0 * Wstrip, x 1 * Wstrip + yLow)
  let p := smoothF q
  toE3 (p.1 / Wstrip, p.2.1 / Wstrip, p.2.2 / Wstrip)

lemma wideStrip_of_strip {x : E 2} (hx : x ∈ strip) :
    wideStrip (x 0 * Wstrip, x 1 * Wstrip + yLow) := by
  have hy0 : 0 ≤ x 1 := hx.1
  have hy1 : x 1 ≤ 1 := hx.2
  have hw : 0 < Wprime := by rw [Wprime_eq]; norm_num
  have hws : 0 < Wstrip := Wstrip_pos
  have heq : x 1 * Wstrip + yLow - shiftB / 2 = (x 1 - 1 / 2) * Wstrip := by
    dsimp only [yLow]; ring
  dsimp only [wideStrip]
  rw [heq, abs_lt]
  have h1 : Wstrip = 1 - 4 * Wprime := rfl
  constructor <;> nlinarith

theorem mobiusF_contDiff : ContDiffOn ℝ ∞ mobiusF strip := by
  intro x hx
  have hmap : ContDiff ℝ ∞ (fun y : E 2 => (y 0 * Wstrip, y 1 * Wstrip + yLow)) :=
    (((EuclideanSpace.proj (0 : Fin 2) : E 2 →L[ℝ] ℝ).contDiff.mul contDiff_const).prodMk
      (((EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ).contDiff.mul contDiff_const).add contDiff_const))
  have htoE3 : ContDiff ℝ ∞ toE3 := by
    have hlin : IsLinearMap ℝ toE3 :=
      ⟨fun a b => by ext i; fin_cases i <;> simp [toE3],
       fun c a => by ext i; fin_cases i <;> simp [toE3]⟩
    exact (LinearMap.toContinuousLinearMap hlin.mk').contDiff
  have hscale : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (p.1 / Wstrip, p.2.1 / Wstrip, p.2.2 / Wstrip)) := by
    fun_prop
  have hcomp := (htoE3.contDiffAt.comp _ (hscale.contDiffAt.comp _ (contDiffAt_smoothF (wideStrip_of_strip hx)))).comp
    x hmap.contDiffAt
  exact hcomp.contDiffWithinAt

theorem mobiusF_isometry :
    ∀ x ∈ strip, ∃ D : E 2 →L[ℝ] E 3,
      HasFDerivWithinAt mobiusF D strip x ∧ ∀ v : E 2, ‖D v‖ = ‖v‖ := by
  intro x hx
  set q : ℝ × ℝ := (x 0 * Wstrip, x 1 * Wstrip + yLow)
  have hqw : wideStrip q := wideStrip_of_strip hx
  obtain ⟨i, hi⟩ := exists_bendOpen hqw
  have heq : smoothF =ᶠ[nhds q] bendFun i := by
    have hopen := (isOpen_wideStrip.inter (isOpen_BendOpen i)).mem_nhds ⟨hqw, hi⟩
    filter_upwards [hopen] with p ⟨hpw, hpi⟩
    exact smoothF_eq_bendFun hpw hpi
  have hfd_s : HasFDerivAt smoothF
      (LinearMap.toContinuousLinearMap
        { toFun := bendDeriv i q
          map_add' := fun u v => by ext <;> simp [bendDeriv, dot2, add2, smul2, left2] <;> ring
          map_smul' := fun (c : ℝ) v => by ext <;> simp [bendDeriv, dot2, add2, smul2, left2, smul_eq_mul] <;> ring }) q :=
    (hasFDerivAt_bendFun i q).congr_of_eventuallyEq heq
  have hWne : Wstrip ≠ 0 := Wstrip_pos.ne'
  let Dfun : E 2 → E 3 := fun v =>
    let w := bendDeriv i q (v 0 * Wstrip, v 1 * Wstrip)
    toE3 (w.1 / Wstrip, w.2.1 / Wstrip, w.2.2 / Wstrip)
  let Dlin : E 2 →L[ℝ] E 3 := LinearMap.toContinuousLinearMap
    { toFun := Dfun
      map_add' := fun u v => by
        ext j; fin_cases j <;> simp [Dfun, toE3, bendDeriv, dot2, add2, smul2, left2] <;> ring
      map_smul' := fun (c : ℝ) v => by
        ext j; fin_cases j <;> simp [Dfun, toE3, bendDeriv, dot2, add2, smul2, left2, smul_eq_mul] <;> ring }
  refine ⟨Dlin, ?_, ?_⟩
  · have hlin_in : HasFDerivAt (fun y : E 2 => (y 0 * Wstrip, y 1 * Wstrip + yLow))
        (LinearMap.toContinuousLinearMap
          { toFun := fun v : E 2 => (v 0 * Wstrip, v 1 * Wstrip)
            map_add' := fun u v => by ext <;> simp <;> ring
            map_smul' := fun (c : ℝ) v => by ext <;> simp [smul_eq_mul] <;> ring }) x := by
      have h0 := ((EuclideanSpace.proj (0 : Fin 2) : E 2 →L[ℝ] ℝ).hasFDerivAt (x := x)).mul_const Wstrip
      have h1 := (((EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ).hasFDerivAt (x := x)).mul_const Wstrip).add_const yLow
      refine (h0.prodMk h1).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; ext <;> simp <;> ring
    let Lout : (ℝ × ℝ × ℝ) →L[ℝ] E 3 := LinearMap.toContinuousLinearMap
      { toFun := fun p => toE3 (p.1 / Wstrip, p.2.1 / Wstrip, p.2.2 / Wstrip)
        map_add' := fun a b => by ext j; fin_cases j <;> simp [toE3] <;> ring
        map_smul' := fun (c : ℝ) a => by ext j; fin_cases j <;> simp [toE3, smul_eq_mul] <;> ring }
    have hcomp := (Lout.hasFDerivAt.comp q hfd_s).comp x hlin_in
    have hD : (Lout.comp ((LinearMap.toContinuousLinearMap
        { toFun := bendDeriv i q
          map_add' := fun u v => by ext <;> simp [bendDeriv, dot2, add2, smul2, left2] <;> ring
          map_smul' := fun (c : ℝ) v => by ext <;> simp [bendDeriv, dot2, add2, smul2, left2, smul_eq_mul] <;> ring }).comp
        (LinearMap.toContinuousLinearMap
          { toFun := fun v : E 2 => (v 0 * Wstrip, v 1 * Wstrip)
            map_add' := fun u v => by ext <;> simp <;> ring
            map_smul' := fun (c : ℝ) v => by ext <;> simp [smul_eq_mul] <;> ring }))) = Dlin := by
      apply ContinuousLinearMap.ext; intro v; ext j; fin_cases j <;> simp [Dlin, Dfun, Lout]
    exact (hcomp.congr_fderiv (by simpa [ContinuousLinearMap.comp_assoc] using hD)).hasFDerivWithinAt
  · intro v
    have hiso := bendDeriv_isometry i q (v 0 * Wstrip, v 1 * Wstrip)
    have hsq : ‖Dlin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Dlin, Dfun,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, toE3]
      have hdiv : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = (v 0 * Wstrip) ^ 2 + (v 1 * Wstrip) ^ 2 →
          (a / Wstrip) ^ 2 + (b / Wstrip) ^ 2 + (c / Wstrip) ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
        fun a b c h => by field_simp [hWne]; linear_combination h
      exact hdiv _ _ _ hiso
    nlinarith [norm_nonneg (Dlin v), norm_nonneg v]

theorem mobiusF_orbit :
    ∀ x ∈ strip, ∀ y ∈ strip, mobiusF x = mobiusF y ↔ sameStripOrbit Lband x y := by
  intro x hx y hy
  have hWne : Wstrip ≠ 0 := Wstrip_pos.ne'
  have hWpos : 0 < Wstrip := Wstrip_pos
  have heq_iff : mobiusF x = mobiusF y ↔
      smoothF (x 0 * Wstrip, x 1 * Wstrip + yLow) = smoothF (y 0 * Wstrip, y 1 * Wstrip + yLow) := by
    constructor
    · intro h
      have h0 := congrArg (fun v : E 3 => v 0) h
      have h1 := congrArg (fun v : E 3 => v 1) h
      have h2 := congrArg (fun v : E 3 => v 2) h
      simp [mobiusF, toE3] at h0 h1 h2
      exact Prod.ext ((div_left_inj' hWne).mp h0)
        (Prod.ext ((div_left_inj' hWne).mp h1) ((div_left_inj' hWne).mp h2))
    · intro h; simp [mobiusF, h]
  rw [heq_iff]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := injective_smoothF (wideStrip_of_strip hx) (wideStrip_of_strip hy) h
    refine ⟨m, ?_, ?_⟩
    · have h1 := congrArg Prod.fst hm; dsimp [gDeckPow] at h1
      unfold Lband; field_simp [hWne]; linarith
    · have h2 := congrArg Prod.snd hm; dsimp [gDeckPow] at h2
      by_cases he : Even m
      · rw [if_pos he] at h2 ⊢; nlinarith
      · rw [if_neg he] at h2 ⊢; dsimp only [yLow] at h2; nlinarith
  · rintro ⟨m, h0, h1⟩
    have hm1 : y 0 * Wstrip = (gDeckPow m (x 0 * Wstrip, x 1 * Wstrip + yLow)).1 := by
      dsimp only [gDeckPow]; rw [h0]; unfold Lband
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hWne]
    have hm2 : y 1 * Wstrip + yLow = (gDeckPow m (x 0 * Wstrip, x 1 * Wstrip + yLow)).2 := by
      dsimp only [gDeckPow]
      by_cases he : Even m
      · rw [if_pos he] at h1 ⊢; rw [h1]
      · rw [if_neg he] at h1 ⊢; rw [h1]; dsimp only [yLow]; ring
    have hm : (y 0 * Wstrip, y 1 * Wstrip + yLow) =
        gDeckPow m (x 0 * Wstrip, x 1 * Wstrip + yLow) := Prod.ext hm1 hm2
    rw [hm, smoothF_gDeckPow (wideStrip_of_strip hx) m]

theorem paperBand_lt_three :
    ∃ (L : ℝ), 0 < L ∧ L < 3 ∧ ∃ f : E 2 → E 3, isPaperBand L f :=
  ⟨Lband, Lband_pos, Lband_lt_three, mobiusF, mobiusF_contDiff, mobiusF_isometry, mobiusF_orbit⟩

def rX : ℝ := 5 / 10000
def rB : ℝ := 5 / 10000
def wF : ℝ := 15 / 1000000
def tIn : ℝ := 2 / 10000
def mDelta : ℝ := 5 / 1000000
def epsSeg : ℝ := 1 / 10000000

def dTen (i : Fin 10) : ℝ × ℝ := dZ (i.val : ℤ)
def nTen (i : Fin 10) : ℝ × ℝ := nZ (i.val : ℤ)
def zTen (i : Fin 10) : ℤ := zZ (i.val : ℤ)
def wiTen (i : Fin 10) : ℝ := wiZ (i.val : ℤ)
def epsTen (i : Fin 10) : ℝ := epsZ (i.val : ℤ)
def kSlopeTen (i : Fin 10) : ℝ := if h : i.val < 5 then kSlope5 ⟨i.val, h⟩ else -kSlope5 ⟨i.val - 5, by omega⟩

def hnLo : Fin 5 → ℝ × ℝ
  | 0 => ((880000000 / 894427191 : ℝ), (-640000000 / 3577708763 : ℝ))
  | 1 => ((2316480000000 / 3467820987341 : ℝ), (2580640000000 / 3467820987341 : ℝ))
  | 2 => ((379800000000000 / 381953256399823 : ℝ), (40500000000000 / 381953256399823 : ℝ))
  | 3 => ((1035920000000000 / 1049659928308501 : ℝ), (-42320000000000 / 262414981995767 : ℝ))
  | 4 => ((840000000000 / 1231097071733 : ℝ), (-375000000000 / 512957113187 : ℝ))
def hnHi : Fin 5 → ℝ × ℝ
  | 0 => ((3520000000 / 3577708763 : ℝ), (-160000000 / 894427191 : ℝ))
  | 1 => ((193040000000 / 288985082259 : ℝ), (645160000000 / 866955246777 : ℝ))
  | 2 => ((63300000000000 / 63658876036619 : ℝ), (6750000000000 / 63658876036619 : ℝ))
  | 3 => ((258980000000000 / 262414981995767 : ℝ), (-169280000000000 / 1049659928308501 : ℝ))
  | 4 => ((350000000000 / 512957113187 : ℝ), (-900000000000 / 1231097071733 : ℝ))

def segAQ : Fin 10 → ℝ × ℝ
  | 0 => ((53221387 / 100000000 : ℝ), (-24836647 / 50000000 : ℝ))
  | 1 => ((53765103 / 100000000 : ℝ), (-993287 / 2000000 : ℝ))
  | 2 => ((-16832753 / 25000000 : ℝ), (-4137181 / 100000000 : ℝ))
  | 3 => ((-16884917 / 25000000 : ℝ), (-181707 / 4000000 : ℝ))
  | 4 => ((-26628707 / 50000000 : ℝ), (50210619 / 100000000 : ℝ))
  | 5 => ((-10641437 / 20000000 : ℝ), (49660039 / 100000000 : ℝ))
  | 6 => ((71825709 / 100000000 : ℝ), (6208623 / 12500000 : ℝ))
  | 7 => ((4450803 / 6250000 : ℝ), (49886211 / 100000000 : ℝ))
  | 8 => ((25908989 / 100000000 : ℝ), (-9962683 / 25000000 : ℝ))
  | 9 => ((23479049 / 50000000 : ℝ), (10214881 / 25000000 : ℝ))
def segBQ : Fin 10 → ℝ × ℝ
  | 0 => ((53763477 / 100000000 : ℝ), (-24836647 / 50000000 : ℝ))
  | 1 => ((-67313713 / 100000000 : ℝ), (-1032609 / 25000000 : ℝ))
  | 2 => ((-67536343 / 100000000 : ℝ), (-1135983 / 25000000 : ℝ))
  | 3 => ((-1065311 / 2000000 : ℝ), (25105689 / 50000000 : ℝ))
  | 4 => ((-53220239 / 100000000 : ℝ), (1552257 / 3125000 : ℝ))
  | 5 => ((71824083 / 100000000 : ℝ), (49660039 / 100000000 : ℝ))
  | 6 => ((35615073 / 50000000 : ℝ), (12473239 / 25000000 : ℝ))
  | 7 => ((5182463 / 20000000 : ℝ), (-9962997 / 25000000 : ℝ))
  | 8 => ((46949963 / 100000000 : ℝ), (40860283 / 100000000 : ℝ))
  | 9 => ((13302083 / 25000000 : ℝ), (-4966111 / 10000000 : ℝ))
def segLenQ : Fin 10 → ℝ
  | 0 => (542091 / 100000000 : ℝ)
  | 1 => (12935771 / 10000000 : ℝ)
  | 2 => (455639 / 100000000 : ℝ)
  | 3 => (14146017 / 25000000 : ℝ)
  | 4 => (539677 / 100000000 : ℝ)
  | 5 => (31257817 / 25000000 : ℝ)
  | 6 => (127257 / 20000000 : ℝ)
  | 7 => (2513101 / 2500000 : ℝ)
  | 8 => (3336343 / 4000000 : ℝ)
  | 9 => (90736159 / 100000000 : ℝ)
def BCtr : Fin 10 → ℝ × ℝ
  | 0 => ((107527 / 200000 : ℝ), (-496733 / 1000000 : ℝ))
  | 1 => ((-673137 / 1000000 : ℝ), (-5163 / 125000 : ℝ))
  | 2 => ((-675363 / 1000000 : ℝ), (-45439 / 1000000 : ℝ))
  | 3 => ((-33291 / 62500 : ℝ), (251057 / 500000 : ℝ))
  | 4 => ((-266101 / 500000 : ℝ), (248361 / 500000 : ℝ))
  | 5 => ((718241 / 1000000 : ℝ), (2483 / 5000 : ℝ))
  | 6 => ((712301 / 1000000 : ℝ), (49893 / 100000 : ℝ))
  | 7 => ((259123 / 1000000 : ℝ), (-9963 / 25000 : ℝ))
  | 8 => ((939 / 2000 : ℝ), (408603 / 1000000 : ℝ))
  | 9 => ((532083 / 1000000 : ℝ), (-496611 / 1000000 : ℝ))
def XCtr : Fin 5 → ℝ × ℝ
  | 0 => ((261933 / 1000000 : ℝ), (-78591 / 200000 : ℝ))
  | 1 => ((130331 / 500000 : ℝ), (-392477 / 1000000 : ℝ))
  | 2 => ((531937 / 1000000 : ℝ), (-98899 / 200000 : ℝ))
  | 3 => ((710987 / 1000000 : ℝ), (2483 / 5000 : ℝ))
  | 4 => ((246641 / 500000 : ℝ), (32669 / 500000 : ℝ))
def bendSgnL : Fin 10 → Bool
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => false
  | 4 => false
  | 5 => true
  | 6 => false
  | 7 => false
  | 8 => true
  | 9 => true
def bendCol : Fin 10 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 0
def bendLeftSub : Fin 10 → Fin 20
  | 0 => 0
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 9
  | 6 => 10
  | 7 => 14
  | 8 => 16
  | 9 => 19
def bendRightSub : Fin 10 → Fin 20
  | 0 => 1
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 11
  | 7 => 15
  | 8 => 17
  | 9 => 0
def subPiece (s : Fin 20) : Fin 10 :=
  match s.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 5
  | 9 => 5
  | 10 => 6
  | 11 => 7
  | 12 => 7
  | 13 => 7
  | 14 => 7
  | 15 => 8
  | 16 => 8
  | 17 => 9
  | 18 => 9
  | 19 => 9
  | _ => 0
def subCol (s : Fin 20) : Fin 3 :=
  match s.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 0
  | 19 => 0
  | _ => 0
def subT0 (s : Fin 20) : ℝ :=
  match s.val with
  | 0 => (0 : ℝ)
  | 1 => (0 : ℝ)
  | 2 => (12209 / 2000000 : ℝ)
  | 3 => (294571 / 1000000 : ℝ)
  | 4 => (739821 / 2500000 : ℝ)
  | 5 => (0 : ℝ)
  | 6 => (0 : ℝ)
  | 7 => (0 : ℝ)
  | 8 => (0 : ℝ)
  | 9 => (6215293 / 5000000 : ℝ)
  | 10 => (0 : ℝ)
  | 11 => (0 : ℝ)
  | 12 => (3167 / 1250000 : ℝ)
  | 13 => (2428153 / 5000000 : ℝ)
  | 14 => (9990061 / 10000000 : ℝ)
  | 15 => (0 : ℝ)
  | 16 => (31161 / 5000000 : ℝ)
  | 17 => (0 : ℝ)
  | 18 => (3440747 / 10000000 : ℝ)
  | 19 => (4526201 / 5000000 : ℝ)
  | _ => 0
def subT1 (s : Fin 20) : ℝ :=
  match s.val with
  | 0 => (54209 / 10000000 : ℝ)
  | 1 => (12209 / 2000000 : ℝ)
  | 2 => (294571 / 1000000 : ℝ)
  | 3 => (739821 / 2500000 : ℝ)
  | 4 => (12935771 / 10000000 : ℝ)
  | 5 => (11391 / 2500000 : ℝ)
  | 6 => (5658407 / 10000000 : ℝ)
  | 7 => (3373 / 625000 : ℝ)
  | 8 => (6215293 / 5000000 : ℝ)
  | 9 => (12503127 / 10000000 : ℝ)
  | 10 => (15907 / 2500000 : ℝ)
  | 11 => (3167 / 1250000 : ℝ)
  | 12 => (2428153 / 5000000 : ℝ)
  | 13 => (9990061 / 10000000 : ℝ)
  | 14 => (2513101 / 2500000 : ℝ)
  | 15 => (31161 / 5000000 : ℝ)
  | 16 => (4170429 / 5000000 : ℝ)
  | 17 => (3440747 / 10000000 : ℝ)
  | 18 => (4526201 / 5000000 : ℝ)
  | 19 => (567101 / 625000 : ℝ)
  | _ => 0
def subLab0 (s : Fin 20) : Nat :=
  match s.val with
  | 0 => 9
  | 1 => 0
  | 2 => 12
  | 3 => 10
  | 4 => 16
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 9 => 18
  | 10 => 5
  | 11 => 6
  | 12 => 13
  | 13 => 14
  | 14 => 15
  | 15 => 7
  | 16 => 11
  | 17 => 8
  | 18 => 19
  | 19 => 17
  | _ => 0
def subLab1 (s : Fin 20) : Nat :=
  match s.val with
  | 0 => 0
  | 1 => 12
  | 2 => 10
  | 3 => 16
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 18
  | 9 => 5
  | 10 => 6
  | 11 => 13
  | 12 => 14
  | 13 => 15
  | 14 => 7
  | 15 => 11
  | 16 => 8
  | 17 => 19
  | 18 => 17
  | 19 => 9
  | _ => 0
def crossOv : Fin 5 → Fin 10
  | 0 => 1
  | 1 => 8
  | 2 => 1
  | 3 => 7
  | 4 => 7
def crossUn : Fin 5 → Fin 10
  | 0 => 7
  | 1 => 1
  | 2 => 9
  | 3 => 5
  | 4 => 9
def crossOvCol : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 0
  | 3 => 1
  | 4 => 1
def crossUnBefore : Fin 5 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 2
def crossUnAfter : Fin 5 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0
def crossOvA : Fin 5 → Fin 20
  | 0 => 2
  | 1 => 15
  | 2 => 1
  | 3 => 11
  | 4 => 12
def crossOvB : Fin 5 → Fin 20
  | 0 => 3
  | 1 => 16
  | 2 => 2
  | 3 => 12
  | 4 => 13
def crossUnA : Fin 5 → Fin 20
  | 0 => 13
  | 1 => 3
  | 2 => 18
  | 3 => 8
  | 4 => 17
def crossUnB : Fin 5 → Fin 20
  | 0 => 14
  | 1 => 4
  | 2 => 19
  | 3 => 9
  | 4 => 18

lemma hatNu5_bounds (r : Fin 5) : (hnLo r).1 ≤ (hatNu5 r).1 ∧ (hatNu5 r).1 ≤ (hnHi r).1 ∧
    (hnLo r).2 ≤ (hatNu5 r).2 ∧ (hatNu5 r).2 ≤ (hnHi r).2 := by
  fin_cases r
  · have hs1 : (3577708763 / 10000000000 : ℝ) < Real.sqrt (16 / 125 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt (16 / 125 : ℝ) < (894427191 / 2500000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hD : dot2 (add2 (dArr 0) (dArr (next5 0))) (dArr 0) ^ 2 +
        dot2 (add2 (dArr 0) (dArr (next5 0))) (n5 0) ^ 2 = (16 / 125 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have ha_v : dot2 (add2 (dArr 0) (dArr (next5 0))) (dArr 0) = (8 / 125 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hb_v : dot2 (add2 (dArr 0) (dArr (next5 0))) (n5 0) = (44 / 125 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hsp : 0 < Real.sqrt (16 / 125 : ℝ) := by linarith
    have hhn : hatNu5 0 = ((44 / 125 : ℝ) / Real.sqrt (16 / 125 : ℝ), (-8 / 125 : ℝ) / Real.sqrt (16 / 125 : ℝ)) := by
      unfold hatNu5; simp only [hD, ha_v, hb_v]; norm_num
    change (hnLo 0).1 ≤ (hatNu5 0).1 ∧ (hatNu5 0).1 ≤ (hnHi 0).1 ∧ (hnLo 0).2 ≤ (hatNu5 0).2 ∧ (hatNu5 0).2 ≤ (hnHi 0).2
    rw [hhn]; dsimp only [hnLo, hnHi]
    refine ⟨by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith,
            by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith⟩
  · have hs1 : (3720837969 / 2500000000 : ℝ) < Real.sqrt (64516 / 29125 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt (64516 / 29125 : ℝ) < (14883351877 / 10000000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hD : dot2 (add2 (dArr 1) (dArr (next5 1))) (dArr 1) ^ 2 +
        dot2 (add2 (dArr 1) (dArr (next5 1))) (n5 1) ^ 2 = (64516 / 29125 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have ha_v : dot2 (add2 (dArr 1) (dArr (next5 1))) (dArr 1) = (32258 / 29125 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hb_v : dot2 (add2 (dArr 1) (dArr (next5 1))) (n5 1) = (-28956 / 29125 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hsp : 0 < Real.sqrt (64516 / 29125 : ℝ) := by linarith
    have hhn : hatNu5 1 = ((28956 / 29125 : ℝ) / Real.sqrt (64516 / 29125 : ℝ), (32258 / 29125 : ℝ) / Real.sqrt (64516 / 29125 : ℝ)) := by
      unfold hatNu5; simp only [hD, ha_v, hb_v]; norm_num
    change (hnLo 1).1 ≤ (hatNu5 1).1 ∧ (hatNu5 1).1 ≤ (hnHi 1).1 ∧ (hnLo 1).2 ≤ (hatNu5 1).2 ∧ (hatNu5 1).2 ≤ (hnHi 1).2
    rw [hhn]; dsimp only [hnLo, hnHi]
    refine ⟨by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith,
            by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith⟩
  · have hs1 : (1060339173 / 5000000000 : ℝ) < Real.sqrt (8100 / 180109 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt (8100 / 180109 : ℝ) < (2120678347 / 10000000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hD : dot2 (add2 (dArr 2) (dArr (next5 2))) (dArr 2) ^ 2 +
        dot2 (add2 (dArr 2) (dArr (next5 2))) (n5 2) ^ 2 = (8100 / 180109 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have ha_v : dot2 (add2 (dArr 2) (dArr (next5 2))) (dArr 2) = (4050 / 180109 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hb_v : dot2 (add2 (dArr 2) (dArr (next5 2))) (n5 2) = (-37980 / 180109 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hsp : 0 < Real.sqrt (8100 / 180109 : ℝ) := by linarith
    have hhn : hatNu5 2 = ((37980 / 180109 : ℝ) / Real.sqrt (8100 / 180109 : ℝ), (4050 / 180109 : ℝ) / Real.sqrt (8100 / 180109 : ℝ)) := by
      unfold hatNu5; simp only [hD, ha_v, hb_v]; norm_num
    change (hnLo 2).1 ≤ (hatNu5 2).1 ∧ (hatNu5 2).1 ≤ (hnHi 2).1 ∧ (hnLo 2).2 ≤ (hatNu5 2).2 ∧ (hatNu5 2).2 ≤ (hnHi 2).2
    rw [hhn]; dsimp only [hnLo, hnHi]
    refine ⟨by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith,
            by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith⟩
  · have hs1 : (806356399 / 2500000000 : ℝ) < Real.sqrt (33856 / 325433 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt (33856 / 325433 : ℝ) < (3225425597 / 10000000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hD : dot2 (add2 (dArr 3) (dArr (next5 3))) (dArr 3) ^ 2 +
        dot2 (add2 (dArr 3) (dArr (next5 3))) (n5 3) ^ 2 = (33856 / 325433 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have ha_v : dot2 (add2 (dArr 3) (dArr (next5 3))) (dArr 3) = (16928 / 325433 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hb_v : dot2 (add2 (dArr 3) (dArr (next5 3))) (n5 3) = (103592 / 325433 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hsp : 0 < Real.sqrt (33856 / 325433 : ℝ) := by linarith
    have hhn : hatNu5 3 = ((103592 / 325433 : ℝ) / Real.sqrt (33856 / 325433 : ℝ), (-16928 / 325433 : ℝ) / Real.sqrt (33856 / 325433 : ℝ)) := by
      unfold hatNu5; simp only [hD, ha_v, hb_v]; norm_num
    change (hnLo 3).1 ≤ (hatNu5 3).1 ∧ (hatNu5 3).1 ≤ (hnHi 3).1 ∧ (hnLo 3).2 ≤ (hatNu5 3).2 ∧ (hatNu5 3).2 ≤ (hnHi 3).2
    rw [hhn]; dsimp only [hnLo, hnHi]
    refine ⟨by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith,
            by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith⟩
  · have hs1 : (3655276341 / 2500000000 : ℝ) < Real.sqrt (900 / 421 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt (900 / 421 : ℝ) < (2924221073 / 2000000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hD : dot2 (add2 (dArr 4) (dArr (next5 4))) (dArr 4) ^ 2 +
        dot2 (add2 (dArr 4) (dArr (next5 4))) (n5 4) ^ 2 = (900 / 421 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have ha_v : dot2 (add2 (dArr 4) (dArr (next5 4))) (dArr 4) = (450 / 421 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hb_v : dot2 (add2 (dArr 4) (dArr (next5 4))) (n5 4) = (420 / 421 : ℝ) := by
      norm_num [dArr, next5, n5, add2, left2, smul2, dot2]
    have hsp : 0 < Real.sqrt (900 / 421 : ℝ) := by linarith
    have hhn : hatNu5 4 = ((420 / 421 : ℝ) / Real.sqrt (900 / 421 : ℝ), (-450 / 421 : ℝ) / Real.sqrt (900 / 421 : ℝ)) := by
      unfold hatNu5; simp only [hD, ha_v, hb_v]; norm_num
    change (hnLo 4).1 ≤ (hatNu5 4).1 ∧ (hatNu5 4).1 ≤ (hnHi 4).1 ∧ (hnLo 4).2 ≤ (hatNu5 4).2 ∧ (hatNu5 4).2 ≤ (hnHi 4).2
    rw [hhn]; dsimp only [hnLo, hnHi]
    refine ⟨by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith,
            by rw [le_div_iff₀ hsp]; nlinarith, by rw [div_le_iff₀ hsp]; nlinarith⟩

set_option maxHeartbeats 800000 in
lemma flat_pair_sep_data (i j : Fin 10) (hlt : i.val < j.val)
    (hnc : ¬((i=1 ∧ j=7) ∨ (i=1 ∧ j=8) ∨ (i=1 ∧ j=9) ∨ (i=5 ∧ j=7) ∨ (i=7 ∧ j=9)))
    (hna : ¬((i.val + 1 = j.val) ∨ (i=0 ∧ j=9))) :
    ∃ (N : ℝ × ℝ) (M : ℝ), dot2 N N = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (segLenQ i), ∀ e : ℝ, |e| ≤ wF →
        dot2 N (add2 (add2 (segAQ i) (smul2 t (dTen i))) (smul2 e (nTen i))) < M - 1 / 100000) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (segLenQ j), ∀ e : ℝ, |e| ≤ wF →
        M + 1 / 100000 < dot2 N (add2 (add2 (segAQ j) (smul2 t (dTen j))) (smul2 e (nTen j)))) := by
  have haff_lt : ∀ a b x₀ x₁ x L : ℝ, x₀ ≤ x → x ≤ x₁ → L < a + x₀ * b → L < a + x₁ * b → L < a + x * b := by
    intro a b x₀ x₁ x L h0 h1 hl hr; by_cases hb : 0 ≤ b <;> nlinarith
  have haff_gt : ∀ a b x₀ x₁ x U : ℝ, x₀ ≤ x → x ≤ x₁ → a + x₀ * b < U → a + x₁ * b < U → a + x * b < U := by
    intro a b x₀ x₁ x U h0 h1 hl hr; by_cases hb : 0 ≤ b <;> nlinarith
  have hbox : ∀ (k : Fin 10) (N : ℝ × ℝ) (M : ℝ) (ub : Bool),
      (∀ s ∈ ({(0 : ℝ), segLenQ k} : Finset ℝ), ∀ sg ∈ ({(-1 : ℝ), 1} : Finset ℝ),
        let p := add2 (add2 (segAQ k) (smul2 s (dTen k))) (smul2 (sg * wF) (nTen k));
        if ub then dot2 N p < M else M < dot2 N p) →
      ∀ t ∈ Set.Icc (0 : ℝ) (segLenQ k), ∀ e : ℝ, |e| ≤ wF →
        if ub then dot2 N (add2 (add2 (segAQ k) (smul2 t (dTen k))) (smul2 e (nTen k))) < M
        else M < dot2 N (add2 (add2 (segAQ k) (smul2 t (dTen k))) (smul2 e (nTen k))) := by
    intro k N M ub hc t ht e he
    have h0m := hc 0 (by simp) (-1) (by simp); have h0p := hc 0 (by simp) 1 (by simp)
    have h1m := hc (segLenQ k) (by simp) (-1) (by simp); have h1p := hc (segLenQ k) (by simp) 1 (by simp)
    have hf : ∀ s x : ℝ, dot2 N (add2 (add2 (segAQ k) (smul2 s (dTen k))) (smul2 x (nTen k))) =
        dot2 N (segAQ k) + s * dot2 N (dTen k) + x * dot2 N (nTen k) := by
      intro s x; dsimp [dot2, add2, smul2]; ring
    have he' : -wF ≤ e ∧ e ≤ wF := abs_le.mp he
    cases ub <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0m h0p h1m h1p ⊢ <;> rw [hf] at h0m h0p h1m h1p ⊢ <;> simp only [neg_one_mul, one_mul, zero_mul, add_zero] at h0m h0p h1m h1p
    · have ha0 := haff_lt (dot2 N (segAQ k)) (dot2 N (nTen k)) (-wF) wF e M he'.1 he'.2 (by linarith) (by linarith)
      have ha1 := haff_lt (dot2 N (segAQ k) + segLenQ k * dot2 N (dTen k)) (dot2 N (nTen k)) (-wF) wF e M he'.1 he'.2 (by linarith) (by linarith)
      have := haff_lt (dot2 N (segAQ k) + e * dot2 N (nTen k)) (dot2 N (dTen k)) 0 (segLenQ k) t M ht.1 ht.2 (by linarith) (by linarith); linarith
    · have ha0 := haff_gt (dot2 N (segAQ k)) (dot2 N (nTen k)) (-wF) wF e M he'.1 he'.2 (by linarith) (by linarith)
      have ha1 := haff_gt (dot2 N (segAQ k) + segLenQ k * dot2 N (dTen k)) (dot2 N (nTen k)) (-wF) wF e M he'.1 he'.2 (by linarith) (by linarith)
      have := haff_gt (dot2 N (segAQ k) + e * dot2 N (nTen k)) (dot2 N (dTen k)) 0 (segLenQ k) t M ht.1 ht.2 (by linarith) (by linarith); linarith
  have hcases : False ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 0 ∧ j = 5) ∨ (i = 0 ∧ j = 6) ∨ (i = 0 ∧ j = 7) ∨ (i = 0 ∧ j = 8) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨ (i = 2 ∧ j = 8) ∨ (i = 2 ∧ j = 9) ∨ (i = 3 ∧ j = 5) ∨ (i = 3 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨ (i = 3 ∧ j = 8) ∨ (i = 3 ∧ j = 9) ∨ (i = 4 ∧ j = 6) ∨ (i = 4 ∧ j = 7) ∨ (i = 4 ∧ j = 8) ∨ (i = 4 ∧ j = 9) ∨ (i = 5 ∧ j = 8) ∨ (i = 5 ∧ j = 9) ∨ (i = 6 ∧ j = 8) ∨ (i = 6 ∧ j = 9) := by
    clear haff_lt haff_gt hbox; fin_cases i <;> fin_cases j <;> simp_all
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  rcases hcases with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.elim
  · refine ⟨((-208 / 233 : ℝ), (105 / 233 : ℝ)), (-3 / 50 : ℝ), by norm_num [dot2],
      hbox 0 ((-208 / 233 : ℝ), (105 / 233 : ℝ)) ((-3 / 50 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 2 ((-208 / 233 : ℝ), (105 / 233 : ℝ)) ((-3 / 50 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((-748 / 773 : ℝ), (195 / 773 : ℝ)), (0 : ℝ), by norm_num [dot2],
      hbox 0 ((-748 / 773 : ℝ), (195 / 773 : ℝ)) ((0 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 3 ((-748 / 773 : ℝ), (195 / 773 : ℝ)) ((0 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((-29 / 421 : ℝ), (420 / 421 : ℝ)), (0 : ℝ), by norm_num [dot2],
      hbox 0 ((-29 / 421 : ℝ), (420 / 421 : ℝ)) ((0 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 4 ((-29 / 421 : ℝ), (420 / 421 : ℝ)) ((0 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((0 : ℝ), (1 : ℝ)), (0 : ℝ), by norm_num [dot2],
      hbox 0 ((0 : ℝ), (1 : ℝ)) ((0 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 5 ((0 : ℝ), (1 : ℝ)) ((0 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((0 : ℝ), (1 : ℝ)), (0 : ℝ), by norm_num [dot2],
      hbox 0 ((0 : ℝ), (1 : ℝ)) ((0 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 6 ((0 : ℝ), (1 : ℝ)) ((0 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((-208 / 233 : ℝ), (105 / 233 : ℝ)), (-11 / 20 : ℝ), by norm_num [dot2],
      hbox 0 ((-208 / 233 : ℝ), (105 / 233 : ℝ)) ((-11 / 20 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 7 ((-208 / 233 : ℝ), (105 / 233 : ℝ)) ((-11 / 20 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((-748 / 773 : ℝ), (195 / 773 : ℝ)), (-1 / 2 : ℝ), by norm_num [dot2],
      hbox 0 ((-748 / 773 : ℝ), (195 / 773 : ℝ)) ((-1 / 2 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 8 ((-748 / 773 : ℝ), (195 / 773 : ℝ)) ((-1 / 2 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((-748 / 773 : ℝ), (195 / 773 : ℝ)), (321 / 500 : ℝ), by norm_num [dot2],
      hbox 1 ((-748 / 773 : ℝ), (195 / 773 : ℝ)) ((321 / 500 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 3 ((-748 / 773 : ℝ), (195 / 773 : ℝ)) ((321 / 500 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((44 / 125 : ℝ), (117 / 125 : ℝ)), (0 : ℝ), by norm_num [dot2],
      hbox 1 ((44 / 125 : ℝ), (117 / 125 : ℝ)) ((0 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 4 ((44 / 125 : ℝ), (117 / 125 : ℝ)) ((0 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((44 / 125 : ℝ), (117 / 125 : ℝ)), (0 : ℝ), by norm_num [dot2],
      hbox 1 ((44 / 125 : ℝ), (117 / 125 : ℝ)) ((0 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 5 ((44 / 125 : ℝ), (117 / 125 : ℝ)) ((0 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((44 / 125 : ℝ), (117 / 125 : ℝ)), (11 / 50 : ℝ), by norm_num [dot2],
      hbox 1 ((44 / 125 : ℝ), (117 / 125 : ℝ)) ((11 / 50 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 6 ((44 / 125 : ℝ), (117 / 125 : ℝ)) ((11 / 50 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((105 / 233 : ℝ), (208 / 233 : ℝ)), (-7 / 100 : ℝ), by norm_num [dot2],
      hbox 2 ((105 / 233 : ℝ), (208 / 233 : ℝ)) ((-7 / 100 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 4 ((105 / 233 : ℝ), (208 / 233 : ℝ)) ((-7 / 100 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((105 / 233 : ℝ), (208 / 233 : ℝ)), (-7 / 100 : ℝ), by norm_num [dot2],
      hbox 2 ((105 / 233 : ℝ), (208 / 233 : ℝ)) ((-7 / 100 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 5 ((105 / 233 : ℝ), (208 / 233 : ℝ)) ((-7 / 100 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((105 / 233 : ℝ), (208 / 233 : ℝ)), (21 / 100 : ℝ), by norm_num [dot2],
      hbox 2 ((105 / 233 : ℝ), (208 / 233 : ℝ)) ((21 / 100 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 6 ((105 / 233 : ℝ), (208 / 233 : ℝ)) ((21 / 100 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((208 / 233 : ℝ), (-105 / 233 : ℝ)), (-9 / 100 : ℝ), by norm_num [dot2],
      hbox 2 ((208 / 233 : ℝ), (-105 / 233 : ℝ)) ((-9 / 100 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 7 ((208 / 233 : ℝ), (-105 / 233 : ℝ)) ((-9 / 100 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((748 / 773 : ℝ), (-195 / 773 : ℝ)), (-7 / 50 : ℝ), by norm_num [dot2],
      hbox 2 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-7 / 50 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 8 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-7 / 50 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((420 / 421 : ℝ), (29 / 421 : ℝ)), (-9 / 100 : ℝ), by norm_num [dot2],
      hbox 2 ((420 / 421 : ℝ), (29 / 421 : ℝ)) ((-9 / 100 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 9 ((420 / 421 : ℝ), (29 / 421 : ℝ)) ((-9 / 100 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((748 / 773 : ℝ), (-195 / 773 : ℝ)), (-641 / 1000 : ℝ), by norm_num [dot2],
      hbox 3 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-641 / 1000 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 5 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-641 / 1000 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((748 / 773 : ℝ), (-195 / 773 : ℝ)), (-1 / 25 : ℝ), by norm_num [dot2],
      hbox 3 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-1 / 25 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 6 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-1 / 25 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((748 / 773 : ℝ), (-195 / 773 : ℝ)), (-3 / 20 : ℝ), by norm_num [dot2],
      hbox 3 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-3 / 20 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 7 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-3 / 20 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((748 / 773 : ℝ), (-195 / 773 : ℝ)), (-3 / 20 : ℝ), by norm_num [dot2],
      hbox 3 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-3 / 20 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 8 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-3 / 20 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((420 / 421 : ℝ), (29 / 421 : ℝ)), (0 : ℝ), by norm_num [dot2],
      hbox 3 ((420 / 421 : ℝ), (29 / 421 : ℝ)) ((0 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 9 ((420 / 421 : ℝ), (29 / 421 : ℝ)) ((0 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((420 / 421 : ℝ), (29 / 421 : ℝ)), (3 / 25 : ℝ), by norm_num [dot2],
      hbox 4 ((420 / 421 : ℝ), (29 / 421 : ℝ)) ((3 / 25 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 6 ((420 / 421 : ℝ), (29 / 421 : ℝ)) ((3 / 25 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((208 / 233 : ℝ), (-105 / 233 : ℝ)), (-7 / 50 : ℝ), by norm_num [dot2],
      hbox 4 ((208 / 233 : ℝ), (-105 / 233 : ℝ)) ((-7 / 50 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 7 ((208 / 233 : ℝ), (-105 / 233 : ℝ)) ((-7 / 50 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((748 / 773 : ℝ), (-195 / 773 : ℝ)), (-7 / 50 : ℝ), by norm_num [dot2],
      hbox 4 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-7 / 50 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 8 ((748 / 773 : ℝ), (-195 / 773 : ℝ)) ((-7 / 50 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((420 / 421 : ℝ), (29 / 421 : ℝ)), (0 : ℝ), by norm_num [dot2],
      hbox 4 ((420 / 421 : ℝ), (29 / 421 : ℝ)) ((0 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 9 ((420 / 421 : ℝ), (29 / 421 : ℝ)) ((0 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((0 : ℝ), (-1 : ℝ)), (-9 / 20 : ℝ), by norm_num [dot2],
      hbox 5 ((0 : ℝ), (-1 : ℝ)) ((-9 / 20 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 8 ((0 : ℝ), (-1 : ℝ)) ((-9 / 20 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((0 : ℝ), (-1 : ℝ)), (-9 / 20 : ℝ), by norm_num [dot2],
      hbox 5 ((0 : ℝ), (-1 : ℝ)) ((-9 / 20 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 9 ((0 : ℝ), (-1 : ℝ)) ((-9 / 20 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((-748 / 773 : ℝ), (195 / 773 : ℝ)), (-23 / 50 : ℝ), by norm_num [dot2],
      hbox 6 ((-748 / 773 : ℝ), (195 / 773 : ℝ)) ((-23 / 50 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 8 ((-748 / 773 : ℝ), (195 / 773 : ℝ)) ((-23 / 50 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩
  · refine ⟨((-420 / 421 : ℝ), (-29 / 421 : ℝ)), (-31 / 50 : ℝ), by norm_num [dot2],
      hbox 6 ((-420 / 421 : ℝ), (-29 / 421 : ℝ)) ((-31 / 50 : ℝ) - 1/100000) true (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]),
      hbox 9 ((-420 / 421 : ℝ), (-29 / 421 : ℝ)) ((-31 / 50 : ℝ) + 1/100000) false (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [segAQ, segLenQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, dot2, wF, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])⟩

def allDiskCtr : Fin 15 → ℝ × ℝ := fun k => if h : k.val < 10 then BCtr ⟨k.val, h⟩ else XCtr ⟨k.val - 10, by omega⟩
lemma disk_disjoint_data (i j : Fin 15) (hne : i ≠ j) :
    (rB + rB + 2 / 10000) ^ 2 < dot2 (sub2 (allDiskCtr i) (allDiskCtr j)) (sub2 (allDiskCtr i) (allDiskCtr j)) := by
  fin_cases i <;> fin_cases j <;> simp_all [allDiskCtr, BCtr, XCtr, rB, dot2, sub2] <;> norm_num

set_option maxHeartbeats 1600000 in
lemma disk_avoids_flat (k : Fin 15) (j : Fin 10)
    (hni : if hk : k.val < 10 then j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % 10
           else j ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ j ≠ crossUn ⟨k.val - 10, by omega⟩) :
    ∀ t ∈ Set.Icc (0 : ℝ) (segLenQ j),
      (rB + 5 / 100000) ^ 2 < dot2 (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k))
                                    (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) := by
  have hcs : ∀ (N p : ℝ × ℝ), dot2 N N = 1 → (dot2 N p) ^ 2 ≤ dot2 p p := fun N p hN => by
    dsimp [dot2] at hN ⊢; nlinarith [sq_nonneg (N.1 * p.2 - N.2 * p.1)]
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  have hd_unit : dot2 (dTen j) (dTen j) = 1 := dArr_unit (mod5 j.val)
  have hn_unit : dot2 (nTen j) (nTen j) = 1 := dot2_nZ_nZ j.val
  have hdn : dot2 (dTen j) (nTen j) = 0 := dot2_dZ_nZ j.val
  have hnd : dot2 (nTen j) (dTen j) = 0 := by dsimp [dot2] at hdn ⊢; linarith
  have hR : (0 : ℝ) < rB + 5 / 100000 := by norm_num [rB]
  have hby_n : (rB + 5 / 100000) < |dot2 (nTen j) (sub2 (segAQ j) (allDiskCtr k))| →
      ∀ t ∈ Set.Icc (0 : ℝ) (segLenQ j), (rB + 5 / 100000) ^ 2 < dot2 (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) := by
    intro h t _; have heq : dot2 (nTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) = dot2 (nTen j) (sub2 (segAQ j) (allDiskCtr k)) := by
      dsimp [dot2, sub2, add2, smul2] at hnd ⊢; linear_combination t * hnd
    have hc := hcs (nTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) hn_unit; rw [heq] at hc; nlinarith [sq_abs (dot2 (nTen j) (sub2 (segAQ j) (allDiskCtr k)))]
  have hby_d0 : dot2 (dTen j) (sub2 (segAQ j) (allDiskCtr k)) > rB + 5 / 100000 →
      ∀ t ∈ Set.Icc (0 : ℝ) (segLenQ j), (rB + 5 / 100000) ^ 2 < dot2 (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) := by
    intro h t ht; have heq : dot2 (dTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) = dot2 (dTen j) (sub2 (segAQ j) (allDiskCtr k)) + t := by
      dsimp [dot2, sub2, add2, smul2] at hd_unit ⊢; linear_combination t * hd_unit
    have hc := hcs (dTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) hd_unit; rw [heq] at hc; nlinarith [ht.1]
  have hby_d1 : dot2 (dTen j) (sub2 (segAQ j) (allDiskCtr k)) + segLenQ j < -(rB + 5 / 100000) →
      ∀ t ∈ Set.Icc (0 : ℝ) (segLenQ j), (rB + 5 / 100000) ^ 2 < dot2 (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) := by
    intro h t ht; have heq : dot2 (dTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) = dot2 (dTen j) (sub2 (segAQ j) (allDiskCtr k)) + t := by
      dsimp [dot2, sub2, add2, smul2] at hd_unit ⊢; linear_combination t * hd_unit
    have hc := hcs (dTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (allDiskCtr k)) hd_unit; rw [heq] at hc; nlinarith [ht.2]
  fin_cases k <;> fin_cases j
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni
  · exact hby_n (by norm_num [nTen, nZ, dZ, dArr, n5, left2, smul2, segAQ, allDiskCtr, BCtr, XCtr, rB, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp [crossOv, crossUn] at hni

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
lemma subseg_cap_in_disk (s : Fin 20) (isEnd : Bool) :
    let t := if isEnd then subT1 s - tIn else subT0 s + tIn
    let lab := if isEnd then subLab1 s else subLab0 s
    let k : Fin 15 := ⟨if lab < 10 then lab else if lab < 15 then lab else lab - 5, by fin_cases s <;> cases isEnd <;> decide⟩
    ∀ e : ℝ, |e| ≤ wF →
      dot2 (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k))
           (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k)) < (rB - 2 / 100000) ^ 2 := by
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  have htri : ∀ (p q v : ℝ × ℝ), dot2 v v = 1 → ∀ e : ℝ, |e| ≤ wF → ∀ R : ℝ, wF ≤ R →
      dot2 (sub2 p q) (sub2 p q) < (R - wF) ^ 2 →
      dot2 (sub2 (add2 p (smul2 e v)) q) (sub2 (add2 p (smul2 e v)) q) < R ^ 2 := by
    intro p q v hv e he R hwR hp
    have hw : 0 < wF := by norm_num [wF]
    have hRw : 0 ≤ R - wF := by linarith
    have he2 : e ^ 2 ≤ wF ^ 2 := by rw [abs_le] at he; nlinarith
    have hcs : (dot2 (sub2 p q) v) ^ 2 ≤ dot2 (sub2 p q) (sub2 p q) := by
      dsimp [dot2] at hv ⊢; nlinarith [sq_nonneg ((sub2 p q).1 * v.2 - (sub2 p q).2 * v.1)]
    have hexp : dot2 (sub2 (add2 p (smul2 e v)) q) (sub2 (add2 p (smul2 e v)) q) =
        dot2 (sub2 p q) (sub2 p q) + 2 * e * dot2 (sub2 p q) v + e ^ 2 := by
      dsimp [dot2, sub2, add2, smul2] at hv ⊢; linear_combination e ^ 2 * hv
    rw [hexp]
    have hprod : (e * dot2 (sub2 p q) v) ^ 2 ≤ (wF * (R - wF)) ^ 2 := by
      rw [mul_pow, mul_pow]; exact mul_le_mul he2 (hcs.trans hp.le) (sq_nonneg _) (sq_nonneg _)
    have hlt' : e * dot2 (sub2 p q) v ≤ wF * (R - wF) := by
      nlinarith [mul_nonneg hw.le hRw]
    nlinarith
  intro t lab k e he; refine htri _ _ _ (dot2_nZ_nZ (subPiece s).val) e he (rB - 2/100000) (by norm_num [wF, rB]) ?_
  dsimp only [t, lab, k]
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨
            s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 := by
    fin_cases s <;> simp
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases isEnd <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, subT0, subT1, subLab0, subLab1, subPiece, allDiskCtr,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat];
     norm_num [tIn, wF, rB, segAQ, dTen, dZ, dArr, BCtr, XCtr, add2, smul2, sub2, dot2,
      hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])

def crossArmSgnUnA : Fin 5 → Bool
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => true
  | 4 => true

set_option maxHeartbeats 800000 in
lemma cross_arm_signs (m : Fin 5) :
    (∀ t ∈ Set.Icc (subT0 (crossOvA m) + tIn) (subT1 (crossOvA m) - tIn), ∀ e : ℝ, |e| ≤ wF →
      dot2 (sub2 (add2 (add2 (segAQ (crossOv m)) (smul2 t (dTen (crossOv m)))) (smul2 e (nTen (crossOv m)))) (segAQ (crossUn m))) (nTen (crossUn m)) < -5 / 100000) ∧
    (∀ t ∈ Set.Icc (subT0 (crossOvB m) + tIn) (subT1 (crossOvB m) - tIn), ∀ e : ℝ, |e| ≤ wF →
      5 / 100000 < dot2 (sub2 (add2 (add2 (segAQ (crossOv m)) (smul2 t (dTen (crossOv m)))) (smul2 e (nTen (crossOv m)))) (segAQ (crossUn m))) (nTen (crossUn m))) ∧
    (∀ t ∈ Set.Icc (subT0 (crossUnA m) + tIn) (subT1 (crossUnA m) - tIn), ∀ e : ℝ, |e| ≤ wF →
      let sgn : ℝ := if crossArmSgnUnA m then 1 else -1;
      5 / 100000 < sgn * dot2 (sub2 (add2 (add2 (segAQ (crossUn m)) (smul2 t (dTen (crossUn m)))) (smul2 e (nTen (crossUn m)))) (segAQ (crossOv m))) (nTen (crossOv m))) ∧
    (∀ t ∈ Set.Icc (subT0 (crossUnB m) + tIn) (subT1 (crossUnB m) - tIn), ∀ e : ℝ, |e| ≤ wF →
      let sgn : ℝ := if crossArmSgnUnA m then 1 else -1;
      sgn * dot2 (sub2 (add2 (add2 (segAQ (crossUn m)) (smul2 t (dTen (crossUn m)))) (smul2 e (nTen (crossUn m)))) (segAQ (crossOv m))) (nTen (crossOv m)) < -5 / 100000) := by
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  have hlin : ∀ (t0 t1 : ℝ) (i j : Fin 10) (sgn M : ℝ),
      t0 ≤ t1 →
      (∀ s ∈ ({t0, t1} : Finset ℝ), ∀ sg ∈ ({(-1 : ℝ), 1} : Finset ℝ),
        M < sgn * dot2 (sub2 (add2 (add2 (segAQ i) (smul2 s (dTen i))) (smul2 (sg * wF) (nTen i))) (segAQ j)) (nTen j)) →
      ∀ t ∈ Set.Icc t0 t1, ∀ e : ℝ, |e| ≤ wF →
        M < sgn * dot2 (sub2 (add2 (add2 (segAQ i) (smul2 t (dTen i))) (smul2 e (nTen i))) (segAQ j)) (nTen j) := by
    intro t0 t1 i j sgn M hle hc t ht e he
    have hw : 0 < wF := by norm_num [wF]
    have h0m := hc t0 (by simp) (-1) (by simp); have h0p := hc t0 (by simp) 1 (by simp)
    have h1m := hc t1 (by simp) (-1) (by simp); have h1p := hc t1 (by simp) 1 (by simp)
    have he' := abs_le.mp he
    have hf : ∀ s x : ℝ, sgn * dot2 (sub2 (add2 (add2 (segAQ i) (smul2 s (dTen i))) (smul2 x (nTen i))) (segAQ j)) (nTen j) =
        sgn * dot2 (sub2 (segAQ i) (segAQ j)) (nTen j) + s * (sgn * dot2 (dTen i) (nTen j)) + x * (sgn * dot2 (nTen i) (nTen j)) := by
      intro s x; dsimp [dot2, sub2, add2, smul2]; ring
    rw [hf] at h0m h0p h1m h1p ⊢; simp only [neg_one_mul, one_mul] at h0m h0p h1m h1p
    have haff : ∀ a b x₀ x₁ x : ℝ, x₀ ≤ x → x ≤ x₁ → M < a + x₀ * b → M < a + x₁ * b → M < a + x * b := by
      intro a b x₀ x₁ x hl0 hl1 ha hb; by_cases hc : 0 ≤ b <;> nlinarith
    have ha0 : M < sgn * dot2 (sub2 (segAQ i) (segAQ j)) (nTen j) + t0 * (sgn * dot2 (dTen i) (nTen j)) + e * (sgn * dot2 (nTen i) (nTen j)) := by
      have := haff (sgn * dot2 (sub2 (segAQ i) (segAQ j)) (nTen j) + t0 * (sgn * dot2 (dTen i) (nTen j))) (sgn * dot2 (nTen i) (nTen j)) (-wF) wF e he'.1 he'.2 (by linarith) (by linarith); linarith
    have ha1 : M < sgn * dot2 (sub2 (segAQ i) (segAQ j)) (nTen j) + t1 * (sgn * dot2 (dTen i) (nTen j)) + e * (sgn * dot2 (nTen i) (nTen j)) := by
      have := haff (sgn * dot2 (sub2 (segAQ i) (segAQ j)) (nTen j) + t1 * (sgn * dot2 (dTen i) (nTen j))) (sgn * dot2 (nTen i) (nTen j)) (-wF) wF e he'.1 he'.2 (by linarith) (by linarith); linarith
    have := haff (sgn * dot2 (sub2 (segAQ i) (segAQ j)) (nTen j) + e * (sgn * dot2 (nTen i) (nTen j))) (sgn * dot2 (dTen i) (nTen j)) t0 t1 t ht.1 ht.2 (by linarith) (by linarith); linarith
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht e he
    have h := hlin (subT0 (crossOvA 0) + tIn) (subT1 (crossOvA 0) - tIn) (crossOv 0) (crossUn 0) (-1) (5/100000)
      (by norm_num [crossOvA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvA, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num at h ⊢; linarith
  · intro t ht e he
    simpa only [one_mul] using hlin (subT0 (crossOvB 0) + tIn) (subT1 (crossOvB 0) - tIn) (crossOv 0) (crossUn 0) 1 (5/100000)
      (by norm_num [crossOvB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvB, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    simpa only [crossArmSgnUnA, ↓reduceIte, one_mul] using hlin (subT0 (crossUnA 0) + tIn) (subT1 (crossUnA 0) - tIn) (crossUn 0) (crossOv 0) (if crossArmSgnUnA 0 then 1 else -1) (5/100000)
      (by norm_num [crossUnA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnA, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    have h := hlin (subT0 (crossUnB 0) + tIn) (subT1 (crossUnB 0) - tIn) (crossUn 0) (crossOv 0) (-(if crossArmSgnUnA 0 then 1 else -1)) (5/100000)
      (by norm_num [crossUnB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnB, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num [crossArmSgnUnA] at h ⊢; linarith
  · intro t ht e he
    have h := hlin (subT0 (crossOvA 1) + tIn) (subT1 (crossOvA 1) - tIn) (crossOv 1) (crossUn 1) (-1) (5/100000)
      (by norm_num [crossOvA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvA, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num at h ⊢; linarith
  · intro t ht e he
    simpa only [one_mul] using hlin (subT0 (crossOvB 1) + tIn) (subT1 (crossOvB 1) - tIn) (crossOv 1) (crossUn 1) 1 (5/100000)
      (by norm_num [crossOvB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvB, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    simpa only [crossArmSgnUnA, Bool.false_eq_true, ↓reduceIte, neg_one_mul] using hlin (subT0 (crossUnA 1) + tIn) (subT1 (crossUnA 1) - tIn) (crossUn 1) (crossOv 1) (if crossArmSgnUnA 1 then 1 else -1) (5/100000)
      (by norm_num [crossUnA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnA, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    have h := hlin (subT0 (crossUnB 1) + tIn) (subT1 (crossUnB 1) - tIn) (crossUn 1) (crossOv 1) (-(if crossArmSgnUnA 1 then 1 else -1)) (5/100000)
      (by norm_num [crossUnB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnB, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num [crossArmSgnUnA] at h ⊢; linarith
  · intro t ht e he
    have h := hlin (subT0 (crossOvA 2) + tIn) (subT1 (crossOvA 2) - tIn) (crossOv 2) (crossUn 2) (-1) (5/100000)
      (by norm_num [crossOvA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvA, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num at h ⊢; linarith
  · intro t ht e he
    simpa only [one_mul] using hlin (subT0 (crossOvB 2) + tIn) (subT1 (crossOvB 2) - tIn) (crossOv 2) (crossUn 2) 1 (5/100000)
      (by norm_num [crossOvB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvB, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    simpa only [crossArmSgnUnA, ↓reduceIte, one_mul] using hlin (subT0 (crossUnA 2) + tIn) (subT1 (crossUnA 2) - tIn) (crossUn 2) (crossOv 2) (if crossArmSgnUnA 2 then 1 else -1) (5/100000)
      (by norm_num [crossUnA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnA, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    have h := hlin (subT0 (crossUnB 2) + tIn) (subT1 (crossUnB 2) - tIn) (crossUn 2) (crossOv 2) (-(if crossArmSgnUnA 2 then 1 else -1)) (5/100000)
      (by norm_num [crossUnB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnB, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num [crossArmSgnUnA] at h ⊢; linarith
  · intro t ht e he
    have h := hlin (subT0 (crossOvA 3) + tIn) (subT1 (crossOvA 3) - tIn) (crossOv 3) (crossUn 3) (-1) (5/100000)
      (by norm_num [crossOvA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvA, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num at h ⊢; linarith
  · intro t ht e he
    simpa only [one_mul] using hlin (subT0 (crossOvB 3) + tIn) (subT1 (crossOvB 3) - tIn) (crossOv 3) (crossUn 3) 1 (5/100000)
      (by norm_num [crossOvB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvB, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    simpa only [crossArmSgnUnA, ↓reduceIte, one_mul] using hlin (subT0 (crossUnA 3) + tIn) (subT1 (crossUnA 3) - tIn) (crossUn 3) (crossOv 3) (if crossArmSgnUnA 3 then 1 else -1) (5/100000)
      (by norm_num [crossUnA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnA, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    have h := hlin (subT0 (crossUnB 3) + tIn) (subT1 (crossUnB 3) - tIn) (crossUn 3) (crossOv 3) (-(if crossArmSgnUnA 3 then 1 else -1)) (5/100000)
      (by norm_num [crossUnB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnB, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num [crossArmSgnUnA] at h ⊢; linarith
  · intro t ht e he
    have h := hlin (subT0 (crossOvA 4) + tIn) (subT1 (crossOvA 4) - tIn) (crossOv 4) (crossUn 4) (-1) (5/100000)
      (by norm_num [crossOvA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvA, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num at h ⊢; linarith
  · intro t ht e he
    simpa only [one_mul] using hlin (subT0 (crossOvB 4) + tIn) (subT1 (crossOvB 4) - tIn) (crossOv 4) (crossUn 4) 1 (5/100000)
      (by norm_num [crossOvB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossOvB, crossOv, crossUn, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    simpa only [crossArmSgnUnA, ↓reduceIte, one_mul] using hlin (subT0 (crossUnA 4) + tIn) (subT1 (crossUnA 4) - tIn) (crossUn 4) (crossOv 4) (if crossArmSgnUnA 4 then 1 else -1) (5/100000)
      (by norm_num [crossUnA, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnA, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he
  · intro t ht e he
    have h := hlin (subT0 (crossUnB 4) + tIn) (subT1 (crossUnB 4) - tIn) (crossUn 4) (crossOv 4) (-(if crossArmSgnUnA 4 then 1 else -1)) (5/100000)
      (by norm_num [crossUnB, subT0, subT1, tIn])
      (by intro s hs sg hsg; simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsg; rcases hs with rfl | rfl <;> rcases hsg with rfl | rfl <;> norm_num [crossUnB, crossOv, crossUn, crossArmSgnUnA, subT0, subT1, tIn, wF, segAQ, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
      t ht e he; norm_num [crossArmSgnUnA] at h ⊢; linarith

set_option maxHeartbeats 800000 in
lemma disk_avoids_same_piece_subseg (k : Fin 15) (s : Fin 20)
    (hinc : if hk : k.val < 10 then (subPiece s).val = k.val ∨ (subPiece s).val = (k.val + 1) % 10
            else subPiece s = crossOv ⟨k.val - 10, by omega⟩ ∨ subPiece s = crossUn ⟨k.val - 10, by omega⟩)
    (hnl : (if subLab0 s < 10 then subLab0 s else if subLab0 s < 15 then subLab0 s else subLab0 s - 5) ≠ k.val)
    (hnr : (if subLab1 s < 10 then subLab1 s else if subLab1 s < 15 then subLab1 s else subLab1 s - 5) ≠ k.val) :
    ∀ t ∈ Set.Icc (subT0 s + tIn) (subT1 s - tIn), ∀ e : ℝ, |e| ≤ wF →
      (rB + 5 / 100000) ^ 2 < dot2 (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k))
                                    (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k)) := by
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  have hcs : ∀ (N p : ℝ × ℝ), dot2 N N = 1 → (dot2 N p) ^ 2 ≤ dot2 p p := fun N p hN => by
    dsimp [dot2] at hN ⊢; nlinarith [sq_nonneg (N.1 * p.2 - N.2 * p.1)]
  have hd_u : dot2 (dTen (subPiece s)) (dTen (subPiece s)) = 1 := dArr_unit (mod5 (subPiece s).val)
  have hdn : dot2 (dTen (subPiece s)) (nTen (subPiece s)) = 0 := dot2_dZ_nZ (subPiece s).val
  have hR : (0 : ℝ) < rB + 5 / 100000 := by norm_num [rB]
  have hlo_d : rB + 5 / 100000 < dot2 (dTen (subPiece s)) (sub2 (segAQ (subPiece s)) (allDiskCtr k)) + (subT0 s + tIn) →
      ∀ t ∈ Set.Icc (subT0 s + tIn) (subT1 s - tIn), ∀ e : ℝ, |e| ≤ wF →
        (rB + 5 / 100000) ^ 2 < dot2 (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k))
          (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k)) := by
    intro h t ht e _; have heq : dot2 (dTen (subPiece s)) (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k)) =
        dot2 (dTen (subPiece s)) (sub2 (segAQ (subPiece s)) (allDiskCtr k)) + t := by
      dsimp [dot2, sub2, add2, smul2] at hd_u hdn ⊢; linear_combination t * hd_u + e * hdn
    have hc := hcs (dTen (subPiece s)) (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k)) hd_u; rw [heq] at hc; nlinarith [ht.1]
  have hhi_d : dot2 (dTen (subPiece s)) (sub2 (segAQ (subPiece s)) (allDiskCtr k)) + (subT1 s - tIn) < -(rB + 5 / 100000) →
      ∀ t ∈ Set.Icc (subT0 s + tIn) (subT1 s - tIn), ∀ e : ℝ, |e| ≤ wF →
        (rB + 5 / 100000) ^ 2 < dot2 (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k))
          (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k)) := by
    intro h t ht e _; have heq : dot2 (dTen (subPiece s)) (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k)) =
        dot2 (dTen (subPiece s)) (sub2 (segAQ (subPiece s)) (allDiskCtr k)) + t := by
      dsimp [dot2, sub2, add2, smul2] at hd_u hdn ⊢; linear_combination t * hd_u + e * hdn
    have hc := hcs (dTen (subPiece s)) (sub2 (add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))) (allDiskCtr k)) hd_u; rw [heq] at hc; nlinarith [ht.2]
  have hcases : False ∨ (k = 0 ∧ s = 2) ∨ (k = 0 ∧ s = 3) ∨ (k = 0 ∧ s = 4) ∨ (k = 1 ∧ s = 1) ∨ (k = 1 ∧ s = 2) ∨ (k = 1 ∧ s = 3) ∨ (k = 4 ∧ s = 9) ∨ (k = 5 ∧ s = 8) ∨ (k = 6 ∧ s = 12) ∨ (k = 6 ∧ s = 13) ∨ (k = 6 ∧ s = 14) ∨ (k = 7 ∧ s = 11) ∨ (k = 7 ∧ s = 12) ∨ (k = 7 ∧ s = 13) ∨ (k = 7 ∧ s = 16) ∨ (k = 8 ∧ s = 15) ∨ (k = 8 ∧ s = 18) ∨ (k = 8 ∧ s = 19) ∨ (k = 9 ∧ s = 17) ∨ (k = 9 ∧ s = 18) ∨ (k = 10 ∧ s = 1) ∨ (k = 10 ∧ s = 4) ∨ (k = 10 ∧ s = 11) ∨ (k = 10 ∧ s = 12) ∨ (k = 11 ∧ s = 1) ∨ (k = 11 ∧ s = 2) ∨ (k = 12 ∧ s = 3) ∨ (k = 12 ∧ s = 4) ∨ (k = 12 ∧ s = 17) ∨ (k = 13 ∧ s = 13) ∨ (k = 13 ∧ s = 14) ∨ (k = 14 ∧ s = 11) ∨ (k = 14 ∧ s = 14) ∨ (k = 14 ∧ s = 19) := by
    clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hcs hd_u hdn hR hlo_d hhi_d; fin_cases k <;> fin_cases s <;> simp_all [subPiece, subLab0, subLab1, crossOv, crossUn]
  rcases hcases with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.elim
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hhi_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hlo_d (by norm_num [subPiece, subT0, subT1, tIn, rB, dTen, dZ, dArr, segAQ, allDiskCtr, BCtr, XCtr, dot2, sub2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])

def crossOvT : Fin 5 → ℝ
  | 0 => (294571 / 1000000 : ℝ)
  | 1 => (31161 / 5000000 : ℝ)
  | 2 => (12209 / 2000000 : ℝ)
  | 3 => (3167 / 1250000 : ℝ)
  | 4 => (2428153 / 5000000 : ℝ)
def crossUnT : Fin 5 → ℝ
  | 0 => (9990061 / 10000000 : ℝ)
  | 1 => (739821 / 2500000 : ℝ)
  | 2 => (4526201 / 5000000 : ℝ)
  | 3 => (6215293 / 5000000 : ℝ)
  | 4 => (3440747 / 10000000 : ℝ)

lemma cross_params_approx (m : Fin 5) :
    dot2 (sub2 (add2 (segAQ (crossOv m)) (smul2 (crossOvT m) (dTen (crossOv m)))) (XCtr m))
         (sub2 (add2 (segAQ (crossOv m)) (smul2 (crossOvT m) (dTen (crossOv m)))) (XCtr m)) < (1 / 100000) ^ 2 ∧
    dot2 (sub2 (add2 (segAQ (crossUn m)) (smul2 (crossUnT m) (dTen (crossUn m)))) (XCtr m))
         (sub2 (add2 (segAQ (crossUn m)) (smul2 (crossUnT m) (dTen (crossUn m)))) (XCtr m)) < (1 / 100000) ^ 2 ∧
    0 < crossOvT m - 2 * rX ∧ crossOvT m + 2 * rX < segLenQ (crossOv m) ∧
    0 < crossUnT m - 2 * rX ∧ crossUnT m + 2 * rX < segLenQ (crossUn m) := by
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  fin_cases m <;> norm_num [crossOv, crossUn, crossOvT, crossUnT, XCtr, rX, segAQ, segLenQ, dTen, dZ, dArr, add2, smul2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]

def merT1 : ℝ := (601351 / 4000000 : ℝ)
def merT2 : ℝ := (2440821 / 10000000 : ℝ)
def merP1 : ℝ × ℝ := add2 (segAQ 1) (smul2 merT1 (dTen 1))
def merP2 : ℝ × ℝ := add2 (segAQ 7) (smul2 merT2 (dTen 7))

lemma mer_in_subseg : subT0 2 + tIn + 1/100 < merT1 ∧ merT1 < subT1 2 - tIn - 1/100 ∧
    subT0 12 + tIn + 1/100 < merT2 ∧ merT2 < subT1 12 - tIn - 1/100 := by
  norm_num [merT1, merT2, subT0, subT1, tIn]

lemma mer_avoids_other_flat (isTwo : Bool) (j : Fin 10) (hne : j ≠ if isTwo then 7 else 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) (segLenQ j),
      (1 / 100 : ℝ) ^ 2 < dot2 (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (if isTwo then merP2 else merP1))
                                (sub2 (add2 (segAQ j) (smul2 t (dTen j))) (if isTwo then merP2 else merP1)) := by
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  have hcs : ∀ (N p : ℝ × ℝ), dot2 N N = 1 → (dot2 N p) ^ 2 ≤ dot2 p p := fun N p hN => by
    dsimp [dot2] at hN ⊢; nlinarith [sq_nonneg (N.1 * p.2 - N.2 * p.1)]
  have hd_u : dot2 (dTen j) (dTen j) = 1 := dArr_unit (mod5 j.val)
  have hn_u : dot2 (nTen j) (nTen j) = 1 := dot2_nZ_nZ j.val
  have hdn : dot2 (dTen j) (nTen j) = 0 := dot2_dZ_nZ j.val
  have hnd : dot2 (nTen j) (dTen j) = 0 := by dsimp [dot2] at hdn ⊢; linarith
  have hby_n : ∀ P : ℝ × ℝ, 1/100 < |dot2 (nTen j) (sub2 (segAQ j) P)| →
      ∀ t ∈ Set.Icc (0 : ℝ) (segLenQ j), (1/100 : ℝ)^2 < dot2 (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) := by
    intro P h t _; have heq : dot2 (nTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) = dot2 (nTen j) (sub2 (segAQ j) P) := by dsimp [dot2, sub2, add2, smul2] at hnd ⊢; linear_combination t * hnd
    have hc := hcs (nTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) hn_u; rw [heq] at hc; nlinarith [sq_abs (dot2 (nTen j) (sub2 (segAQ j) P))]
  have hby_d0 : ∀ P : ℝ × ℝ, 1/100 < dot2 (dTen j) (sub2 (segAQ j) P) →
      ∀ t ∈ Set.Icc (0 : ℝ) (segLenQ j), (1/100 : ℝ)^2 < dot2 (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) := by
    intro P h t ht; have heq : dot2 (dTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) = dot2 (dTen j) (sub2 (segAQ j) P) + t := by dsimp [dot2, sub2, add2, smul2] at hd_u ⊢; linear_combination t * hd_u
    have hc := hcs (dTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) hd_u; rw [heq] at hc; nlinarith [ht.1]
  have hby_d1 : ∀ P : ℝ × ℝ, dot2 (dTen j) (sub2 (segAQ j) P) + segLenQ j < -1/100 →
      ∀ t ∈ Set.Icc (0 : ℝ) (segLenQ j), (1/100 : ℝ)^2 < dot2 (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) := by
    intro P h t ht; have heq : dot2 (dTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) = dot2 (dTen j) (sub2 (segAQ j) P) + t := by dsimp [dot2, sub2, add2, smul2] at hd_u ⊢; linear_combination t * hd_u
    have hc := hcs (dTen j) (sub2 (add2 (segAQ j) (smul2 t (dTen j))) P) hd_u; rw [heq] at hc; nlinarith [ht.2]
  cases isTwo <;> fin_cases j
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp at hne
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · simp at hne
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
  · exact hby_n _ (by norm_num [merP1, merP2, merT1, merT2, nTen, nZ, dTen, dZ, dArr, n5, left2, smul2, segAQ, add2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])

lemma mer_avoids_bends (isTwo : Bool) (k : Fin 10) :
    (1 / 100 : ℝ) ^ 2 < dot2 (sub2 (BCtr k) (if isTwo then merP2 else merP1)) (sub2 (BCtr k) (if isTwo then merP2 else merP1)) := by
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  cases isTwo <;> fin_cases k <;> norm_num [BCtr, merP1, merP2, merT1, merT2, segAQ, dTen, dZ, dArr, add2, smul2, sub2, dot2, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]

lemma bend_radius_bound (k : Fin 10) :
    wiTen k * |kSlopeTen k| + wiTen k / 2 < rB - 5 / 100000 := by
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  fin_cases k <;> (dsimp [wiTen, wiZ, kSlopeTen, kSlope5]; rw [wiArr_eq]; norm_num [dArr, next5, n5, add2, left2, smul2, dot2, rB, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])
/-!
## Part 3 Body: Generic cocycle covering lemma, 41-chart Fox 3-covering space, and meridian loops
-/

/-! ### 3.1: Generic 3-sheeted cocycle covering map -/

section Cocycle

variable {X : Type} [TopologicalSpace X] {ι : Type}

structure CocycleData (X : Type) [TopologicalSpace X] (ι : Type) where
  U : ι → Set X
  hopen : ∀ i, IsOpen (U i)
  hcover : ∀ x : X, ∃ i, x ∈ U i
  g : ι → ι → X → Equiv.Perm (Fin 3)
  hid : ∀ i x, x ∈ U i → g i i x = 1
  hcoc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k x * g i j x = g i k x
  hloc : ∀ i j x, x ∈ U i → x ∈ U j →
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U i ∩ U j ∧ ∀ y ∈ V, g i j y = g i j x

abbrev CocycleRaw (D : CocycleData X ι) : Type := Σ i : ι, ↥(D.U i) × Fin 3

instance (D : CocycleData X ι) : TopologicalSpace (CocycleRaw D) :=
  inferInstanceAs (TopologicalSpace (Σ i : ι, ↥(D.U i) × Fin 3))

def CocycleSetoid (D : CocycleData X ι) : Setoid (CocycleRaw D) where
  r a b := a.2.1.val = b.2.1.val ∧ b.2.2 = D.g a.1 b.1 a.2.1.val a.2.2
  iseqv :=
    { refl := fun a => ⟨rfl, by rw [D.hid a.1 a.2.1.val a.2.1.prop]; rfl⟩
      symm := fun {a b} ⟨hx, hs⟩ =>
        ⟨hx.symm, by
          have hb : a.2.1.val ∈ D.U b.1 := hx ▸ b.2.1.prop
          have hc := D.hcoc a.1 b.1 a.1 a.2.1.val a.2.1.prop hb a.2.1.prop
          rw [D.hid a.1 a.2.1.val a.2.1.prop] at hc
          rw [← hx, hs]
          have := congrArg (fun e : Equiv.Perm (Fin 3) => e a.2.2) hc
          exact this.symm⟩
      trans := fun {a b c} ⟨hx1, hs1⟩ ⟨hx2, hs2⟩ =>
        ⟨hx1.trans hx2, by
          have hb : a.2.1.val ∈ D.U b.1 := hx1 ▸ b.2.1.prop
          have hc_mem : a.2.1.val ∈ D.U c.1 := (hx1.trans hx2) ▸ c.2.1.prop
          have hc := D.hcoc a.1 b.1 c.1 a.2.1.val a.2.1.prop hb hc_mem
          rw [hs2, ← hx1, hs1]
          have := congrArg (fun e : Equiv.Perm (Fin 3) => e a.2.2) hc
          exact this⟩ }

abbrev CocycleSpace (D : CocycleData X ι) : Type := Quotient (CocycleSetoid D)

instance (D : CocycleData X ι) : TopologicalSpace (CocycleSpace D) :=
  instTopologicalSpaceQuotient

def cocycleProj (D : CocycleData X ι) : CocycleSpace D → X :=
  Quotient.lift (fun a => a.2.1.val) fun _ _ h => h.1

lemma continuous_cocycleProj (D : CocycleData X ι) : Continuous (cocycleProj D) :=
  Continuous.quotient_lift (continuous_sigma fun _ => continuous_subtype_val.comp continuous_fst) _

def cocycleMk (D : CocycleData X ι) (i : ι) (x : X) (hx : x ∈ D.U i) (s : Fin 3) : CocycleSpace D :=
  Quotient.mk (CocycleSetoid D) ⟨i, ⟨x, hx⟩, s⟩

lemma cocycleMk_eq_iff (D : CocycleData X ι) (i j : ι) (x : X) (hx : x ∈ D.U i) (hy : x ∈ D.U j)
    (s t : Fin 3) : cocycleMk D i x hx s = cocycleMk D j x hy t ↔ t = D.g i j x s := by
  unfold cocycleMk
  exact ⟨fun h => (Quotient.exact h).2, fun h => Quotient.sound ⟨rfl, h⟩⟩

/-- 3-sheeted covering map constructed from a locally constant `Equiv.Perm (Fin 3)` cocycle. -/
theorem cocycle_isCoveringMap (D : CocycleData X ι) : IsCoveringMap (cocycleProj D) := by
  intro x₀
  classical
  obtain ⟨i, hx₀⟩ := D.hcover x₀
  have hp_cont := continuous_cocycleProj D
  have hpre_open : IsOpen (cocycleProj D ⁻¹' D.U i) := (D.hopen i).preimage hp_cont
  let toG : CocycleSpace D → X × Fin 3 :=
    Quotient.lift
      (fun a => (a.2.1.val, if a.2.1.val ∈ D.U i then D.g a.1 i a.2.1.val a.2.2 else 0))
      (fun a b ⟨hx, hs⟩ => by
        refine Prod.ext hx ?_
        by_cases hai : a.2.1.val ∈ D.U i
        · have hbi : b.2.1.val ∈ D.U i := hx ▸ hai
          simp only [hai, hbi, ↓reduceIte]
          have hb_mem : a.2.1.val ∈ D.U b.1 := hx ▸ b.2.1.prop
          have hc := D.hcoc a.1 b.1 i a.2.1.val a.2.1.prop hb_mem hai
          rw [← hx, hs]
          exact (congrArg (fun e : Equiv.Perm (Fin 3) => e a.2.2) hc).symm
        · have hbi : b.2.1.val ∉ D.U i := fun h => hai (hx.symm ▸ h)
          simp only [hai, hbi, ↓reduceIte])
  let toF : ↥(cocycleProj D ⁻¹' D.U i) → ↥(D.U i) × Fin 3 :=
    fun y => (⟨(toG y.val).1, by
      have := y.prop; revert this; refine Quotient.inductionOn y.val fun a ha => ?_; exact ha⟩, (toG y.val).2)
  let invF : ↥(D.U i) × Fin 3 → ↥(cocycleProj D ⁻¹' D.U i) :=
    fun p => ⟨cocycleMk D i p.1.val p.1.prop p.2, p.1.prop⟩
  have hcont_toF' : Continuous toF := by
    refine Continuous.prodMk ?_ ?_
    · exact (Continuous.subtype_mk (hp_cont.comp continuous_subtype_val) (fun x => x.prop)).congr fun ⟨y, _⟩ => by
        apply Subtype.ext; obtain ⟨a, rfl⟩ := Quotient.exists_rep y; rfl
    · -- Second component is locally constant on `p ⁻¹' U i`!
      rw [continuous_discrete_rng]
      intro s
      rw [isOpen_induced_iff]
      refine ⟨{y : CocycleSpace D | y ∈ cocycleProj D ⁻¹' D.U i ∧ (toG y).2 = s}, ?_, ?_⟩
      · rw [isOpen_coinduced]; refine isOpen_sigma_iff.mpr fun j => ?_
        rw [isOpen_iff_mem_nhds]
        intro ⟨⟨x, hxj⟩, t⟩ ⟨hxi, hgs⟩
        obtain ⟨V, hVo, hxV, hVsub, hVg⟩ := D.hloc j i x hxj hxi
        have hW : IsOpen {p : ↥(D.U j) × Fin 3 | p.1.val ∈ V ∧ p.2 = t} :=
          (hVo.preimage continuous_subtype_val |>.preimage continuous_fst).inter
            ((isOpen_discrete {t}).preimage continuous_snd)
        refine Filter.mem_of_superset (hW.mem_nhds ⟨hxV, rfl⟩) ?_
        rintro ⟨⟨z, hzj⟩, u⟩ ⟨hzV, hu⟩
        have hzi : z ∈ D.U i := (hVsub hzV).2
        refine ⟨hzi, ?_⟩
        change (if z ∈ D.U i then D.g j i z u else 0) = s
        rw [if_pos hzi, hVg z hzV, show u = t from hu]
        change (if x ∈ D.U i then D.g j i x t else 0) = s at hgs
        have hxi' : x ∈ D.U i := hxi
        rw [if_pos hxi'] at hgs
        exact hgs
      · ext ⟨y, hy⟩
        exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  have hcont_invF : Continuous invF := by
    refine Continuous.subtype_mk ?_ _
    have hmk : Continuous (Quotient.mk (CocycleSetoid D) : CocycleRaw D → CocycleSpace D) := continuous_quotient_mk'
    exact hmk.comp ((continuous_sigmaMk (i := i)).comp continuous_id)
  let H : ↥(cocycleProj D ⁻¹' D.U i) ≃ₜ ↥(D.U i) × Fin 3 :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        obtain ⟨a, rfl⟩ := Quotient.exists_rep y
        have hai : a.2.1.val ∈ D.U i := hy
        change cocycleMk D i a.2.1.val hai (if a.2.1.val ∈ D.U i then D.g a.1 i a.2.1.val a.2.2 else 0) =
          Quotient.mk (CocycleSetoid D) a
        rw [if_pos hai]
        exact (cocycleMk_eq_iff D a.1 i a.2.1.val a.2.1.prop hai a.2.2 _).mpr rfl |> Eq.symm
      right_inv := fun ⟨⟨x, hxi⟩, s⟩ => by
        apply Prod.ext
        · exact Subtype.ext rfl
        · change (if x ∈ D.U i then D.g i i x s else 0) = s
          rw [if_pos hxi, D.hid i x hxi]; rfl
      continuous_toFun := hcont_toF'
      continuous_invFun := hcont_invF }
  exact (show IsEvenlyCovered (cocycleProj D) x₀ (Fin 3) from
    ⟨inferInstance, D.U i, hx₀, D.hopen i, hpre_open, H, fun ⟨y, _⟩ => by
      obtain ⟨_, rfl⟩ := Quotient.exists_rep y; rfl⟩).to_isEvenlyCovered_preimage

end Cocycle

/-! ### 3.2: Fox 3-coloring transpositions in `Equiv.Perm (Fin 3)` -/

def foxTau : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => Equiv.swap 1 2
  | 1 => Equiv.swap 0 2
  | 2 => Equiv.swap 0 1

lemma foxTau_mul_self (c : Fin 3) : foxTau c * foxTau c = 1 := by
  ext x; fin_cases c <;> fin_cases x <;> decide

lemma foxTau_inv (c : Fin 3) : (foxTau c)⁻¹ = foxTau c := by
  exact inv_eq_of_mul_eq_one_right (foxTau_mul_self c)

lemma foxTau_conj (a b c : Fin 3) (h : (a = b ∧ b = c) ∨ (a ≠ b ∧ b ≠ c ∧ a ≠ c)) :
    foxTau a * foxTau c = foxTau b * foxTau a := by
  ext x; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all [foxTau] <;> decide

def permOf (c : Fin 3) (x : ℝ) : Equiv.Perm (Fin 3) :=
  if 0 < x then 1 else foxTau c

lemma permOf_neg (c : Fin 3) {x : ℝ} (hx : x ≠ 0) :
    permOf c (-x) = permOf c x * foxTau c := by
  by_cases h : 0 < x
  · have hn : ¬ 0 < -x := by linarith
    simp [permOf, h, hn]
  · have hn : 0 < -x := by linarith [lt_of_le_of_ne (not_lt.mp h) hx]
    simp [permOf, h, hn, foxTau_mul_self]

lemma permOf_inv (c : Fin 3) (x : ℝ) : (permOf c x)⁻¹ = permOf c x := by
  unfold permOf; split_ifs <;> [exact inv_one; exact foxTau_inv c]

lemma permOf_mul_self (c : Fin 3) (x : ℝ) : permOf c x * permOf c x = 1 := by
  unfold permOf; split_ifs <;> [exact mul_one 1; exact foxTau_mul_self c]

/-! ### 3.3: Exact `Fin 10` geometry of `K₀ := smoothF '' {q | q.2 = yLow}` -/

def next10 (i : Fin 10) : Fin 10 := ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩
def prev10 (i : Fin 10) : Fin 10 := ⟨(i.val + 9) % 10, Nat.mod_lt _ (by omega)⟩

def xy3 (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1, p.2.1)

def K0 : Set (ℝ × ℝ × ℝ) := smoothF '' {q : ℝ × ℝ | q.2 = yLow}

def xLoZ (i : Fin 10) : ℝ := XZ (i.val : ℤ) + (yLow - (tZ i.val).2) * kSlopeTen (prev10 i)
def xHiZ (i : Fin 10) : ℝ := XZ ((i.val : ℤ) + 1) + (yLow - (tZ i.val).2) * kSlopeTen i
def segA (i : Fin 10) : ℝ × ℝ := AZ (i.val : ℤ) (xLoZ i, yLow - (tZ i.val).2)
def segB (i : Fin 10) : ℝ × ℝ := AZ (i.val : ℤ) (xHiZ i, yLow - (tZ i.val).2)
def segLen (i : Fin 10) : ℝ := xHiZ i - xLoZ i
def flatSegPt (i : Fin 10) (t : ℝ) : ℝ × ℝ := add2 (segA i) (smul2 t (dTen i))
def tau0Z (i : Fin 10) : ℝ := (yLow - (tZ i.val).2) / (hatNuZ i.val).1
def bendPt (i : Fin 10) (u : ℝ) : ℝ × ℝ :=
  add2 (VZ ((i.val : ℤ) + 1))
    (add2 (smul2 (tau0Z i + kSlopeTen i * (u * wiTen i)) (tanZ i.val))
          (smul2 (wiTen i * profX u) (nuZ i.val)))
def bendZPt (i : Fin 10) (u : ℝ) : ℝ :=
  hScale * (zTen i : ℝ) + epsTen i * wiTen i * profY u

def flatSide (i : Fin 10) (xy : ℝ × ℝ) : ℝ := dot2 (sub2 xy (segA i)) (nTen i)
def bendS (i : Fin 10) (xy : ℝ × ℝ) : ℝ := (dot2 (sub2 xy (VZ ((i.val : ℤ) + 1))) (tanZ i.val) - tau0Z i) / kSlopeTen i
def bendSide (i : Fin 10) (xy : ℝ × ℝ) : ℝ :=
  dot2 (sub2 xy (VZ ((i.val : ℤ) + 1))) (nuZ i.val) - wiTen i * profX (bendS i xy / wiTen i)
def bendCurveZ (i : Fin 10) (xy : ℝ × ℝ) : ℝ :=
  hScale * (zTen i : ℝ) + epsTen i * wiTen i * profY (bendS i xy / wiTen i)

def flatCurtain (i : Fin 10) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) (segLen i),
    p.1 = (flatSegPt i t).1 ∧ p.2.1 = (flatSegPt i t).2 ∧ p.2.2 ≤ hScale * (zTen i : ℝ)}

def bendCurtain (i : Fin 10) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ u ∈ Set.Icc (0 : ℝ) 1,
    p.1 = (bendPt i u).1 ∧ p.2.1 = (bendPt i u).2 ∧ p.2.2 ≤ bendZPt i u}

lemma kSlopeTen_eq_hatNuZ (i : Fin 10) :
    -(hatNuZ i.val).2 / (hatNuZ i.val).1 = kSlopeTen i := by
  have hp := hatNuZ_perp_eZ i.val
  have hn := hatNuZ_pos_fst i.val
  have hne := e5_b_ne_zero (mod5 i.val)
  have he' : eZ i.val = add2 (dArr (mod5 i.val)) (dArr (next5 (mod5 i.val))) := by
    simp [eZ, dZ, mod5_add_one]
  have hb : dot2 (eZ i.val) (nZ i.val) ≠ 0 := by
    rw [he', nZ_eq_n5]; by_cases hq : Even ((i.val : ℤ) / 5)
    · simpa [hq] using hne
    · simp only [hq, ↓reduceIte, dot2, smul2]; dsimp [dot2] at hne; intro h0; apply hne; linarith
  have hrat : -(hatNuZ i.val).2 / (hatNuZ i.val).1 = dot2 (eZ i.val) (dZ i.val) / dot2 (eZ i.val) (nZ i.val) := by
    field_simp [hn.ne', hb]; linarith
  rw [hrat, he', nZ_eq_n5]
  dsimp only [dZ, kSlopeTen, kSlope5]
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
    fin_cases i <;> simp
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [dot2, smul2, kSlopeTen, kSlope5, dArr, next5, n5, add2, left2, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, Int.even_iff, hm0, hm1, hm2, hm3, hm4, show mod5 5 = 0 by decide, show mod5 6 = 1 by decide, show mod5 7 = 2 by decide, show mod5 8 = 3 by decide, show mod5 9 = 4 by decide]

lemma kSlopeTen_ne_zero (i : Fin 10) : kSlopeTen i ≠ 0 := by
  fin_cases i <;> norm_num [kSlopeTen, kSlope5, dArr, next5, n5, add2, left2, smul2, dot2]

lemma isClosed_flatCurtain (i : Fin 10) : IsClosed (flatCurtain i) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hp
  choose t ht hx hy hz using hu
  obtain ⟨t0, ht0, φ, hφ, htlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := segLen i)).tendsto_subseq ht
  refine ⟨t0, ht0, ?_, ?_, ?_⟩
  · have hc : Continuous (fun s => (flatSegPt i s).1) := by unfold flatSegPt add2 smul2; fun_prop
    exact tendsto_nhds_unique (((continuous_fst.tendsto p).comp hp).comp hφ.tendsto_atTop)
      (by simpa [Function.comp_def, hx] using hc.continuousAt.tendsto.comp htlim)
  · have hc : Continuous (fun s => (flatSegPt i s).2) := by unfold flatSegPt add2 smul2; fun_prop
    exact tendsto_nhds_unique ((((continuous_fst.comp continuous_snd).tendsto p).comp hp).comp hφ.tendsto_atTop)
      (by simpa [Function.comp_def, hy] using hc.continuousAt.tendsto.comp htlim)
  · exact le_of_tendsto ((((continuous_snd.comp continuous_snd).tendsto p).comp hp).comp hφ.tendsto_atTop) (Filter.Eventually.of_forall fun n => hz (φ n))

lemma isClosed_bendCurtain (i : Fin 10) : IsClosed (bendCurtain i) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hp
  choose t ht hx hy hz using hu
  obtain ⟨t0, ht0, φ, hφ, htlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).tendsto_subseq ht
  refine ⟨t0, ht0, ?_, ?_, ?_⟩
  · have hc : Continuous (fun s => (bendPt i s).1) := by
      unfold bendPt add2 smul2; have := contDiff_profX.continuous; fun_prop
    exact tendsto_nhds_unique (((continuous_fst.tendsto p).comp hp).comp hφ.tendsto_atTop)
      (by simpa [Function.comp_def, hx] using hc.continuousAt.tendsto.comp htlim)
  · have hc : Continuous (fun s => (bendPt i s).2) := by
      unfold bendPt add2 smul2; have := contDiff_profX.continuous; fun_prop
    exact tendsto_nhds_unique ((((continuous_fst.comp continuous_snd).tendsto p).comp hp).comp hφ.tendsto_atTop)
      (by simpa [Function.comp_def, hy] using hc.continuousAt.tendsto.comp htlim)
  · have hc : Continuous (bendZPt i) := by
      unfold bendZPt; have := contDiff_profY.continuous; fun_prop
    exact le_of_tendsto_of_tendsto ((((continuous_snd.comp continuous_snd).tendsto p).comp hp).comp hφ.tendsto_atTop)
      (hc.continuousAt.tendsto.comp htlim) (Filter.Eventually.of_forall fun n => hz (φ n))

set_option maxHeartbeats 1600000 in
lemma segA_approx_and_len :
    (∀ i : Fin 10, |(segA i).1 - (segAQ i).1| < epsSeg ∧ |(segA i).2 - (segAQ i).2| < epsSeg ∧
      |(segB i).1 - (segBQ i).1| < epsSeg ∧ |(segB i).2 - (segBQ i).2| < epsSeg ∧
      |segLen i - segLenQ i| < epsSeg) ∧
    (∀ i : Fin 10, 0 < segLen i) := by
  have hb := hatNu5_bounds
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
  dsimp only [hnLo, hnHi] at h0 h1 h2 h3 h4
  have hw := fun r : Fin 5 => wiArr_eq r
  have hy_lo : -49673295 / 100000000 < yLow := by
    unfold yLow shiftB tTotal t5 stepVec5 add2 smul2; rw [Wstrip_eq, hw 0, hw 1, hw 2, hw 3, hw 4]; norm_num; linarith
  have hy_hi : yLow < -49673293 / 100000000 := by
    unfold yLow shiftB tTotal t5 stepVec5 add2 smul2; rw [Wstrip_eq, hw 0, hw 1, hw 2, hw 3, hw 4]; norm_num; linarith
  have ht5_b : ∀ r : Fin 5,
      |(t5 r).2 - (match r with | 0 => 0 | 1 => -89442719/10^12 | 2 => 34585213/10^12 | 3 => 69929852/10^12 | 4 => -10705788/10^12)| < 1 / 10^9 := by
    intro r; fin_cases r <;> (simp only [t5, stepVec5, add2, smul2, hw 0, hw 1, hw 2, hw 3, hw 4]; rw [abs_lt]; constructor <;> linarith)
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  have hm10 : mod5 10 = 0 := by decide
  have hsb_b : |shiftB - (-132548332 / 10^12)| < 1 / 10^9 := by
    unfold shiftB tTotal t5 stepVec5 add2 smul2; rw [hw 0, hw 1, hw 2, hw 3, hw 4, abs_lt]; constructor <;> linarith
  have hb0 := abs_lt.mp (ht5_b 0); norm_num at hb0
  have hb1 := abs_lt.mp (ht5_b 1); norm_num at hb1
  have hb2 := abs_lt.mp (ht5_b 2); norm_num at hb2
  have hb3 := abs_lt.mp (ht5_b 3); norm_num at hb3
  have hb4 := abs_lt.mp (ht5_b 4); norm_num at hb4
  have hsb := abs_lt.mp hsb_b; norm_num at hsb
  constructor
  · intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
      fin_cases i <;> simp
    have ht_i : |(tZ i.val).2 - (if h : i.val < 5 then
        match (⟨i.val, h⟩ : Fin 5) with | 0 => (0 : ℝ) | 1 => -89442719/10^12 | 2 => 34585213/10^12 | 3 => 69929852/10^12 | 4 => -10705788/10^12
      else -132548332 / 10^12 - (match (⟨i.val - 5, by omega⟩ : Fin 5) with | 0 => (0 : ℝ) | 1 => -89442719/10^12 | 2 => 34585213/10^12 | 3 => 69929852/10^12 | 4 => -10705788/10^12))| < 2 / 10^9 := by
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · simpa [tZ, hm0] using lt_trans (ht5_b 0) (by norm_num)
      · simpa [tZ, hm1] using lt_trans (ht5_b 1) (by norm_num)
      · simpa [tZ, hm2] using lt_trans (ht5_b 2) (by norm_num)
      · simpa [tZ, hm3] using lt_trans (ht5_b 3) (by norm_num)
      · simpa [tZ, hm4] using lt_trans (ht5_b 4) (by norm_num)
      · rw [abs_lt]; norm_num [tZ, hm5, Int.even_iff]; constructor <;> linarith
      · rw [abs_lt]; norm_num [tZ, hm6, Int.even_iff]; constructor <;> linarith
      · rw [abs_lt]; norm_num [tZ, hm7, Int.even_iff]; constructor <;> linarith
      · rw [abs_lt]; norm_num [tZ, hm8, Int.even_iff]; constructor <;> linarith
      · rw [abs_lt]; norm_num [tZ, hm9, Int.even_iff]; constructor <;> linarith
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp only [segA, segB, segLen, xLoZ, xHiZ, segAQ, segBQ, segLenQ, AZ, VZ, V5, XZ, X5, dZ, nZ, dArr, LArr, n5, kSlopeTen, kSlope5, prev10, next5, add2, smul2, left2, dot2, epsSeg];
       simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, lam_eq, Int.even_iff];
       norm_num [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10] at ht_i ⊢;
       rw [abs_lt] at ht_i;
       refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> linarith))
  · intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
      fin_cases i <;> simp
    have hL : |segLen i - segLenQ i| < epsSeg := by
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (dsimp only [segLen, xLoZ, xHiZ, segLenQ, XZ, X5, LArr, kSlopeTen, kSlope5, prev10, dArr, next5, n5, add2, left2, smul2, dot2, epsSeg, tZ];
         simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, lam_eq, Int.even_iff];
         norm_num [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10];
         rw [abs_lt]; constructor <;> linarith)
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (dsimp only [segLenQ, epsSeg] at hL ⊢; linarith [(abs_lt.mp hL).1])

lemma segB_eq_add_len (i : Fin 10) : segB i = flatSegPt i (segLen i) := by
  unfold segB flatSegPt segA segLen AZ dTen
  ext <;> simp [add2, smul2] <;> ring

lemma flatSegPt_eq_AZ (i : Fin 10) (t : ℝ) :
    flatSegPt i t = AZ i.val (xLoZ i + t, yLow - (tZ i.val).2) := by
  unfold flatSegPt segA AZ dTen
  ext <;> simp [add2, smul2] <;> ring

lemma bendPt_zero (i : Fin 10) : bendPt i 0 = segB i := by
  have h := AZ_eq_decomp i.val (xHiZ i + (tZ i.val).1, yLow)
  have hs0 : sCoord i.val (xHiZ i + (tZ i.val).1, yLow) = 0 := by
    rw [sCoord_eq_mul_x_diff]; dsimp only [xHiZ]
    have hks : dot2 (eZ i.val) (dZ i.val) / dot2 (eZ i.val) (nZ i.val) = kSlopeTen i := by
      rw [← kSlopeTen_eq_hatNuZ]
      have hp := hatNuZ_perp_eZ i.val; have hn := hatNuZ_pos_fst i.val
      have hne := e5_b_ne_zero (mod5 i.val)
      have he' : eZ i.val = add2 (dArr (mod5 i.val)) (dArr (next5 (mod5 i.val))) := by simp [eZ, dZ, mod5_add_one]
      have hb : dot2 (eZ i.val) (nZ i.val) ≠ 0 := by
        rw [he', nZ_eq_n5]; by_cases hq : Even ((i.val : ℤ) / 5)
        · simpa [hq] using hne
        · simp only [hq, ↓reduceIte, dot2, smul2]; dsimp [dot2] at hne; intro h0; apply hne; linarith
      field_simp [hn.ne', hb]; linarith
    rw [hks]; ring
  have ht0 : tauCoord i.val (xHiZ i + (tZ i.val).1, yLow) = tau0Z i := by
    have hhu := hatNuZ_unit i.val
    have hn := hatNuZ_pos_fst i.val
    have hk := kSlopeTen_eq_hatNuZ i
    unfold tauCoord tau0Z; dsimp [dot2, sub2, add2, left2] at hhu ⊢
    dsimp only [xHiZ]; rw [← hk]
    field_simp [hn.ne']; linear_combination (yLow - (tZ i.val).2) * hhu
  unfold bendPt segB creasePt at *
  simp only [profX_zero, mul_zero, zero_mul, add_zero, smul2]
  have hz : (0 : ℝ) * (nuZ i.val).1 = 0 ∧ (0 : ℝ) * (nuZ i.val).2 = 0 := ⟨zero_mul _, zero_mul _⟩
  rw [hs0, ht0] at h
  have hsub : sub2 (xHiZ i + (tZ i.val).1, yLow) (tZ i.val) = (xHiZ i, yLow - (tZ i.val).2) := by
    ext <;> simp [sub2]
  rw [hsub] at h
  rw [h]; ext <;> simp [creasePt, add2, smul2]

/-!
## Part 3 Final: `mem_K0_iff`, 41-chart `CocycleData`, `fox3_isCoveringMap`, meridians, and `not_isUnknotted_mobiusF`
-/

private lemma hatNuZ_9_eq : hatNuZ 9 = hatNuZ (-1) := by
  rw [show (9 : ℤ) = 4 + 5 by norm_num, hatNuZ_add_five,
      show (4 : ℤ) = -1 + 5 by norm_num, hatNuZ_add_five]
  ext <;> simp

private lemma eZ_nZ_ne_zero (j : ℤ) : dot2 (eZ j) (nZ j) ≠ 0 := by
  have hne := e5_b_ne_zero (mod5 j)
  have he' : eZ j = add2 (dArr (mod5 j)) (dArr (next5 (mod5 j))) := by
    simp [eZ, dZ, mod5_add_one]
  rw [he', nZ_eq_n5]; by_cases hq : Even (j / 5)
  · simpa [hq] using hne
  · simp only [hq, ↓reduceIte, dot2, smul2]; dsimp [dot2] at hne; intro h0; apply hne; linarith

private lemma ratio_eq_hatNuZ (j : ℤ) :
    dot2 (eZ j) (dZ j) / dot2 (eZ j) (nZ j) = -(hatNuZ j).2 / (hatNuZ j).1 := by
  have hp := hatNuZ_perp_eZ j; have hpos := hatNuZ_pos_fst j; have hb := eZ_nZ_ne_zero j
  field_simp [hpos.ne', hb]; linarith

private lemma ratio_eq_kSlopeTen (i : Fin 10) :
    dot2 (eZ i.val) (dZ i.val) / dot2 (eZ i.val) (nZ i.val) = kSlopeTen i := by
  rw [ratio_eq_hatNuZ, kSlopeTen_eq_hatNuZ]

private lemma sCoord_prev_sub_wi_eq (i : Fin 10) (qx : ℝ) :
    sCoord ((i.val : ℤ) - 1) (qx, yLow) - wiZ ((i.val : ℤ) - 1) =
      (hatNuZ ((i.val : ℤ) - 1)).1 * (qx - (tZ i.val).1 - xLoZ i) := by
  have ht_s : tZ i.val = add2 (tZ ((i.val : ℤ) - 1)) (smul2 (wiZ ((i.val : ℤ) - 1)) (hatNuZ ((i.val : ℤ) - 1))) := by
    have := tZ_succ ((i.val : ℤ) - 1); rwa [sub_add_cancel] at this
  have hu := hatNuZ_unit ((i.val : ℤ) - 1)
  have h1 := sCoord_eq_mul_x_diff ((i.val : ℤ) - 1) (qx, yLow); rw [sub_add_cancel] at h1
  have hrat : dot2 (eZ ((i.val : ℤ) - 1)) (dZ ((i.val : ℤ) - 1)) / dot2 (eZ ((i.val : ℤ) - 1)) (nZ ((i.val : ℤ) - 1)) =
      kSlopeTen (prev10 i) := by
    rw [ratio_eq_hatNuZ, ← kSlopeTen_eq_hatNuZ (prev10 i)]
    by_cases hi0 : i.val = 0
    · have hi0' : i = 0 := Fin.ext hi0; rw [hi0']
      rw [show prev10 0 = 9 by decide, show ((0 : Fin 10).val : ℤ) - 1 = -1 by norm_num,
          show ((9 : Fin 10).val : ℤ) = 9 by norm_num, hatNuZ_9_eq]
    · rw [show ((prev10 i).val : ℤ) = (i.val : ℤ) - 1 by dsimp [prev10]; omega]
  have hr : (hatNuZ ((i.val : ℤ) - 1)).2 = -(hatNuZ ((i.val : ℤ) - 1)).1 * kSlopeTen (prev10 i) := by
    have hp := hatNuZ_perp_eZ ((i.val : ℤ) - 1); have hb := eZ_nZ_ne_zero ((i.val : ℤ) - 1)
    rw [← hrat]; field_simp [hb]; linarith
  have ht1 : (tZ i.val).1 = (tZ ((i.val : ℤ) - 1)).1 + wiZ ((i.val : ℤ) - 1) * (hatNuZ ((i.val : ℤ) - 1)).1 :=
    congrArg Prod.fst ht_s
  have ht2 : (tZ i.val).2 = (tZ ((i.val : ℤ) - 1)).2 + wiZ ((i.val : ℤ) - 1) * (hatNuZ ((i.val : ℤ) - 1)).2 :=
    congrArg Prod.snd ht_s
  dsimp only [xLoZ]
  rw [h1, hrat, ht1, ht2]; dsimp only [Prod.fst, Prod.snd]; dsimp [dot2] at hu; rw [hr] at hu ⊢
  linear_combination wiZ ((i.val : ℤ) - 1) * hu

private lemma sCoord_m1_sub_wi_eq (qx : ℝ) :
    sCoord (-1) (qx, yLow) - wiZ (-1) = (hatNuZ (-1)).1 * (qx - (xLoZ 0 + (tZ 0).1)) := by
  have := sCoord_prev_sub_wi_eq 0 qx
  simpa [sub_sub, add_comm] using this

private lemma wideStrip_yLow (qx : ℝ) : wideStrip (qx, yLow) := by
  have h := wideStrip_of_strip (x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![qx / Wstrip, 0]) ⟨by simp, by simp⟩
  simpa [div_mul_cancel₀ _ Wstrip_pos.ne'] using h

lemma flatCurtain_of_mem_flat {i : Fin 10} {p : ℝ × ℝ × ℝ}
    (ht : ∃ t ∈ Set.Icc (0 : ℝ) (segLen i),
      p.1 = (flatSegPt i t).1 ∧ p.2.1 = (flatSegPt i t).2 ∧ p.2.2 = hScale * (zTen i : ℝ)) :
    p ∈ K0 := by
  obtain ⟨t, hti, hx, hy, hz⟩ := ht
  refine ⟨(xLoZ i + t + (tZ i.val).1, yLow), rfl, ?_⟩
  have hqw : wideStrip (xLoZ i + t + (tZ i.val).1, yLow) := wideStrip_yLow _
  have hsc_le : sCoord i.val (xLoZ i + t + (tZ i.val).1, yLow) ≤ 0 := by
    rw [sCoord_eq_mul_x_diff, ratio_eq_kSlopeTen i]
    have hpos := hatNuZ_pos_fst i.val
    have : xLoZ i + t + (tZ i.val).1 - (tZ i.val).1 - (XZ ((i.val : ℤ) + 1) + (yLow - (tZ i.val).2) * kSlopeTen i) =
        t - segLen i := by unfold segLen xHiZ; ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith [hti.2])
  have hprev_ge : wiZ ((i.val : ℤ) - 1) ≤ sCoord ((i.val : ℤ) - 1) (xLoZ i + t + (tZ i.val).1, yLow) := by
    have hdiff := sCoord_prev_sub_wi_eq i (xLoZ i + t + (tZ i.val).1)
    have hposp := hatNuZ_pos_fst ((i.val : ℤ) - 1)
    nlinarith [hti.1]
  have hsf : smoothF (xLoZ i + t + (tZ i.val).1, yLow) = flatFun i.val (xLoZ i + t + (tZ i.val).1, yLow) := by
    obtain ⟨j, hj⟩ := exists_bendOpen hqw
    rw [smoothF_eq_bendFun hqw hj]
    dsimp only [BendOpen, Set.mem_setOf_eq] at hj
    by_cases hji : j = i.val
    · subst hji; exact bendFun_eq_flat_left hsc_le
    · by_cases hjp : j = (i.val : ℤ) - 1
      · subst hjp; have := bendFun_eq_flat_right (i := (i.val : ℤ) - 1) hprev_ge; rwa [sub_add_cancel] at this
      · exfalso
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hw1 : 0 < wiZ (j + 1) := wiArr_pos (mod5 _)
          have hwprev : 0 < wiZ ((i.val : ℤ) - 1) := wiArr_pos (mod5 _)
          by_cases heq1 : j + 1 = (i.val : ℤ) - 1
          · rw [heq1] at hj; linarith [hj.2, hwprev, hprev_ge]
          · have hst := sCoord_neg_step hqw ((i.val : ℤ) - 1 - (j + 2)).toNat (k := j + 1) (hj.2.le.trans hw1.le)
            rw [show j + 1 + 1 + (((i.val : ℤ) - 1 - (j + 2)).toNat : ℤ) = (i.val : ℤ) - 1 by omega] at hst
            linarith [hwprev, hprev_ge]
        · have hwi : 0 < wiZ i.val := wiArr_pos (mod5 _)
          by_cases heq2 : (i.val : ℤ) = j - 1
          · rw [← heq2] at hj; linarith [hj.1, hwi, hsc_le]
          · have hst := sCoord_neg_step hqw (j - 1 - (i.val + 1)).toNat (k := i.val) (hsc_le.trans hwi.le)
            rw [show (i.val : ℤ) + 1 + ((j - 1 - (i.val + 1)).toNat : ℤ) = j - 1 by omega] at hst
            have hwj1 : 0 < wiZ (j - 1) := wiArr_pos (mod5 _)
            linarith [hj.1, hwj1]
  rw [hsf]; dsimp only [flatFun]
  have hsub : sub2 (xLoZ i + t + (tZ i.val).1, yLow) (tZ i.val) = (xLoZ i + t, yLow - (tZ i.val).2) := by
    ext <;> simp [sub2]
  rw [hsub, ← flatSegPt_eq_AZ]
  exact Prod.ext hx.symm (Prod.ext hy.symm hz.symm)

lemma bendCurtain_of_mem_bend {i : Fin 10} {p : ℝ × ℝ × ℝ}
    (hu : ∃ u ∈ Set.Icc (0 : ℝ) 1,
      p.1 = (bendPt i u).1 ∧ p.2.1 = (bendPt i u).2 ∧ p.2.2 = bendZPt i u) :
    p ∈ K0 := by
  obtain ⟨u, hui, hx, hy, hz⟩ := hu
  set qx := xHiZ i + u * wiTen i / (hatNuZ i.val).1 + (tZ i.val).1
  refine ⟨(qx, yLow), rfl, ?_⟩
  have hhn := hatNuZ_pos_fst i.val
  have hwi : 0 < wiTen i := wiArr_pos (mod5 i.val)
  have hks := kSlopeTen_eq_hatNuZ i
  have hqw : wideStrip (qx, yLow) := wideStrip_yLow qx
  have hs : sCoord i.val (qx, yLow) = u * wiTen i := by
    rw [sCoord_eq_mul_x_diff, ratio_eq_kSlopeTen i]; dsimp only [qx, xHiZ]; field_simp [hhn.ne']; ring
  have ht : tauCoord i.val (qx, yLow) = tau0Z i + kSlopeTen i * (u * wiTen i) := by
    have hhu := hatNuZ_unit i.val
    unfold tauCoord tau0Z; dsimp [dot2, sub2, add2, left2] at hhu ⊢
    dsimp only [qx, xHiZ]; rw [← hks]
    field_simp [hhn.ne']; linear_combination (yLow - (tZ i.val).2) * hhu
  have hmem : (qx, yLow) ∈ BendOpen i.val := by
    refine ⟨?_, ?_⟩
    · have hL := segA_approx_and_len.2 i
      have hdiff := sCoord_prev_sub_wi_eq i qx
      have hposp := hatNuZ_pos_fst ((i.val : ℤ) - 1)
      have hnn : 0 ≤ u * wiTen i / (hatNuZ i.val).1 := div_nonneg (mul_nonneg hui.1 hwi.le) hhn.le
      have hqx_eq : qx - (tZ i.val).1 - xLoZ i = segLen i + u * wiTen i / (hatNuZ i.val).1 := by
        dsimp only [qx, segLen, xLoZ]; ring
      rw [hqx_eq] at hdiff; nlinarith
    · exact sCoord_neg_of_prev_le_wide hqw (i := (i.val : ℤ) + 1) (by
        rw [show (i.val : ℤ) + 1 - 1 = i.val by omega, hs]; change u * wiTen i ≤ wiTen i; nlinarith [hui.2])
  rw [smoothF_eq_bendFun hqw hmem]; dsimp only [bendFun]
  rw [hs, ht, show u * wiTen i / wiZ i.val = u by change u * wiTen i / wiTen i = u; field_simp [hwi.ne']]
  exact Prod.ext (by rw [hx]; dsimp [bendPt, creasePt, add2, smul2, wiTen, wiZ]; ring)
    (Prod.ext (by rw [hy]; dsimp [bendPt, creasePt, add2, smul2, wiTen, wiZ]; ring)
      (by rw [hz]; rfl))

lemma mem_K0_iff (p : ℝ × ℝ × ℝ) :
    p ∈ K0 ↔
      (∃ i : Fin 10, ∃ t ∈ Set.Icc (0 : ℝ) (segLen i),
        p.1 = (flatSegPt i t).1 ∧ p.2.1 = (flatSegPt i t).2 ∧ p.2.2 = hScale * (zTen i : ℝ)) ∨
      (∃ i : Fin 10, ∃ u ∈ Set.Icc (0 : ℝ) 1,
        p.1 = (bendPt i u).1 ∧ p.2.1 = (bendPt i u).2 ∧ p.2.2 = bendZPt i u) := by
  constructor
  · rintro ⟨q, hq2, rfl⟩
    have hq_eq : q = (q.1, yLow) := Prod.ext rfl hq2
    have hL2 : 0 < 2 * (lam + shiftA) := by
      linarith [show 0 < lam by rw [lam_eq]; norm_num, shiftA_pos]
    set x0 := xLoZ 0 + (tZ 0).1
    set k : ℤ := ⌊(q.1 - x0) / (2 * (lam + shiftA))⌋
    set q' := gDeckPow (-(2 * k)) q
    have hq'_y : q'.2 = yLow := by
      dsimp only [q', gDeckPow]; have he : Even (-(2 * k)) := ⟨-k, by ring⟩
      rw [if_pos he, hq2]
    have hq'_eq : q' = (q'.1, yLow) := Prod.ext rfl hq'_y
    have hq'_x_lo : x0 ≤ q'.1 := by
      dsimp only [q', gDeckPow]; have := Int.floor_le ((q.1 - x0) / (2 * (lam + shiftA)))
      push_cast; linarith [(le_div_iff₀ hL2).mp this]
    have hq'_x_hi : q'.1 < x0 + 2 * (lam + shiftA) := by
      dsimp only [q', gDeckPow]; have := Int.lt_floor_add_one ((q.1 - x0) / (2 * (lam + shiftA)))
      push_cast; linarith [(div_lt_iff₀ hL2).mp this]
    have hqw : wideStrip q := by rw [hq_eq]; exact wideStrip_yLow q.1
    have hqw' : wideStrip q' := (wideStrip_gDeckPow _ _).mpr hqw
    have hsf_eq : smoothF q = smoothF q' := (smoothF_gDeckPow hqw (-(2 * k))).symm
    rw [hsf_eq]
    have hs_m1 : wiZ (-1) ≤ sCoord (-1) q' := by
      rw [hq'_eq]; have := sCoord_m1_sub_wi_eq q'.1
      nlinarith [hatNuZ_pos_fst (-1)]
    have hs_9 : sCoord 9 q' < wiZ 9 := by
      have hsh := sCoord_add_five_mul (-1) 2 (gDeckPow (-2) q')
      rw [← gDeckPow_add, add_neg_cancel, gDeckPow_zero, show (-1 : ℤ) + 5 * 2 = 9 by norm_num] at hsh
      have hwi9 : wiZ 9 = wiZ (-1) := by unfold wiZ; congr 1
      rw [hsh, hwi9]
      have hq''_x : (gDeckPow (-2) q').1 < x0 := by
        dsimp only [gDeckPow]; push_cast; linarith
      have hq''_y : (gDeckPow (-2) q').2 = yLow := by
        dsimp only [gDeckPow]; rw [if_pos (by decide : Even (-2 : ℤ)), hq'_y]
      rw [show gDeckPow (-2) q' = ((gDeckPow (-2) q').1, yLow) from Prod.ext rfl hq''_y]
      have := sCoord_m1_sub_wi_eq (gDeckPow (-2) q').1
      nlinarith [hatNuZ_pos_fst (-1)]
    obtain ⟨j, hj⟩ := exists_bendOpen hqw'
    have hj' : wiZ (j - 1) < sCoord (j - 1) q' ∧ sCoord (j + 1) q' < 0 := hj
    have hj_lo : -1 ≤ j := by
      by_contra hlt; push Not at hlt
      have hwm1 : 0 < wiZ (-1) := wiArr_pos (mod5 (-1))
      by_cases hjm2 : j + 1 = -1
      · rw [hjm2] at hj'; linarith [hj'.2, hwm1, hs_m1]
      · have hst := sCoord_neg_step hqw' (-1 - (j + 2)).toNat (k := j + 1) (hj'.2.le.trans (wiArr_pos (mod5 _)).le)
        rw [show j + 1 + 1 + ((-1 - (j + 2)).toNat : ℤ) = -1 by omega] at hst
        linarith [hwm1, hs_m1]
    have hj_hi : j ≤ 9 := by
      by_contra hgt; push Not at hgt
      by_cases hj10 : j - 1 = 9
      · rw [hj10] at hj'; linarith [hj'.1, hs_9]
      · have hst := sCoord_neg_step hqw' (j - 1 - 10).toNat (k := 9) hs_9.le
        rw [show (9 : ℤ) + 1 + ((j - 1 - 10).toNat : ℤ) = j - 1 by omega] at hst
        have hwj1 : 0 < wiZ (j - 1) := wiArr_pos (mod5 _)
        linarith [hj'.1, hwj1]
    have hsf := smoothF_eq_bendFun hqw' hj
    have handle_flat : ∀ (j0 : ℤ), 0 ≤ j0 → j0 ≤ 9 →
        wiZ (j0 - 1) ≤ sCoord (j0 - 1) q' → sCoord j0 q' ≤ 0 →
        ∃ i : Fin 10, ∃ t ∈ Set.Icc (0 : ℝ) (segLen i),
          (flatFun j0 q').1 = (flatSegPt i t).1 ∧ (flatFun j0 q').2.1 = (flatSegPt i t).2 ∧
          (flatFun j0 q').2.2 = hScale * (zTen i : ℝ) := by
      intro j0 h0 h9 hp hc
      let i : Fin 10 := ⟨j0.toNat, by omega⟩
      have hi_val : (i.val : ℤ) = j0 := Int.toNat_of_nonneg h0
      refine ⟨i, q'.1 - (tZ i.val).1 - xLoZ i, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · have hdiff := sCoord_prev_sub_wi_eq i q'.1
        rw [← hi_val] at hp; rw [hq'_eq] at hp
        nlinarith [hatNuZ_pos_fst ((i.val : ℤ) - 1)]
      · rw [← hi_val] at hc
        rw [sCoord_eq_mul_x_diff, ratio_eq_kSlopeTen i, hq'_y] at hc
        have hpos := hatNuZ_pos_fst i.val
        unfold segLen xHiZ; nlinarith
      · rw [← hi_val]; dsimp only [flatFun]; rw [flatSegPt_eq_AZ]
        exact congrArg Prod.fst (congrArg (AZ i.val) (Prod.ext (by dsimp [sub2]; ring) (by dsimp [sub2]; rw [hq'_y])))
      · rw [← hi_val]; dsimp only [flatFun]; rw [flatSegPt_eq_AZ]
        exact congrArg Prod.snd (congrArg (AZ i.val) (Prod.ext (by dsimp [sub2]; ring) (by dsimp [sub2]; rw [hq'_y])))
      · rw [← hi_val]; rfl
    by_cases h1 : sCoord j q' ≤ 0
    · left
      by_cases hj0 : j = -1
      · exfalso; rw [hj0] at h1; have hwm1 : 0 < wiZ (-1) := wiArr_pos (mod5 (-1)); linarith [hwm1, hs_m1]
      · rw [hsf, bendFun_eq_flat_left h1]; exact handle_flat j (by omega) (by omega) hj'.1.le h1
    · by_cases h2 : wiZ j ≤ sCoord j q'
      · left
        by_cases hj9' : j = 9
        · exfalso; rw [hj9'] at h2; linarith
        · rw [hsf, bendFun_eq_flat_right h2]
          exact handle_flat (j + 1) (by omega) (by omega) (by simpa using h2) hj'.2.le
      · right
        have hj0 : 0 ≤ j := by
          by_contra hlt; have : j = -1 := by omega
          rw [this] at h2; linarith
        let i : Fin 10 := ⟨j.toNat, by omega⟩
        have hi_val : (i.val : ℤ) = j := Int.toNat_of_nonneg hj0
        have hwi : 0 < wiTen i := wiArr_pos (mod5 i.val)
        have hs_pos : 0 < sCoord i.val q' := by rw [hi_val]; exact lt_of_not_ge h1
        have hs_lt : sCoord i.val q' < wiTen i := by change sCoord i.val q' < wiZ i.val; rw [hi_val]; exact lt_of_not_ge h2
        refine ⟨i, sCoord i.val q' / wiTen i, ⟨(div_pos hs_pos hwi).le, (div_lt_one hwi).mpr hs_lt |>.le⟩, ?_, ?_, ?_⟩
        · have ht_rel : tauCoord i.val q' = tau0Z i + kSlopeTen i * sCoord i.val q' := by
            have hhu := hatNuZ_unit i.val; have hn := hatNuZ_pos_fst i.val; have hk := kSlopeTen_eq_hatNuZ i
            unfold tauCoord sCoord tau0Z; dsimp [dot2, sub2, add2, left2] at hhu ⊢
            rw [hq'_y, ← hk]; field_simp [hn.ne']
            linear_combination (yLow - (tZ i.val).2) * hhu
          rw [hsf, ← hi_val]; dsimp only [bendFun, bendPt, creasePt]
          rw [ht_rel, div_mul_cancel₀ _ hwi.ne']; dsimp [wiTen, add2, smul2]; ring
        · have ht_rel : tauCoord i.val q' = tau0Z i + kSlopeTen i * sCoord i.val q' := by
            have hhu := hatNuZ_unit i.val; have hn := hatNuZ_pos_fst i.val; have hk := kSlopeTen_eq_hatNuZ i
            unfold tauCoord sCoord tau0Z; dsimp [dot2, sub2, add2, left2] at hhu ⊢
            rw [hq'_y, ← hk]; field_simp [hn.ne']
            linear_combination (yLow - (tZ i.val).2) * hhu
          rw [hsf, ← hi_val]; dsimp only [bendFun, bendPt, creasePt]
          rw [ht_rel, div_mul_cancel₀ _ hwi.ne']; dsimp [wiTen, add2, smul2]; ring
        · rw [hsf, ← hi_val]; dsimp only [bendFun, bendZPt, wiTen, epsTen, zTen]
  · rintro (⟨i, t, ht, hx, hy, hz⟩ | ⟨i, u, hu, hx, hy, hz⟩)
    · exact flatCurtain_of_mem_flat ⟨t, ht, hx, hy, hz⟩
    · exact bendCurtain_of_mem_bend ⟨u, hu, hx, hy, hz⟩


/-!
## Part 3 Final Assembly: 41-chart `CocycleData`, `fox3_isCoveringMap`, meridians `γ₁, γ₂`, and `not_isUnknotted_mobiusF`
-/

inductive Chart : Type
  | free
  | bend (p : Fin 10)
  | flat (s : Fin 20)
  | crossHi (m : Fin 5)
  | crossLo (m : Fin 5)
deriving DecidableEq

abbrev K0C := ↥(K0ᶜ : Set (ℝ × ℝ × ℝ))

def sgnPerm (b : Bool) (c : Fin 3) : Equiv.Perm (Fin 3) :=
  if b then 1 else foxTau c

lemma permOf_mul_sgn (c : Fin 3) {x : ℝ} (hx : x ≠ 0) (b : Bool) :
    permOf c (if b then x else -x) = permOf c x * sgnPerm b c := by
  cases b
  · simp [sgnPerm, permOf_neg c hx]
  · simp [sgnPerm]

lemma sgnPerm_inv (b : Bool) (c : Fin 3) : (sgnPerm b c)⁻¹ = sgnPerm b c := by
  cases b <;> simp [sgnPerm, foxTau_inv]

lemma sgnPerm_mul_self (b : Bool) (c : Fin 3) : sgnPerm b c * sgnPerm b c = 1 := by
  cases b <;> simp [sgnPerm, foxTau_mul_self]

def allCurtains : Set (ℝ × ℝ × ℝ) :=
  (⋃ i : Fin 10, flatCurtain i) ∪ (⋃ i : Fin 10, bendCurtain i)

lemma isClosed_allCurtains : IsClosed allCurtains :=
  (isClosed_iUnion_of_finite isClosed_flatCurtain).union
    (isClosed_iUnion_of_finite isClosed_bendCurtain)

def chartU : Chart → Set K0C
  | .free => {q | q.val ∉ allCurtains}
  | .bend p => {q | dot2 (sub2 (xy3 q.val) (BCtr p)) (sub2 (xy3 q.val) (BCtr p)) < rB ^ 2 ∧
      q.val.2.2 < bendCurveZ p (xy3 q.val)}
  | .flat s =>
    let p := subPiece s
    {q | subT0 s + tIn < dot2 (sub2 (xy3 q.val) (segA p)) (dTen p) ∧
         dot2 (sub2 (xy3 q.val) (segA p)) (dTen p) < subT1 s - tIn ∧
         |flatSide p (xy3 q.val)| < wF ∧
         q.val.2.2 < hScale * (zTen p : ℝ)}
  | .crossHi m =>
    {q | dot2 (sub2 (xy3 q.val) (XCtr m)) (sub2 (xy3 q.val) (XCtr m)) < rX ^ 2 ∧
         q.val.2.2 < hScale * (zTen (crossOv m) : ℝ) ∧
         (hScale * (zTen (crossUn m) : ℝ) < q.val.2.2 ∨ flatSide (crossUn m) (xy3 q.val) ≠ 0)}
  | .crossLo m =>
    {q | dot2 (sub2 (xy3 q.val) (XCtr m)) (sub2 (xy3 q.val) (XCtr m)) < rX ^ 2 ∧
         q.val.2.2 < hScale * (zTen (crossUn m) : ℝ)}

lemma isOpen_chartU (c : Chart) : IsOpen (chartU c) := by
  have hxy : Continuous (fun q : K0C => xy3 q.val) := by
    unfold xy3; exact (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have hz : Continuous (fun q : K0C => q.val.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hfs : ∀ p : Fin 10, Continuous (fun q : K0C => flatSide p (xy3 q.val)) := fun p => by
    unfold flatSide dot2 sub2; fun_prop
  cases c with
  | free => exact isClosed_allCurtains.isOpen_compl.preimage continuous_subtype_val
  | bend p =>
    have hb : Continuous (fun q : K0C => bendCurveZ p (xy3 q.val)) := by
      unfold bendCurveZ bendS dot2 sub2
      exact continuous_const.add (continuous_const.mul (contDiff_profY.continuous.comp (by fun_prop)))
    have hdb : Continuous (fun q : K0C => dot2 (sub2 (xy3 q.val) (BCtr p)) (sub2 (xy3 q.val) (BCtr p))) := by
      unfold dot2 sub2; fun_prop
    exact (isOpen_lt hdb continuous_const).inter (isOpen_lt hz hb)
  | flat s =>
    let p := subPiece s
    have hd : Continuous (fun q : K0C => dot2 (sub2 (xy3 q.val) (segA p)) (dTen p)) := by
      unfold dot2 sub2; fun_prop
    exact (isOpen_lt continuous_const hd).inter
      ((isOpen_lt hd continuous_const).inter
        ((isOpen_lt (continuous_abs.comp (hfs p)) continuous_const).inter
          (isOpen_lt hz continuous_const)))
  | crossHi m =>
    have hdx : Continuous (fun q : K0C => dot2 (sub2 (xy3 q.val) (XCtr m)) (sub2 (xy3 q.val) (XCtr m))) := by
      unfold dot2 sub2; fun_prop
    exact (isOpen_lt hdx continuous_const).inter
      ((isOpen_lt hz continuous_const).inter
        ((isOpen_lt continuous_const hz).union (isOpen_ne_fun (hfs (crossUn m)) continuous_const)))
  | crossLo m =>
    have hdx : Continuous (fun q : K0C => dot2 (sub2 (xy3 q.val) (XCtr m)) (sub2 (xy3 q.val) (XCtr m))) := by
      unfold dot2 sub2; fun_prop
    exact (isOpen_lt hdx continuous_const).inter
      (isOpen_lt hz continuous_const)

def chartPhi (c : Chart) (p : ℝ × ℝ × ℝ) : Equiv.Perm (Fin 3) :=
  match c with
  | .free => 1
  | .bend b => permOf (bendCol b) (bendSide b (xy3 p))
  | .flat s => permOf (subCol s) (flatSide (subPiece s) (xy3 p))
  | .crossHi m =>
    let ovS := flatSide (crossOv m) (xy3 p)
    permOf (crossOvCol m) (if crossArmSgnUnA m then ovS else -ovS)
  | .crossLo m =>
    let ovS := flatSide (crossOv m) (xy3 p)
    let unS := flatSide (crossUn m) (xy3 p)
    permOf (crossOvCol m) (if crossArmSgnUnA m then ovS else -ovS) *
      permOf (crossUnBefore m) unS

def gFlatBend (s : Fin 20) (b : Fin 10) : Equiv.Perm (Fin 3) :=
  if s = bendLeftSub b then sgnPerm (bendSgnL b) (bendCol b)
  else if s = bendRightSub b then sgnPerm (!bendSgnL b) (bendCol b)
  else 1

def gFlatCrossHi (s : Fin 20) (m : Fin 5) (p : ℝ × ℝ × ℝ) : Equiv.Perm (Fin 3) :=
  if s = crossOvA m ∨ s = crossOvB m then sgnPerm (crossArmSgnUnA m) (crossOvCol m)
  else if s = crossUnA m then permOf (crossUnBefore m) (flatSide (crossUn m) (xy3 p))
  else if s = crossUnB m then foxTau (crossOvCol m) * permOf (crossUnAfter m) (flatSide (crossUn m) (xy3 p))
  else 1

def gFlatCrossLo (s : Fin 20) (m : Fin 5) : Equiv.Perm (Fin 3) :=
  if s = crossOvA m then foxTau (crossUnBefore m) * sgnPerm (crossArmSgnUnA m) (crossOvCol m)
  else if s = crossOvB m then sgnPerm (crossArmSgnUnA m) (crossOvCol m)
  else if s = crossUnA m then 1
  else if s = crossUnB m then foxTau (crossOvCol m)
  else 1

def chartG (i j : Chart) (p : ℝ × ℝ × ℝ) : Equiv.Perm (Fin 3) :=
  match i, j with
  | .free, .free => 1
  | c, .free => chartPhi c p
  | .free, c => (chartPhi c p)⁻¹
  | .bend _, .bend _ => 1
  | .flat _, .flat _ => 1
  | .flat s, .bend b => gFlatBend s b
  | .bend b, .flat s => (gFlatBend s b)⁻¹
  | .crossHi _, .crossHi _ => 1
  | .crossLo _, .crossLo _ => 1
  | .crossLo m, .crossHi m' =>
    if m = m' then permOf (crossUnBefore m) (flatSide (crossUn m) (xy3 p)) else 1
  | .crossHi m, .crossLo m' =>
    if m = m' then permOf (crossUnBefore m) (flatSide (crossUn m) (xy3 p)) else 1
  | .flat s, .crossHi m => gFlatCrossHi s m p
  | .crossHi m, .flat s => (gFlatCrossHi s m p)⁻¹
  | .flat s, .crossLo m => gFlatCrossLo s m
  | .crossLo m, .flat s => (gFlatCrossLo s m)⁻¹
  | .bend _, .crossHi _ => 1
  | .crossHi _, .bend _ => 1
  | .bend _, .crossLo _ => 1
  | .crossLo _, .bend _ => 1

lemma chartG_id (i : Chart) (p : ℝ × ℝ × ℝ) : chartG i i p = 1 := by
  cases i <;> simp [chartG]

lemma chartG_symm (i j : Chart) (p : ℝ × ℝ × ℝ) :
    chartG j i p = (chartG i j p)⁻¹ := by
  cases i <;> cases j <;> simp [chartG, permOf_inv]
  all_goals (split_ifs with h1 h2 <;> simp_all [permOf_inv])

lemma cross_fox_eq (m : Fin 5) :
    foxTau (crossOvCol m) * foxTau (crossUnBefore m) =
    foxTau (crossUnAfter m) * foxTau (crossOvCol m) := by
  fin_cases m <;>
    exact foxTau_conj _ _ _ (by decide)

lemma cross_fox_eq' (m : Fin 5) :
    foxTau (crossUnBefore m) * foxTau (crossOvCol m) =
    foxTau (crossOvCol m) * foxTau (crossUnAfter m) := by
  have h := congrArg Inv.inv (cross_fox_eq m)
  simp only [mul_inv_rev, foxTau_inv] at h
  exact h

lemma cross_arms_distinct (m : Fin 5) :
    crossOvA m ≠ crossOvB m ∧ crossOvA m ≠ crossUnA m ∧ crossOvA m ≠ crossUnB m ∧
    crossOvB m ≠ crossUnA m ∧ crossOvB m ≠ crossUnB m ∧ crossUnA m ≠ crossUnB m := by
  fin_cases m <;> decide

/-! ### Geometric & Euclidean helpers -/

lemma dot2_self_nonneg (v : ℝ × ℝ) : 0 ≤ dot2 v v := by
  dsimp [dot2]; nlinarith [sq_nonneg v.1, sq_nonneg v.2]

lemma dot2_self_eq_zero (v : ℝ × ℝ) : dot2 v v = 0 ↔ v = (0, 0) := by
  constructor
  · intro h; dsimp [dot2] at h; ext <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  · rintro rfl; simp [dot2]


lemma dot2_cs (u v : ℝ × ℝ) : (dot2 u v) ^ 2 ≤ dot2 u u * dot2 v v := by
  dsimp [dot2]; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]

lemma dot2_add_sq_le (a b : ℝ × ℝ) {ra rb : ℝ} (hra : 0 ≤ ra) (hrb : 0 ≤ rb)
    (ha : dot2 a a ≤ ra ^ 2) (hb : dot2 b b ≤ rb ^ 2) :
    dot2 (add2 a b) (add2 a b) ≤ (ra + rb) ^ 2 := by
  have hcs : (dot2 a b) ^ 2 ≤ (ra * rb) ^ 2 := by
    calc (dot2 a b) ^ 2 ≤ dot2 a a * dot2 b b := dot2_cs a b
      _ ≤ ra ^ 2 * rb ^ 2 := mul_le_mul ha hb (dot2_self_nonneg b) (sq_nonneg ra)
      _ = (ra * rb) ^ 2 := by ring
  have h1 : dot2 a b ≤ ra * rb := by nlinarith [mul_nonneg hra hrb]
  have heq : dot2 (add2 a b) (add2 a b) = dot2 a a + 2 * dot2 a b + dot2 b b := by dsimp [dot2, add2]; ring
  rw [heq]; nlinarith

lemma dot2_add_sq_lt (a b : ℝ × ℝ) {ra rb : ℝ} (hra : 0 ≤ ra) (hrb : 0 ≤ rb)
    (ha : dot2 a a < ra ^ 2) (hb : dot2 b b ≤ rb ^ 2) :
    dot2 (add2 a b) (add2 a b) < (ra + rb) ^ 2 := by
  have hcs := dot2_cs a b
  have hprod : (dot2 a b) ^ 2 ≤ (ra * rb) ^ 2 := by
    calc (dot2 a b) ^ 2 ≤ dot2 a a * dot2 b b := hcs
      _ ≤ ra ^ 2 * rb ^ 2 := mul_le_mul ha.le hb (dot2_self_nonneg b) (sq_nonneg ra)
      _ = (ra * rb) ^ 2 := by ring
  have h1 : dot2 a b ≤ ra * rb := by nlinarith [mul_nonneg hra hrb]
  dsimp [dot2, add2] at ha hb h1 ⊢; nlinarith

lemma dot2_sub_comm (a b : ℝ × ℝ) : dot2 (sub2 a b) (sub2 a b) = dot2 (sub2 b a) (sub2 b a) := by dsimp [dot2, sub2]; ring

lemma dot2_sub_triangle (p q r : ℝ × ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hpq : dot2 (sub2 p q) (sub2 p q) < R ^ 2)
    (hqr : dot2 (sub2 q r) (sub2 q r) ≤ δ ^ 2) :
    dot2 (sub2 p r) (sub2 p r) < (R + δ) ^ 2 := by
  have heq : sub2 p r = add2 (sub2 p q) (sub2 q r) := by ext <;> simp [sub2, add2]
  rw [heq]; exact dot2_add_sq_lt _ _ hR hδ hpq hqr

lemma dot2_sub_rev_gt (p q r : ℝ × ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδR : δ ≤ R)
    (hpr : R ^ 2 < dot2 (sub2 p r) (sub2 p r))
    (hqr : dot2 (sub2 q r) (sub2 q r) ≤ δ ^ 2) :
    (R - δ) ^ 2 < dot2 (sub2 p q) (sub2 p q) := by
  by_contra h; push_neg at h
  have := dot2_add_sq_le (sub2 p q) (sub2 q r) (by linarith) hδ h hqr
  have heq : add2 (sub2 p q) (sub2 q r) = sub2 p r := by ext <;> simp [sub2, add2]
  rw [heq] at this; nlinarith

lemma dot2_dTen_unit (i : Fin 10) : dot2 (dTen i) (dTen i) = 1 := dArr_unit (mod5 i.val)
lemma dot2_nTen_unit (i : Fin 10) : dot2 (nTen i) (nTen i) = 1 := dot2_nZ_nZ i.val
lemma dot2_dTen_nTen (i : Fin 10) : dot2 (dTen i) (nTen i) = 0 := dot2_dZ_nZ i.val
lemma dot2_nTen_dTen (i : Fin 10) : dot2 (nTen i) (dTen i) = 0 := by rw [dot2_comm]; exact dot2_dTen_nTen i

lemma orthonormal_decomp (i : Fin 10) (xy : ℝ × ℝ) :
    xy = add2 (flatSegPt i (dot2 (sub2 xy (segA i)) (dTen i))) (smul2 (flatSide i xy) (nTen i)) := by
  have hd := dot2_dTen_unit i
  have hn := dot2_nTen_unit i
  have hdn := dot2_dTen_nTen i
  set d := dTen i; set n := nTen i; set v := sub2 xy (segA i)
  have hdet : d.1 * n.2 - d.2 * n.1 ≠ 0 := by
    intro h0
    have hsq : (d.1 * n.2 - d.2 * n.1) ^ 2 = 1 := by
      dsimp [dot2] at hd hn hdn
      linear_combination (n.1 * n.1 + n.2 * n.2) * hd + hn - (d.1 * n.1 + d.2 * n.2) * hdn
    rw [h0] at hsq; norm_num at hsq
  have heq : v = add2 (smul2 (dot2 v d) d) (smul2 (dot2 v n) n) := by
    have h1 : dot2 (sub2 v (add2 (smul2 (dot2 v d) d) (smul2 (dot2 v n) n))) d = 0 := by
      dsimp [dot2, sub2, add2, smul2] at hd hdn ⊢
      linear_combination -(v.1 * d.1 + v.2 * d.2) * hd - (v.1 * n.1 + v.2 * n.2) * hdn
    have h2 : dot2 (sub2 v (add2 (smul2 (dot2 v d) d) (smul2 (dot2 v n) n))) n = 0 := by
      dsimp [dot2, sub2, add2, smul2] at hn hdn ⊢
      linear_combination -(v.1 * d.1 + v.2 * d.2) * hdn - (v.1 * n.1 + v.2 * n.2) * hn
    dsimp [dot2, sub2, add2, smul2] at h1 h2 ⊢
    ext
    · apply mul_left_cancel₀ hdet; dsimp [add2, smul2]; linear_combination n.2 * h1 - d.2 * h2
    · apply mul_left_cancel₀ hdet; dsimp [add2, smul2]; linear_combination -n.1 * h1 + d.1 * h2
  have hv := congrArg (add2 (segA i)) heq
  dsimp only [v, flatSegPt, flatSide, add2, sub2, smul2] at hv ⊢
  ext
  · have := congrArg Prod.fst hv; dsimp at this; linarith
  · have := congrArg Prod.snd hv; dsimp at this; linarith

lemma flatSide_flatSegPt (i : Fin 10) (t : ℝ) : flatSide i (flatSegPt i t) = 0 := by
  have hdn := dot2_dTen_nTen i
  unfold flatSide flatSegPt
  dsimp [dot2, sub2, add2, smul2] at hdn ⊢; linear_combination t * hdn

lemma flatSide_add_normal (i : Fin 10) (t e : ℝ) :
    flatSide i (add2 (flatSegPt i t) (smul2 e (nTen i))) = e := by
  have hdn := dot2_dTen_nTen i; have hn := dot2_nTen_unit i
  unfold flatSide flatSegPt
  dsimp [dot2, sub2, add2, smul2] at hdn hn ⊢; linear_combination t * hdn + e * hn

lemma flatSide_segB (i : Fin 10) : flatSide i (segB i) = 0 := by
  rw [segB_eq_add_len]; exact flatSide_flatSegPt i (segLen i)

lemma dot2_flatSegPt_sub_segA (i : Fin 10) (t : ℝ) :
    dot2 (sub2 (flatSegPt i t) (segA i)) (dTen i) = t := by
  have hd := dot2_dTen_unit i
  unfold flatSegPt; dsimp [dot2, sub2, add2, smul2] at hd ⊢; linear_combination t * hd

lemma hScale_zTen_lt {i j : Fin 10} (h : zTen i < zTen j) :
    hScale * (zTen i : ℝ) < hScale * (zTen j : ℝ) :=
  mul_lt_mul_of_pos_left (by exact_mod_cast h) hScale_pos

lemma segA_err_sq (i : Fin 10) : dot2 (sub2 (segA i) (segAQ i)) (sub2 (segA i) (segAQ i)) < (1 / 1000000 : ℝ) ^ 2 := by
  rcases segA_approx_and_len.1 i with ⟨h1, h2, _, _, _⟩
  rw [abs_lt] at h1 h2
  dsimp [dot2, sub2, epsSeg] at h1 h2 ⊢
  nlinarith

lemma segB_err_sq (i : Fin 10) : dot2 (sub2 (segB i) (segBQ i)) (sub2 (segB i) (segBQ i)) < (1 / 1000000 : ℝ) ^ 2 := by
  rcases segA_approx_and_len.1 i with ⟨_, _, h1, h2, _⟩
  rw [abs_lt] at h1 h2
  dsimp [dot2, sub2, epsSeg] at h1 h2 ⊢
  nlinarith

lemma segB_near_BCtr (b : Fin 10) :
    dot2 (sub2 (segB b) (BCtr b)) (sub2 (segB b) (BCtr b)) < (1 / 100000 : ℝ) ^ 2 := by
  have hbq : dot2 (sub2 (segBQ b) (BCtr b)) (sub2 (segBQ b) (BCtr b)) ≤ (1 / 1000000 : ℝ) ^ 2 := by
    fin_cases b <;> norm_num [segBQ, BCtr, dot2, sub2]
  have := dot2_sub_triangle (segB b) (segBQ b) (BCtr b) (by norm_num) (by norm_num) (segB_err_sq b) hbq
  linarith

lemma flat_pt_approx_Q (i : Fin 10) (t e : ℝ) :
    dot2 (sub2 (add2 (flatSegPt i t) (smul2 e (nTen i)))
               (add2 (add2 (segAQ i) (smul2 t (dTen i))) (smul2 e (nTen i))))
         (sub2 (add2 (flatSegPt i t) (smul2 e (nTen i)))
               (add2 (add2 (segAQ i) (smul2 t (dTen i))) (smul2 e (nTen i)))) < (1 / 1000000 : ℝ) ^ 2 := by
  have heq : sub2 (add2 (flatSegPt i t) (smul2 e (nTen i)))
      (add2 (add2 (segAQ i) (smul2 t (dTen i))) (smul2 e (nTen i))) = sub2 (segA i) (segAQ i) := by
    ext <;> simp [flatSegPt, sub2, add2, smul2]
  rw [heq]; exact segA_err_sq i

lemma flat_segPt_clamp_Q (i : Fin 10) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (segLen i)) :
    ∃ t' ∈ Set.Icc (0 : ℝ) (segLenQ i),
      dot2 (sub2 (flatSegPt i t) (add2 (segAQ i) (smul2 t' (dTen i))))
           (sub2 (flatSegPt i t) (add2 (segAQ i) (smul2 t' (dTen i)))) < (2 / 1000000 : ℝ) ^ 2 := by
  have hlenQ_pos : 0 ≤ segLenQ i := by fin_cases i <;> norm_num [segLenQ]
  refine ⟨min t (segLenQ i), ⟨le_min ht.1 hlenQ_pos, min_le_right _ _⟩, ?_⟩
  have hdiff_len := (segA_approx_and_len.1 i).2.2.2.2
  have hdt : |t - min t (segLenQ i)| ≤ epsSeg := by
    rw [abs_le]
    by_cases hle : t ≤ segLenQ i
    · rw [min_eq_left hle]; norm_num [epsSeg]
    · rw [min_eq_right (le_of_not_ge hle)]
      have := (abs_lt.mp hdiff_len).2; constructor <;> linarith [ht.2]
  have hd := dot2_dTen_unit i
  have heq : sub2 (flatSegPt i t) (add2 (segAQ i) (smul2 (min t (segLenQ i)) (dTen i))) =
      add2 (sub2 (segA i) (segAQ i)) (smul2 (t - min t (segLenQ i)) (dTen i)) := by
    ext <;> simp [flatSegPt, sub2, add2, smul2] <;> ring
  have h2 : dot2 (smul2 (t - min t (segLenQ i)) (dTen i)) (smul2 (t - min t (segLenQ i)) (dTen i)) ≤ (1 / 1000000 : ℝ) ^ 2 := by
    have : dot2 (smul2 (t - min t (segLenQ i)) (dTen i)) (smul2 (t - min t (segLenQ i)) (dTen i)) = (t - min t (segLenQ i)) ^ 2 := by
      dsimp [dot2, smul2] at hd ⊢; linear_combination (t - min t (segLenQ i)) ^ 2 * hd
    rw [this]; rw [abs_le] at hdt; dsimp [epsSeg] at hdt; nlinarith
  rw [heq]
  have := dot2_add_sq_lt (sub2 (segA i) (segAQ i)) (smul2 (t - min t (segLenQ i)) (dTen i))
    (by norm_num) (by norm_num) (segA_err_sq i) h2
  linarith

lemma dot2_tanZ_nuZ (i : ℤ) : dot2 (tanZ i) (nuZ i) = 0 := by
  have h1 : dot2 (dZ i) (dZ i) = 1 := dArr_unit (mod5 i)
  have h2 := dot2_nZ_nZ i
  have h3 := dot2_dZ_nZ i
  unfold tanZ nuZ; dsimp [dot2, add2, smul2] at h1 h2 h3 ⊢
  linear_combination (-(hatNuZ i).2 * (hatNuZ i).1) * h1 + ((hatNuZ i).1 * (hatNuZ i).2) * h2 + ((hatNuZ i).1 ^ 2 - (hatNuZ i).2 ^ 2) * h3

lemma tanZ_nuZ_det_sq (i : ℤ) :
    ((tanZ i).1 * (nuZ i).2 - (tanZ i).2 * (nuZ i).1) ^ 2 = 1 := by
  have h1 := tanZ_unit i; have h2 := nuZ_unit i; have h3 := dot2_tanZ_nuZ i
  dsimp [dot2] at h1 h2 h3
  linear_combination ((nuZ i).1 * (nuZ i).1 + (nuZ i).2 * (nuZ i).2) * h1 + h2 - ((tanZ i).1 * (nuZ i).1 + (tanZ i).2 * (nuZ i).2) * h3

lemma hatNuZ_bounds (b : Fin 10) :
    (hnLo (mod5 b.val)).1 ≤ (hatNuZ b.val).1 ∧ (hatNuZ b.val).1 ≤ (hnHi (mod5 b.val)).1 ∧
    (if b.val < 5 then (hnLo (mod5 b.val)).2 ≤ (hatNuZ b.val).2 ∧ (hatNuZ b.val).2 ≤ (hnHi (mod5 b.val)).2
     else -(hnHi (mod5 b.val)).2 ≤ (hatNuZ b.val).2 ∧ (hatNuZ b.val).2 ≤ -(hnLo (mod5 b.val)).2) := by
  have hb := hatNu5_bounds (mod5 b.val)
  unfold hatNuZ
  by_cases h5 : b.val < 5
  · have he : Even ((b.val : ℤ) / 5) := by rw [show (b.val : ℤ) / 5 = 0 by omega]; decide
    simp [h5, he, hb]
  · have hno : ¬ Even ((b.val : ℤ) / 5) := by rw [show (b.val : ℤ) / 5 = 1 by omega]; decide
    simp only [h5, hno, ↓reduceIte]; exact ⟨hb.1, hb.2.1, by linarith [hb.2.2.2], by linarith [hb.2.2.1]⟩

lemma subT_valid (s : Fin 20) :
    0 ≤ subT0 s ∧ subT0 s + 2 * tIn < subT1 s ∧ subT1 s ≤ segLenQ (subPiece s) + 1 / 1000000 := by
  fin_cases s <;> norm_num [subT0, subT1, tIn, subPiece, segLenQ]

private lemma subT_hit (s : Fin 20) (u : ℝ) (h0 : subT0 s ≤ u) (h1 : u ≤ subT1 s + 11 / 10000000) :
    (subT0 s + tIn < u ∧ u < subT1 s - tIn) ∨
    (|u - subT0 s| ≤ tIn + 11 / 10000000 ∨ |u - subT1 s| ≤ tIn + 11 / 10000000) := by
  have htin : (0 : ℝ) < tIn := by norm_num [tIn]
  by_cases ha : subT0 s + tIn < u
  · by_cases hb : u < subT1 s - tIn
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inr (by rw [abs_le]; constructor <;> linarith))
  · exact Or.inr (Or.inl (by rw [abs_le]; constructor <;> linarith))

private lemma subT_partition (j : Fin 10) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ segLenQ j + 1 / 1000000) :
    (∃ s' : Fin 20, subPiece s' = j ∧ subT0 s' + tIn < u ∧ u < subT1 s' - tIn) ∨
    (∃ s' : Fin 20, subPiece s' = j ∧ (|u - subT0 s'| ≤ tIn + 11 / 10000000 ∨ |u - subT1 s'| ≤ tIn + 11 / 10000000)) := by
  have step : ∀ s' : Fin 20, subPiece s' = j → subT0 s' ≤ u → u ≤ subT1 s' + 11 / 10000000 →
      (∃ s : Fin 20, subPiece s = j ∧ subT0 s + tIn < u ∧ u < subT1 s - tIn) ∨
      (∃ s : Fin 20, subPiece s = j ∧ (|u - subT0 s| ≤ tIn + 11 / 10000000 ∨ |u - subT1 s| ≤ tIn + 11 / 10000000)) :=
    fun s' hs ha hb => (subT_hit s' u ha hb).imp (fun h => ⟨s', hs, h⟩) (fun h => ⟨s', hs, h⟩)
  fin_cases j
  · exact step 0 rfl (by norm_num [subT0]; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)
  · by_cases c1 : u ≤ subT1 1
    · exact step 1 rfl (by norm_num [subT0]; linarith) (by linarith)
    by_cases c2 : u ≤ subT1 2
    · exact step 2 rfl (by norm_num [subT0, subT1] at c1 ⊢; linarith) (by linarith)
    by_cases c3 : u ≤ subT1 3
    · exact step 3 rfl (by norm_num [subT0, subT1] at c2 ⊢; linarith) (by linarith)
    exact step 4 rfl (by norm_num [subT0, subT1] at c3 ⊢; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)
  · exact step 5 rfl (by norm_num [subT0]; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)
  · exact step 6 rfl (by norm_num [subT0]; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)
  · exact step 7 rfl (by norm_num [subT0]; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)
  · by_cases c1 : u ≤ subT1 8
    · exact step 8 rfl (by norm_num [subT0]; linarith) (by linarith)
    exact step 9 rfl (by norm_num [subT0, subT1] at c1 ⊢; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)
  · exact step 10 rfl (by norm_num [subT0]; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)
  · by_cases c1 : u ≤ subT1 11
    · exact step 11 rfl (by norm_num [subT0]; linarith) (by linarith)
    by_cases c2 : u ≤ subT1 12
    · exact step 12 rfl (by norm_num [subT0, subT1] at c1 ⊢; linarith) (by linarith)
    by_cases c3 : u ≤ subT1 13
    · exact step 13 rfl (by norm_num [subT0, subT1] at c2 ⊢; linarith) (by linarith)
    exact step 14 rfl (by norm_num [subT0, subT1] at c3 ⊢; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)
  · by_cases c1 : u ≤ subT1 15
    · exact step 15 rfl (by norm_num [subT0]; linarith) (by linarith)
    exact step 16 rfl (by norm_num [subT0, subT1] at c1 ⊢; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)
  · by_cases c1 : u ≤ subT1 17
    · exact step 17 rfl (by norm_num [subT0]; linarith) (by linarith)
    by_cases c2 : u ≤ subT1 18
    · exact step 18 rfl (by norm_num [subT0, subT1] at c1 ⊢; linarith) (by linarith)
    exact step 19 rfl (by norm_num [subT0, subT1] at c2 ⊢; linarith) (by norm_num [subT1, segLenQ] at h1 ⊢; linarith)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
lemma subseg_end_near_disk (s : Fin 20) (isEnd : Bool) :
    let lab := if isEnd then subLab1 s else subLab0 s
    let k : Fin 15 := ⟨if lab < 10 then lab else if lab < 15 then lab else lab - 5, by fin_cases s <;> cases isEnd <;> decide⟩
    dot2 (sub2 (add2 (segAQ (subPiece s)) (smul2 (if isEnd then subT1 s else subT0 s) (dTen (subPiece s)))) (allDiskCtr k))
         (sub2 (add2 (segAQ (subPiece s)) (smul2 (if isEnd then subT1 s else subT0 s) (dTen (subPiece s)))) (allDiskCtr k)) < (2 / 10000 : ℝ) ^ 2 := by
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  intro lab k; dsimp only [lab, k]
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨
            s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 := by
    fin_cases s <;> simp
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases isEnd <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, subT0, subT1, subLab0, subLab1, subPiece, allDiskCtr,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat];
     norm_num [segAQ, dTen, dZ, dArr, BCtr, XCtr, add2, smul2, sub2, dot2,
      hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9])


private lemma crease_dot_rels (b : Fin 10) :
    dot2 (dZ (next10 b).val) (nuZ b.val) = -(hatNuZ b.val).1 ∧
    dot2 (dZ (next10 b).val) (tanZ b.val) = -(hatNuZ b.val).2 ∧
    dot2 (nZ (next10 b).val) (nuZ b.val) = -(hatNuZ b.val).2 ∧
    dot2 (nZ (next10 b).val) (tanZ b.val) = (hatNuZ b.val).1 := by
  have h1 : dot2 (dZ b.val) (dZ b.val) = 1 := dArr_unit (mod5 b.val)
  have h1' : dot2 (dZ (next10 b).val) (dZ (next10 b).val) = 1 := dArr_unit (mod5 (next10 b).val)
  have h2 := dot2_nZ_nZ b.val
  have h3 := dot2_dZ_nZ b.val
  have hu := hatNuZ_unit b.val
  have hp := hatNuZ_perp_eZ b.val
  have hmod : mod5 ((b.val : ℤ) + 1) = mod5 (next10 b).val := by fin_cases b <;> decide
  have he' : eZ b.val = add2 (dZ b.val) (dZ (next10 b).val) := by
    unfold eZ dZ; rw [hmod]
  rw [he'] at hp
  set c := dot2 (dZ (next10 b).val) (dZ b.val)
  set s := dot2 (dZ (next10 b).val) (nZ b.val)
  set a1 := (hatNuZ b.val).1
  set a2 := (hatNuZ b.val).2
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    by_cases hev : Even (b.val : ℤ)
    · have hs_eq : s = dot2 (dZ (next10 b).val) (left2 (dZ b.val)) := by simp [s, nZ, hev]
      rw [hs_eq]; dsimp [c, dot2, left2] at h1 h1' ⊢
      linear_combination ((dZ (next10 b).val).1 ^ 2 + (dZ (next10 b).val).2 ^ 2) * h1 + h1'
    · have hs_eq : s = -dot2 (dZ (next10 b).val) (left2 (dZ b.val)) := by simp [s, nZ, hev, dot2, smul2]; ring
      rw [hs_eq]; dsimp [c, dot2, left2] at h1 h1' ⊢
      linear_combination ((dZ (next10 b).val).1 ^ 2 + (dZ (next10 b).val).2 ^ 2) * h1 + h1'
  have hperp : a1 * (1 + c) + a2 * s = 0 := by
    have hdot_d : dot2 (add2 (dZ b.val) (dZ (next10 b).val)) (dZ b.val) = 1 + c := by
      dsimp [c, dot2, add2] at h1 ⊢; linarith
    have hdot_n : dot2 (add2 (dZ b.val) (dZ (next10 b).val)) (nZ b.val) = s := by
      dsimp [s, dot2, add2] at h3 ⊢; linarith
    rw [hdot_d, hdot_n] at hp; exact hp
  have hc_ne : 1 + c ≠ 0 := by
    intro h0
    have hc1 : c = -1 := by linarith
    have hs0 : s = 0 := by
      have : s ^ 2 = 0 := by nlinarith [hcs_sq, sq_nonneg s]
      exact sq_eq_zero_iff.mp this
    have : dZ (next10 b).val = smul2 (-1) (dZ b.val) := by
      have hsq : dot2 (add2 (dZ (next10 b).val) (dZ b.val)) (add2 (dZ (next10 b).val) (dZ b.val)) = 0 := by
        have hexp : dot2 (add2 (dZ (next10 b).val) (dZ b.val)) (add2 (dZ (next10 b).val) (dZ b.val)) =
            dot2 (dZ (next10 b).val) (dZ (next10 b).val) + 2 * c + dot2 (dZ b.val) (dZ b.val) := by
          dsimp [c, dot2, add2]; ring
        rw [hexp]; linarith [show dot2 (dZ b.val) (dZ b.val) = 1 from dArr_unit (mod5 b.val), show dot2 (dZ (next10 b).val) (dZ (next10 b).val) = 1 from dArr_unit (mod5 (next10 b).val)]
      have hz := (dot2_self_eq_zero _).mp hsq
      ext
      · have := congrArg Prod.fst hz; dsimp [add2, smul2] at this ⊢; linarith
      · have := congrArg Prod.snd hz; dsimp [add2, smul2] at this ⊢; linarith
    have hneg : eZ b.val = (0, 0) := by rw [he', this]; ext <;> simp [add2, smul2]
    have hne := eZ_nZ_ne_zero b.val; rw [hneg] at hne; simp [dot2] at hne
  have hs_n1_c_n2 : s * a1 - c * a2 = -a2 := by
    apply mul_left_cancel₀ hc_ne
    dsimp [dot2] at hu
    linear_combination s * hperp - a2 * hcs_sq
  have hs_n2_c_n1 : s * a2 + c * a1 = -a1 := by
    linarith
  have hrel : dot2 (nZ (next10 b).val) (dZ b.val) = s ∧
              dot2 (nZ (next10 b).val) (nZ b.val) = -c := by
    have hpar : Even (b.val : ℤ) ↔ ¬Even ((next10 b).val : ℤ) := by
      fin_cases b <;> simp [next10, Int.even_iff]
    by_cases hev : Even (b.val : ℤ)
    · have hno : ¬Even ((next10 b).val : ℤ) := hpar.mp hev
      dsimp only [s, c]; simp only [nZ, hev, hno, ↓reduceIte, dot2, left2, smul2]
      exact ⟨by ring, by ring⟩
    · have hev' : Even ((next10 b).val : ℤ) := by by_contra h; exact hev (hpar.mpr h)
      dsimp only [s, c]; simp only [nZ, hev, hev', ↓reduceIte, dot2, left2, smul2]
      exact ⟨by ring, by ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold nuZ; change dot2 (dZ (next10 b).val) (add2 (smul2 a1 (dZ b.val)) (smul2 a2 (nZ b.val))) = -a1
    have : dot2 (dZ (next10 b).val) (add2 (smul2 a1 (dZ b.val)) (smul2 a2 (nZ b.val))) = a1 * c + a2 * s := by
      dsimp [c, s, dot2, add2, smul2]; ring
    linarith
  · unfold tanZ; change dot2 (dZ (next10 b).val) (add2 (smul2 (-a2) (dZ b.val)) (smul2 a1 (nZ b.val))) = -a2
    have : dot2 (dZ (next10 b).val) (add2 (smul2 (-a2) (dZ b.val)) (smul2 a1 (nZ b.val))) = s * a1 - c * a2 := by
      dsimp [c, s, dot2, add2, smul2]; ring
    linarith
  · unfold nuZ; change dot2 (nZ (next10 b).val) (add2 (smul2 a1 (dZ b.val)) (smul2 a2 (nZ b.val))) = -a2
    have : dot2 (nZ (next10 b).val) (add2 (smul2 a1 (dZ b.val)) (smul2 a2 (nZ b.val))) =
        a1 * dot2 (nZ (next10 b).val) (dZ b.val) + a2 * dot2 (nZ (next10 b).val) (nZ b.val) := by
      dsimp [dot2, add2, smul2]; ring
    rw [this, hrel.1, hrel.2]; linarith
  · unfold tanZ; change dot2 (nZ (next10 b).val) (add2 (smul2 (-a2) (dZ b.val)) (smul2 a1 (nZ b.val))) = a1
    have : dot2 (nZ (next10 b).val) (add2 (smul2 (-a2) (dZ b.val)) (smul2 a1 (nZ b.val))) =
        -a2 * dot2 (nZ (next10 b).val) (dZ b.val) + a1 * dot2 (nZ (next10 b).val) (nZ b.val) := by
      dsimp [dot2, add2, smul2]; ring
    rw [this, hrel.1, hrel.2]; linarith

lemma bendPt_near_BCtr (b : Fin 10) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    dot2 (sub2 (bendPt b u) (BCtr b)) (sub2 (bendPt b u) (BCtr b)) < (rB - 3 / 100000) ^ 2 := by
  have hwi : 0 < wiTen b := wiArr_pos (mod5 b.val)
  have hpx0 : 0 ≤ profX u := profX_nonneg hu
  have hpx1 : profX u ≤ 1 / 2 := profX_le_half hu
  have hdiff : sub2 (bendPt b u) (segB b) =
      add2 (smul2 (u * wiTen b * kSlopeTen b) (tanZ b.val)) (smul2 (wiTen b * profX u) (nuZ b.val)) := by
    have h0 := bendPt_zero b
    rw [← h0]; unfold bendPt; rw [profX_zero]
    ext <;> simp [add2, smul2, sub2] <;> ring
  have ht_u : dot2 (tanZ b.val) (tanZ b.val) = 1 := tanZ_unit b.val
  have hn_u : dot2 (nuZ b.val) (nuZ b.val) = 1 := nuZ_unit b.val
  have htn : dot2 (tanZ b.val) (nuZ b.val) = 0 := dot2_tanZ_nuZ b.val
  have hstep : dot2 (sub2 (bendPt b u) (segB b)) (sub2 (bendPt b u) (segB b)) ≤
      (wiTen b * |kSlopeTen b| + wiTen b / 2) ^ 2 := by
    rw [hdiff]
    have h1 : dot2 (smul2 (u * wiTen b * kSlopeTen b) (tanZ b.val)) (smul2 (u * wiTen b * kSlopeTen b) (tanZ b.val)) ≤
        (wiTen b * |kSlopeTen b|) ^ 2 := by
      have : dot2 (smul2 (u * wiTen b * kSlopeTen b) (tanZ b.val)) (smul2 (u * wiTen b * kSlopeTen b) (tanZ b.val)) =
          (u * wiTen b * kSlopeTen b) ^ 2 := by dsimp [dot2, smul2] at ht_u ⊢; linear_combination (u * wiTen b * kSlopeTen b) ^ 2 * ht_u
      rw [this]; rw [show (wiTen b * |kSlopeTen b|) ^ 2 = (wiTen b * kSlopeTen b) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
      have : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith [sq_nonneg (wiTen b * kSlopeTen b)]
    have h2 : dot2 (smul2 (wiTen b * profX u) (nuZ b.val)) (smul2 (wiTen b * profX u) (nuZ b.val)) ≤
        (wiTen b / 2) ^ 2 := by
      have : dot2 (smul2 (wiTen b * profX u) (nuZ b.val)) (smul2 (wiTen b * profX u) (nuZ b.val)) =
          (wiTen b * profX u) ^ 2 := by dsimp [dot2, smul2] at hn_u ⊢; linear_combination (wiTen b * profX u) ^ 2 * hn_u
      rw [this]; have hwi := wiArr_pos (mod5 b.val); have hp0 := profX_nonneg hu; have hp1 := profX_le_half hu
      change (wiTen b * profX u) ^ 2 ≤ (wiTen b / 2) ^ 2
      have hlo : 0 ≤ wiTen b * profX u := mul_nonneg hwi.le hp0
      have hhi : wiTen b * profX u ≤ wiTen b / 2 := by nlinarith
      nlinarith
    exact dot2_add_sq_le _ _ (by positivity) (by positivity) h1 h2
  have hrad := bend_radius_bound b
  have hsq : dot2 (sub2 (bendPt b u) (BCtr b)) (sub2 (bendPt b u) (BCtr b)) <
      ((1 / 100000 : ℝ) + (wiTen b * |kSlopeTen b| + wiTen b / 2)) ^ 2 := by
    have heq : sub2 (bendPt b u) (BCtr b) = add2 (sub2 (segB b) (BCtr b)) (sub2 (bendPt b u) (segB b)) := by
      ext <;> simp [sub2, add2]
    rw [heq]
    exact dot2_add_sq_lt _ _ (by norm_num) (by positivity) (segB_near_BCtr b) hstep
  have hle : (1 / 100000 : ℝ) + (wiTen b * |kSlopeTen b| + wiTen b / 2) ≤ rB - 3 / 100000 := by linarith
  nlinarith [show 0 ≤ (1 / 100000 : ℝ) + (wiTen b * |kSlopeTen b| + wiTen b / 2) by positivity]

lemma bendPt_one_eq_segA_next (b : Fin 10) : bendPt b 1 = segA (next10 b) := by
  have h1 : bendPt b 1 = add2 (VZ ((b.val : ℤ) + 1)) (smul2 (tau0Z b + kSlopeTen b * wiTen b) (tanZ b.val)) := by
    unfold bendPt; rw [profX_one, mul_zero, one_mul]; ext <;> simp [add2, smul2]
  have h2 : segA (next10 b) = add2 (VZ ((b.val : ℤ) + 1)) (smul2 (tau0Z b + kSlopeTen b * wiTen b) (tanZ b.val)) := by
    set qx := xHiZ b + wiTen b / (hatNuZ b.val).1 + (tZ b.val).1
    have ha := AZ_succ_eq_decomp b.val (qx, yLow)
    have hhn := hatNuZ_pos_fst b.val
    have hks := kSlopeTen_eq_hatNuZ b
    have hs : sCoord b.val (qx, yLow) = wiTen b := by
      rw [sCoord_eq_mul_x_diff, ratio_eq_kSlopeTen b]; dsimp only [qx, xHiZ]; field_simp [hhn.ne']; ring
    have ht : tauCoord b.val (qx, yLow) = tau0Z b + kSlopeTen b * wiTen b := by
      have hhu := hatNuZ_unit b.val
      unfold tauCoord tau0Z; dsimp [dot2, sub2, add2, left2] at hhu ⊢
      dsimp only [qx, xHiZ]; rw [← hks]; field_simp [hhn.ne']
      linear_combination (yLow - (tZ b.val).2) * hhu
    rw [hs, ht] at ha
    have hprev_eq : prev10 (next10 b) = b := by fin_cases b <;> decide
    have hts := tZ_succ b.val
    have ht1 : (tZ ((b.val : ℤ) + 1)).1 = (tZ b.val).1 + wiTen b * (hatNuZ b.val).1 := congrArg Prod.fst hts
    have ht2 : (tZ ((b.val : ℤ) + 1)).2 = (tZ b.val).2 + wiTen b * (hatNuZ b.val).2 := congrArg Prod.snd hts
    have hr : (hatNuZ b.val).2 = -(hatNuZ b.val).1 * kSlopeTen b := by rw [← hks]; field_simp [hhn.ne']
    have hhu := hatNuZ_unit b.val
    have hxz_step : qx - (tZ ((b.val : ℤ) + 1)).1 = XZ ((b.val : ℤ) + 1) + (yLow - (tZ ((b.val : ℤ) + 1)).2) * kSlopeTen b := by
      dsimp only [qx, xHiZ]; rw [ht1, ht2]; dsimp [dot2] at hhu; rw [hr] at hhu ⊢
      have hsq : (hatNuZ b.val).1 ^ 2 * (1 + kSlopeTen b ^ 2) = 1 := by linear_combination hhu
      field_simp [hhn.ne']; linear_combination -wiTen b * hsq
    have hseg_eq : segA (next10 b) = AZ ((b.val : ℤ) + 1) (XZ ((b.val : ℤ) + 1) + (yLow - (tZ ((b.val : ℤ) + 1)).2) * kSlopeTen b, yLow - (tZ ((b.val : ℤ) + 1)).2) := by
      by_cases h9 : b.val < 9
      · have hnv : ((next10 b).val : ℤ) = (b.val : ℤ) + 1 := by
          dsimp [next10]; exact_mod_cast Nat.mod_eq_of_lt (show b.val + 1 < 10 by omega)
        simp [segA, xLoZ, hprev_eq, hnv]
      · have hb9 : b = 9 := by ext; omega
        subst hb9
        have h10_t : tZ 10 = ((tZ 0).1 + 2 * shiftA, (tZ 0).2) := by
          rw [show (10 : ℤ) = 5 + 5 by norm_num, tZ_add_five, show (5 : ℤ) = 0 + 5 by norm_num, tZ_add_five]; ext <;> simp <;> ring
        have h10_X : XZ 10 = XZ 0 + 2 * lam := by
          rw [show (10 : ℤ) = 5 + 5 by norm_num, XZ_add_five, show (5 : ℤ) = 0 + 5 by norm_num, XZ_add_five]; ring
        have hA10 : AZ 10 (xLoZ 0 + 2 * lam, yLow - (tZ 0).2) = AZ 0 (xLoZ 0, yLow - (tZ 0).2) := by
          have := AZ_add_five_g0 5 (xLoZ 0 + lam, -(yLow - (tZ 0).2))
          have h0 := AZ_add_five_g0 0 (xLoZ 0, yLow - (tZ 0).2)
          rw [show (5 : ℤ) + 5 = 10 by norm_num, show xLoZ 0 + lam + lam = xLoZ 0 + 2 * lam by ring, neg_neg] at this
          rw [show (0 : ℤ) + 5 = 5 by norm_num] at h0
          exact this.trans h0
        rw [show ((9 : Fin 10).val : ℤ) + 1 = 10 by norm_num, show next10 9 = 0 by decide, h10_t, h10_X]
        dsimp only [segA]
        rw [show XZ 0 + 2 * lam + (yLow - (tZ 0).2) * kSlopeTen 9 = xLoZ 0 + 2 * lam by dsimp [xLoZ, prev10]; ring]
        exact hA10.symm
    rw [hseg_eq]
    have hpt : sub2 (qx, yLow) (tZ ((b.val : ℤ) + 1)) =
        (XZ ((b.val : ℤ) + 1) + (yLow - (tZ ((b.val : ℤ) + 1)).2) * kSlopeTen b, yLow - (tZ ((b.val : ℤ) + 1)).2) :=
      Prod.ext (by dsimp [sub2]; exact hxz_step) rfl
    rw [hpt] at ha
    rw [ha]; unfold creasePt; simp [profX_one, add2, smul2, wiTen]
  rw [h1, h2]

/-! ### `bendS` and `bendSide` affine matching with left/right flat pieces -/

lemma bendS_eq_flat (b : Fin 10) (xy : ℝ × ℝ) :
    bendS b xy = (dot2 (sub2 xy (segB b)) (tanZ b.val)) / kSlopeTen b := by
  have hb0 := bendPt_zero b
  have h1 : dot2 (sub2 (segB b) (VZ ((b.val : ℤ) + 1))) (tanZ b.val) = tau0Z b := by
    rw [← hb0]; unfold bendPt; rw [profX_zero, mul_zero, zero_mul]
    have ht := tanZ_unit b.val; have hn : dot2 (nuZ b.val) (tanZ b.val) = 0 := by rw [dot2_comm]; exact dot2_tanZ_nuZ b.val
    dsimp [dot2, sub2, add2, smul2] at ht hn ⊢; linear_combination tau0Z b * ht
  unfold bendS
  have : dot2 (sub2 xy (VZ ((b.val : ℤ) + 1))) (tanZ b.val) - tau0Z b = dot2 (sub2 xy (segB b)) (tanZ b.val) := by
    rw [← h1]; dsimp [dot2, sub2]; ring
  rw [this]

lemma bendS_sub_wi_eq_next (b : Fin 10) (xy : ℝ × ℝ) :
    bendS b xy - wiTen b = (dot2 (sub2 xy (segA (next10 b))) (tanZ b.val)) / kSlopeTen b := by
  have hb1 := bendPt_one_eq_segA_next b
  have h1 : dot2 (sub2 (segA (next10 b)) (VZ ((b.val : ℤ) + 1))) (tanZ b.val) = tau0Z b + kSlopeTen b * wiTen b := by
    rw [← hb1]; unfold bendPt; rw [profX_one, mul_zero, one_mul]
    have ht := tanZ_unit b.val
    dsimp [dot2, sub2, add2, smul2] at ht ⊢; linear_combination (tau0Z b + kSlopeTen b * wiTen b) * ht
  have hk := kSlopeTen_ne_zero b
  unfold bendS; field_simp [hk]
  have hsub : dot2 (sub2 xy (VZ ((b.val : ℤ) + 1))) (tanZ b.val) - (tau0Z b + kSlopeTen b * wiTen b) =
      dot2 (sub2 xy (segA (next10 b))) (tanZ b.val) := by
    rw [← h1]; dsimp [dot2, sub2]; ring
  linarith

lemma bendS_bendPt (b : Fin 10) (u : ℝ) : bendS b (bendPt b u) = u * wiTen b := by
  have ht := tanZ_unit b.val
  have hnt : dot2 (nuZ b.val) (tanZ b.val) = 0 := by rw [dot2_comm]; exact dot2_tanZ_nuZ b.val
  have hk := kSlopeTen_ne_zero b
  unfold bendS bendPt
  have hdot : dot2 (sub2 (add2 (VZ ((b.val : ℤ) + 1)) (add2 (smul2 (tau0Z b + kSlopeTen b * (u * wiTen b)) (tanZ b.val))
      (smul2 (wiTen b * profX u) (nuZ b.val)))) (VZ ((b.val : ℤ) + 1))) (tanZ b.val) =
      tau0Z b + kSlopeTen b * (u * wiTen b) := by
    dsimp [dot2, sub2, add2, smul2] at ht hnt ⊢
    linear_combination (tau0Z b + kSlopeTen b * (u * wiTen b)) * ht + (wiTen b * profX u) * hnt
  rw [hdot]; field_simp [hk]; ring

lemma bendCurveZ_bendPt (b : Fin 10) (u : ℝ) :
    bendCurveZ b (bendPt b u) = bendZPt b u := by
  unfold bendCurveZ bendZPt; rw [bendS_bendPt]
  change hScale * ↑(zTen b) + epsTen b * wiTen b * profY (u * wiTen b / wiTen b) = _
  have hwne : wiTen b ≠ 0 := (wiArr_pos (mod5 b.val)).ne'
  rw [mul_div_cancel_right₀ _ hwne]

lemma bendCurveZ_of_le_zero (b : Fin 10) {xy : ℝ × ℝ} (hs : bendS b xy ≤ 0) :
    bendCurveZ b xy = hScale * (zTen b : ℝ) := by
  unfold bendCurveZ
  have hdiv : bendS b xy / wiTen b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs (wiArr_pos (mod5 b.val)).le
  rw [profY_of_nonpos hdiv, mul_zero, add_zero]

lemma bendCurveZ_of_wi_le (b : Fin 10) {xy : ℝ × ℝ} (hs : wiTen b ≤ bendS b xy) :
    bendCurveZ b xy = hScale * (zTen (next10 b) : ℝ) := by
  have hwi : 0 < wiTen b := wiArr_pos (mod5 b.val)
  unfold bendCurveZ
  rw [profY_of_one_le ((one_le_div hwi).mpr hs)]
  have hst := hScale_step b.val
  have heq : zZ ((b.val : ℤ) + 1) = zTen (next10 b) := by
    by_cases h9 : b.val < 9
    · have : ((next10 b).val : ℤ) = (b.val : ℤ) + 1 := by
        dsimp [next10]; exact_mod_cast Nat.mod_eq_of_lt (show b.val + 1 < 10 by omega)
      simp [zTen, this]
    · have hb9 : b = 9 := by ext; omega
      subst hb9; simp [zTen, next10, zZ, mod5]
  rw [heq] at hst; exact hst

def bendCoeffL (b : Fin 10) : ℝ :=
  dot2 (add2 (nuZ b.val) (smul2 (-1 / kSlopeTen b) (tanZ b.val))) (nTen b)

def bendCoeffR (b : Fin 10) : ℝ :=
  dot2 (add2 (nuZ b.val) (smul2 (1 / kSlopeTen b) (tanZ b.val))) (nTen (next10 b))

lemma bendCoeff_signs (b : Fin 10) :
    (if bendSgnL b then 0 < bendCoeffL b else bendCoeffL b < 0) ∧
    (if bendSgnL b then bendCoeffR b < 0 else 0 < bendCoeffR b) := by
  have h1 : dot2 (dZ b.val) (dZ b.val) = 1 := dArr_unit (mod5 b.val)
  have h2 := dot2_nZ_nZ b.val; have h3 := dot2_dZ_nZ b.val
  have hu := hatNuZ_unit b.val; have hks := kSlopeTen_eq_hatNuZ b
  have hn1 := hatNuZ_pos_fst b.val
  have hb0 : (hatNuZ b.val).2 ≠ 0 := fun h => by rw [h] at hks; simp at hks; exact kSlopeTen_ne_zero b hks.symm
  have hL : bendCoeffL b = 1 / (hatNuZ b.val).2 := by
    have hdn : dot2 (nuZ b.val) (nZ b.val) = (hatNuZ b.val).2 := by
      unfold nuZ; dsimp [dot2, add2, smul2] at h2 h3 ⊢; linear_combination (hatNuZ b.val).1 * h3 + (hatNuZ b.val).2 * h2
    have htn : dot2 (tanZ b.val) (nZ b.val) = (hatNuZ b.val).1 := by
      unfold tanZ; dsimp [dot2, add2, smul2] at h2 h3 ⊢; linear_combination -(hatNuZ b.val).2 * h3 + (hatNuZ b.val).1 * h2
    have hlin : bendCoeffL b = dot2 (nuZ b.val) (nZ b.val) + (-1 / kSlopeTen b) * dot2 (tanZ b.val) (nZ b.val) := by
      unfold bendCoeffL nTen; dsimp [dot2, add2, smul2]; ring
    rw [hlin, hdn, htn, ← hks]; dsimp [dot2] at hu; field_simp [hn1.ne', hb0]; linarith
  have hcr := crease_dot_rels b
  have hR : bendCoeffR b = -1 / (hatNuZ b.val).2 := by
    unfold bendCoeffR nTen
    have : dot2 (add2 (nuZ b.val) (smul2 (1 / kSlopeTen b) (tanZ b.val))) (nZ (next10 b).val) =
        dot2 (nZ (next10 b).val) (nuZ b.val) + (1 / kSlopeTen b) * dot2 (nZ (next10 b).val) (tanZ b.val) := by
      dsimp [dot2, add2, smul2]; ring
    rw [this, hcr.2.2.1, hcr.2.2.2, ← hks]
    dsimp [dot2] at hu; field_simp [hn1.ne', hb0]; linarith
  have hB := hatNuZ_bounds b
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by fin_cases b <;> simp
  have hsg : if bendSgnL b then 0 < (hatNuZ b.val).2 else (hatNuZ b.val).2 < 0 := by
    rcases hb_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (change (if bendSgnL _ then 0 < (hatNuZ (_ : ℤ)).2 else (hatNuZ (_ : ℤ)).2 < 0);
       simp only [show (0 : Fin 10).val = 0 from rfl, show (1 : Fin 10).val = 1 from rfl, show (2 : Fin 10).val = 2 from rfl,
         show (3 : Fin 10).val = 3 from rfl, show (4 : Fin 10).val = 4 from rfl, show (5 : Fin 10).val = 5 from rfl,
         show (6 : Fin 10).val = 6 from rfl, show (7 : Fin 10).val = 7 from rfl, show (8 : Fin 10).val = 8 from rfl,
         show (9 : Fin 10).val = 9 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
         bendSgnL, ↓reduceIte, Bool.false_eq_true, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hnLo, hnHi] at hB ⊢;
       norm_num at hB ⊢; rcases hB with ⟨_, _, hB3, hB4⟩; linarith)
  rw [hL, hR]
  cases hb : bendSgnL b <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hsg ⊢
  · exact ⟨div_neg_of_pos_of_neg one_pos hsg, div_pos_of_neg_of_neg (by norm_num) hsg⟩
  · exact ⟨div_pos one_pos hsg, div_neg_of_neg_of_pos (by norm_num) hsg⟩

lemma bendSide_of_s_le_zero (b : Fin 10) {xy : ℝ × ℝ} (hs : bendS b xy ≤ 0) :
    bendSide b xy = bendCoeffL b * flatSide b xy := by
  have hwi : 0 < wiTen b := wiArr_pos (mod5 b.val)
  have hk := kSlopeTen_ne_zero b
  have hpx : wiTen b * profX (bendS b xy / wiTen b) = bendS b xy := by
    rw [profX_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hwi.le), mul_div_cancel₀ _ hwi.ne']
  have hb0 := bendPt_zero b
  have h0 : dot2 (sub2 (segB b) (VZ ((b.val : ℤ) + 1))) (nuZ b.val) = 0 := by
    rw [← hb0]; unfold bendPt; rw [profX_zero, mul_zero]
    have ht := dot2_tanZ_nuZ b.val
    dsimp [dot2, sub2, add2, smul2] at ht ⊢; linear_combination tau0Z b * ht
  unfold bendSide; rw [hpx, bendS_eq_flat]
  have hxy_sub : dot2 (sub2 xy (VZ ((b.val : ℤ) + 1))) (nuZ b.val) = dot2 (sub2 xy (segB b)) (nuZ b.val) := by
    have : dot2 (sub2 xy (VZ ((b.val : ℤ) + 1))) (nuZ b.val) - dot2 (sub2 xy (segB b)) (nuZ b.val) =
        dot2 (sub2 (segB b) (VZ ((b.val : ℤ) + 1))) (nuZ b.val) := by dsimp [dot2, sub2]; ring
    linarith [h0]
  rw [hxy_sub]
  have hdecomp := orthonormal_decomp b xy
  have hperp : dot2 (add2 (nuZ b.val) (smul2 (-1 / kSlopeTen b) (tanZ b.val))) (dTen b) = 0 := by
    have h1 : dot2 (dZ b.val) (dZ b.val) = 1 := dArr_unit (mod5 b.val)
    have h3 := dot2_dZ_nZ b.val; have hn1 := hatNuZ_pos_fst b.val; have hks := kSlopeTen_eq_hatNuZ b
    have hb0 : (hatNuZ b.val).2 ≠ 0 := fun h => by rw [h] at hks; simp at hks; exact kSlopeTen_ne_zero b hks.symm
    have hd_nu : dot2 (nuZ b.val) (dZ b.val) = (hatNuZ b.val).1 := by
      unfold nuZ; dsimp [dot2, add2, smul2] at h1 h3 ⊢; linear_combination (hatNuZ b.val).1 * h1 + (hatNuZ b.val).2 * h3
    have hd_ta : dot2 (tanZ b.val) (dZ b.val) = -(hatNuZ b.val).2 := by
      unfold tanZ; dsimp [dot2, add2, smul2] at h1 h3 ⊢; linear_combination -(hatNuZ b.val).2 * h1 + (hatNuZ b.val).1 * h3
    have hlin : dot2 (add2 (nuZ b.val) (smul2 (-1 / kSlopeTen b) (tanZ b.val))) (dTen b) =
        dot2 (nuZ b.val) (dZ b.val) + (-1 / kSlopeTen b) * dot2 (tanZ b.val) (dZ b.val) := by
      dsimp [dTen, dot2, add2, smul2]; ring
    rw [hlin, hd_nu, hd_ta, ← hks]; field_simp [hn1.ne', hb0]; ring
  have hlhs : dot2 (sub2 xy (segB b)) (nuZ b.val) - dot2 (sub2 xy (segB b)) (tanZ b.val) / kSlopeTen b =
      dot2 (sub2 xy (segB b)) (add2 (nuZ b.val) (smul2 (-1 / kSlopeTen b) (tanZ b.val))) := by
    dsimp [dot2, add2, smul2]; field_simp [hk]; ring
  rw [hlhs]
  have hv : sub2 xy (segB b) = add2 (smul2 (dot2 (sub2 xy (segB b)) (dTen b)) (dTen b)) (smul2 (flatSide b xy) (nTen b)) := by
    have hsb := segB_eq_add_len b
    have hlen_eq : dot2 (sub2 xy (segB b)) (dTen b) = dot2 (sub2 xy (segA b)) (dTen b) - segLen b := by
      rw [hsb]; have := dot2_dTen_unit b
      dsimp [flatSegPt, dot2, sub2, add2, smul2] at this ⊢; linear_combination -segLen b * this
    ext
    · have := congrArg Prod.fst hdecomp; rw [hlen_eq, hsb]; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
    · have := congrArg Prod.snd hdecomp; rw [hlen_eq, hsb]; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
  set α := dot2 (sub2 xy (segB b)) (dTen b)
  rw [hv]
  unfold bendCoeffL
  have hlin : dot2 (add2 (smul2 α (dTen b)) (smul2 (flatSide b xy) (nTen b))) (add2 (nuZ b.val) (smul2 (-1 / kSlopeTen b) (tanZ b.val))) =
      α * dot2 (add2 (nuZ b.val) (smul2 (-1 / kSlopeTen b) (tanZ b.val))) (dTen b) +
      flatSide b xy * dot2 (add2 (nuZ b.val) (smul2 (-1 / kSlopeTen b) (tanZ b.val))) (nTen b) := by
    dsimp [dot2, add2, smul2]; ring
  rw [hlin, hperp, mul_zero, zero_add, mul_comm]

lemma bendSide_of_wi_le (b : Fin 10) {xy : ℝ × ℝ} (hs : wiTen b ≤ bendS b xy) :
    bendSide b xy = bendCoeffR b * flatSide (next10 b) xy := by
  have hwi : 0 < wiTen b := wiArr_pos (mod5 b.val)
  have hk := kSlopeTen_ne_zero b
  have hpx : wiTen b * profX (bendS b xy / wiTen b) = wiTen b - bendS b xy := by
    rw [profX_of_one_le ((one_le_div hwi).mpr hs), mul_sub, mul_one, mul_div_cancel₀ _ hwi.ne']
  have hb1 := bendPt_one_eq_segA_next b
  have h0 : dot2 (sub2 (segA (next10 b)) (VZ ((b.val : ℤ) + 1))) (nuZ b.val) = 0 := by
    rw [← hb1]; unfold bendPt; rw [profX_one, mul_zero]
    have ht := dot2_tanZ_nuZ b.val
    dsimp [dot2, sub2, add2, smul2] at ht ⊢; linear_combination (tau0Z b + kSlopeTen b * (1 * wiTen b)) * ht
  unfold bendSide; rw [hpx]
  have hstep : dot2 (sub2 xy (VZ ((b.val : ℤ) + 1))) (nuZ b.val) = dot2 (sub2 xy (segA (next10 b))) (nuZ b.val) := by
    have : dot2 (sub2 xy (VZ ((b.val : ℤ) + 1))) (nuZ b.val) - dot2 (sub2 xy (segA (next10 b))) (nuZ b.val) =
        dot2 (sub2 (segA (next10 b)) (VZ ((b.val : ℤ) + 1))) (nuZ b.val) := by dsimp [dot2, sub2]; ring
    linarith
  rw [hstep]
  have hrw : dot2 (sub2 xy (segA (next10 b))) (nuZ b.val) - (wiTen b - bendS b xy) =
      dot2 (sub2 xy (segA (next10 b))) (nuZ b.val) + (bendS b xy - wiTen b) := by ring
  rw [hrw, bendS_sub_wi_eq_next]
  have hperp : dot2 (add2 (nuZ b.val) (smul2 (1 / kSlopeTen b) (tanZ b.val))) (dTen (next10 b)) = 0 := by
    have hcr := crease_dot_rels b
    have hn1 := hatNuZ_pos_fst b.val; have hks := kSlopeTen_eq_hatNuZ b
    have hb0 : (hatNuZ b.val).2 ≠ 0 := fun h => by rw [h] at hks; simp at hks; exact kSlopeTen_ne_zero b hks.symm
    have : dot2 (add2 (nuZ b.val) (smul2 (1 / kSlopeTen b) (tanZ b.val))) (dZ (next10 b).val) =
        dot2 (dZ (next10 b).val) (nuZ b.val) + (1 / kSlopeTen b) * dot2 (dZ (next10 b).val) (tanZ b.val) := by
      dsimp [dot2, add2, smul2]; ring
    change dot2 (add2 (nuZ b.val) (smul2 (1 / kSlopeTen b) (tanZ b.val))) (dZ (next10 b).val) = 0
    rw [this, hcr.1, hcr.2.1, ← hks]; field_simp [hn1.ne', hb0]; ring
  have hlhs : dot2 (sub2 xy (segA (next10 b))) (nuZ b.val) + dot2 (sub2 xy (segA (next10 b))) (tanZ b.val) / kSlopeTen b =
      dot2 (sub2 xy (segA (next10 b))) (add2 (nuZ b.val) (smul2 (1 / kSlopeTen b) (tanZ b.val))) := by
    dsimp [dot2, add2, smul2]; field_simp [hk]; ring
  rw [hlhs]
  have hv := orthonormal_decomp (next10 b) xy
  have hv' : sub2 xy (segA (next10 b)) = add2 (smul2 (dot2 (sub2 xy (segA (next10 b))) (dTen (next10 b))) (dTen (next10 b)))
      (smul2 (flatSide (next10 b) xy) (nTen (next10 b))) := by
    ext
    · have := congrArg Prod.fst hv; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
    · have := congrArg Prod.snd hv; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
  set α := dot2 (sub2 xy (segA (next10 b))) (dTen (next10 b))
  rw [hv']
  unfold bendCoeffR
  have hlin : dot2 (add2 (smul2 α (dTen (next10 b))) (smul2 (flatSide (next10 b) xy) (nTen (next10 b)))) (add2 (nuZ b.val) (smul2 (1 / kSlopeTen b) (tanZ b.val))) =
      α * dot2 (add2 (nuZ b.val) (smul2 (1 / kSlopeTen b) (tanZ b.val))) (dTen (next10 b)) +
      flatSide (next10 b) xy * dot2 (add2 (nuZ b.val) (smul2 (1 / kSlopeTen b) (tanZ b.val))) (nTen (next10 b)) := by
    dsimp [dot2, add2, smul2]; ring
  rw [hlin, hperp, mul_zero, zero_add, mul_comm]

lemma bendS_ds_pos (b : Fin 10) :
    (1 / 2 : ℝ) < dot2 (dTen b) (tanZ b.val) / kSlopeTen b ∧
    (1 / 2 : ℝ) < dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b ∧
    |dot2 (nTen b) (tanZ b.val) / kSlopeTen b| < 10 ∧
    |dot2 (nTen (next10 b)) (tanZ b.val) / kSlopeTen b| < 10 ∧
    wF * |dot2 (nTen b) (tanZ b.val) / kSlopeTen b| < (19 / 100000 : ℝ) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) ∧
    wF * |dot2 (nTen (next10 b)) (tanZ b.val) / kSlopeTen b| < (19 / 100000 : ℝ) * (dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b) := by
  have h1 : dot2 (dZ b.val) (dZ b.val) = 1 := dArr_unit (mod5 b.val)
  have h2 := dot2_nZ_nZ b.val; have h3 := dot2_dZ_nZ b.val
  have hu := hatNuZ_unit b.val; have hks := kSlopeTen_eq_hatNuZ b; have hn1 := hatNuZ_pos_fst b.val
  have hb0 : (hatNuZ b.val).2 ≠ 0 := fun h => by rw [h] at hks; simp at hks; exact kSlopeTen_ne_zero b hks.symm
  have hcr := crease_dot_rels b
  have hd_t : dot2 (dZ b.val) (tanZ b.val) = -(hatNuZ b.val).2 := by
    unfold tanZ; dsimp [dot2, add2, smul2] at h1 h3 ⊢; linear_combination -(hatNuZ b.val).2 * h1 + (hatNuZ b.val).1 * h3
  have hn_t : dot2 (nZ b.val) (tanZ b.val) = (hatNuZ b.val).1 := by
    unfold tanZ; dsimp [dot2, add2, smul2] at h2 h3 ⊢; linear_combination -(hatNuZ b.val).2 * h3 + (hatNuZ b.val).1 * h2
  have hdt1 : dot2 (dTen b) (tanZ b.val) / kSlopeTen b = (hatNuZ b.val).1 := by
    change dot2 (dZ b.val) (tanZ b.val) / kSlopeTen b = _; rw [hd_t, ← hks]; field_simp [hn1.ne', hb0]
  have hdt2 : dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b = (hatNuZ b.val).1 := by
    change dot2 (dZ (next10 b).val) (tanZ b.val) / kSlopeTen b = _; rw [hcr.2.1, ← hks]; field_simp [hn1.ne', hb0]
  have hnt1 : dot2 (nTen b) (tanZ b.val) / kSlopeTen b = -((hatNuZ b.val).1 ^ 2) / (hatNuZ b.val).2 := by
    change dot2 (nZ b.val) (tanZ b.val) / kSlopeTen b = _; rw [hn_t, ← hks]; field_simp [hn1.ne', hb0]
  have hnt2 : dot2 (nTen (next10 b)) (tanZ b.val) / kSlopeTen b = -((hatNuZ b.val).1 ^ 2) / (hatNuZ b.val).2 := by
    change dot2 (nZ (next10 b).val) (tanZ b.val) / kSlopeTen b = _; rw [hcr.2.2.2, ← hks]; field_simp [hn1.ne', hb0]
  have hB := hatNuZ_bounds b
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by fin_cases b <;> simp
  have h1' : (1 / 2 : ℝ) < (hatNuZ b.val).1 := by
    rcases hb_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp only [show (0 : Fin 10).val = 0 from rfl, show (1 : Fin 10).val = 1 from rfl, show (2 : Fin 10).val = 2 from rfl,
         show (3 : Fin 10).val = 3 from rfl, show (4 : Fin 10).val = 4 from rfl, show (5 : Fin 10).val = 5 from rfl,
         show (6 : Fin 10).val = 6 from rfl, show (7 : Fin 10).val = 7 from rfl, show (8 : Fin 10).val = 8 from rfl,
         show (9 : Fin 10).val = 9 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
         hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hnLo, hnHi] at hB ⊢; norm_num at hB ⊢; rcases hB with ⟨hB1, _, _⟩; linarith)
  have h3' : |((hatNuZ b.val).1 ^ 2) / (hatNuZ b.val).2| < 10 := by
    have hsq : (hatNuZ b.val).1 ^ 2 < 1 := by dsimp [dot2] at hu; nlinarith [mul_self_pos.mpr hb0]
    have habs : (1 / 10 : ℝ) < |(hatNuZ b.val).2| := by
      rcases hb_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (simp only [show (0 : Fin 10).val = 0 from rfl, show (1 : Fin 10).val = 1 from rfl, show (2 : Fin 10).val = 2 from rfl,
           show (3 : Fin 10).val = 3 from rfl, show (4 : Fin 10).val = 4 from rfl, show (5 : Fin 10).val = 5 from rfl,
           show (6 : Fin 10).val = 6 from rfl, show (7 : Fin 10).val = 7 from rfl, show (8 : Fin 10).val = 8 from rfl,
           show (9 : Fin 10).val = 9 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
           hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hnLo, hnHi] at hB ⊢;
         norm_num at hB ⊢; rcases hB with ⟨_, _, hB3, hB4⟩; rw [lt_abs]; first | left; linarith | right; linarith)
    rw [abs_div, abs_of_nonneg (sq_nonneg _), div_lt_iff₀ (by linarith)]
    linarith
  have h5' : wF * |((hatNuZ b.val).1 ^ 2) / (hatNuZ b.val).2| < (19 / 100000 : ℝ) * (hatNuZ b.val).1 := by
    have hp1 : 0 < (hatNuZ b.val).1 := hn1
    rw [abs_div, abs_of_nonneg (sq_nonneg _)]
    have habs_pos : 0 < |(hatNuZ b.val).2| := abs_pos.mpr hb0
    rw [show wF * ((hatNuZ b.val).1 ^ 2 / |(hatNuZ b.val).2|) = (hatNuZ b.val).1 * (wF * (hatNuZ b.val).1 / |(hatNuZ b.val).2|) by ring]
    rw [show (19 / 100000 : ℝ) * (hatNuZ b.val).1 = (hatNuZ b.val).1 * (19 / 100000) by ring]
    refine mul_lt_mul_of_pos_left ?_ hp1
    rw [div_lt_iff₀ habs_pos]
    rcases hb_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp only [show (0 : Fin 10).val = 0 from rfl, show (1 : Fin 10).val = 1 from rfl, show (2 : Fin 10).val = 2 from rfl,
         show (3 : Fin 10).val = 3 from rfl, show (4 : Fin 10).val = 4 from rfl, show (5 : Fin 10).val = 5 from rfl,
         show (6 : Fin 10).val = 6 from rfl, show (7 : Fin 10).val = 7 from rfl, show (8 : Fin 10).val = 8 from rfl,
         show (9 : Fin 10).val = 9 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
         hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hnLo, hnHi] at hB ⊢;
       norm_num [wF] at hB ⊢; rcases hB with ⟨_, hB2, hB3, hB4⟩;
       first
       | (rw [abs_of_pos (by linarith)]; linarith)
       | (rw [abs_of_neg (by linarith)]; linarith))
  exact ⟨by rwa [hdt1], by rwa [hdt2],
    by rw [hnt1, abs_div, abs_neg, ← abs_div]; exact h3',
    by rw [hnt2, abs_div, abs_neg, ← abs_div]; exact h3',
    by rw [hdt1, hnt1, abs_div, abs_neg, ← abs_div]; exact h5',
    by rw [hdt2, hnt2, abs_div, abs_neg, ← abs_div]; exact h5'⟩

lemma bendS_on_left_flat_lt (b : Fin 10) {xy : ℝ × ℝ}
    (ht : dot2 (sub2 xy (segA b)) (dTen b) < segLen b - 19 / 100000) (he : |flatSide b xy| < wF) :
    bendS b xy < 0 := by
  have hv := orthonormal_decomp b xy
  have hds := bendS_ds_pos b
  rw [bendS_eq_flat]
  have hsub : sub2 xy (segB b) = add2 (smul2 (dot2 (sub2 xy (segA b)) (dTen b) - segLen b) (dTen b))
      (smul2 (flatSide b xy) (nTen b)) := by
    rw [segB_eq_add_len]; ext
    · have := congrArg Prod.fst hv; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
    · have := congrArg Prod.snd hv; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
  rw [hsub]
  have hlin : dot2 (add2 (smul2 (dot2 (sub2 xy (segA b)) (dTen b) - segLen b) (dTen b)) (smul2 (flatSide b xy) (nTen b))) (tanZ b.val) / kSlopeTen b =
      (dot2 (sub2 xy (segA b)) (dTen b) - segLen b) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) +
      flatSide b xy * (dot2 (nTen b) (tanZ b.val) / kSlopeTen b) := by
    dsimp [dot2, add2, smul2]; ring
  rw [hlin]
  have h1 : (dot2 (sub2 xy (segA b)) (dTen b) - segLen b) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) < -(19 / 100000 : ℝ) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) := by
    nlinarith [hds.1]
  have h2 : flatSide b xy * (dot2 (nTen b) (tanZ b.val) / kSlopeTen b) ≤ wF * |dot2 (nTen b) (tanZ b.val) / kSlopeTen b| := by
    have hmul : |flatSide b xy| * |dot2 (nTen b) (tanZ b.val) / kSlopeTen b| ≤ wF * |dot2 (nTen b) (tanZ b.val) / kSlopeTen b| :=
      mul_le_mul_of_nonneg_right he.le (abs_nonneg _)
    exact (le_abs_self _).trans (by rw [abs_mul]; exact hmul)
  linarith [hds.2.2.2.2.1]

lemma bendS_on_right_flat_gt (b : Fin 10) {xy : ℝ × ℝ}
    (ht : tIn < dot2 (sub2 xy (segA (next10 b))) (dTen (next10 b))) (he : |flatSide (next10 b) xy| < wF) :
    wiTen b < bendS b xy := by
  have hv := orthonormal_decomp (next10 b) xy
  have hds := bendS_ds_pos b
  suffices h : 0 < bendS b xy - wiTen b by linarith
  rw [bendS_sub_wi_eq_next]
  have hsub : sub2 xy (segA (next10 b)) = add2 (smul2 (dot2 (sub2 xy (segA (next10 b))) (dTen (next10 b))) (dTen (next10 b)))
      (smul2 (flatSide (next10 b) xy) (nTen (next10 b))) := by
    ext
    · have := congrArg Prod.fst hv; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
    · have := congrArg Prod.snd hv; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
  rw [hsub]
  have hlin : dot2 (add2 (smul2 (dot2 (sub2 xy (segA (next10 b))) (dTen (next10 b))) (dTen (next10 b))) (smul2 (flatSide (next10 b) xy) (nTen (next10 b)))) (tanZ b.val) / kSlopeTen b =
      dot2 (sub2 xy (segA (next10 b))) (dTen (next10 b)) * (dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b) +
      flatSide (next10 b) xy * (dot2 (nTen (next10 b)) (tanZ b.val) / kSlopeTen b) := by
    dsimp [dot2, add2, smul2]; ring
  rw [hlin]
  have h1 : (19 / 100000 : ℝ) * (dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b) < dot2 (sub2 xy (segA (next10 b))) (dTen (next10 b)) * (dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b) := by
    have htin : (19 / 100000 : ℝ) < tIn := by norm_num [tIn]
    nlinarith [hds.2.1]
  have h2 : -wF * |dot2 (nTen (next10 b)) (tanZ b.val) / kSlopeTen b| ≤ flatSide (next10 b) xy * (dot2 (nTen (next10 b)) (tanZ b.val) / kSlopeTen b) := by
    have hmul : |flatSide (next10 b) xy| * |dot2 (nTen (next10 b)) (tanZ b.val) / kSlopeTen b| ≤ wF * |dot2 (nTen (next10 b)) (tanZ b.val) / kSlopeTen b| :=
      mul_le_mul_of_nonneg_right he.le (abs_nonneg _)
    have := neg_abs_le (flatSide (next10 b) xy * (dot2 (nTen (next10 b)) (tanZ b.val) / kSlopeTen b))
    rw [abs_mul] at this; linarith
  linarith [hds.2.2.2.2.2]

/-! ### Pairwise chart disjointness and `chartU_cover` -/

lemma subPiece_bendLeft (b : Fin 10) : subPiece (bendLeftSub b) = b := by fin_cases b <;> decide
lemma subPiece_bendRight (b : Fin 10) : subPiece (bendRightSub b) = next10 b := by fin_cases b <;> decide
lemma subCol_bendLeft (b : Fin 10) : subCol (bendLeftSub b) = bendCol b := by fin_cases b <;> decide
lemma subCol_bendRight (b : Fin 10) : subCol (bendRightSub b) = bendCol b := by fin_cases b <;> decide
lemma subCol_crossOv (m : Fin 5) : subCol (crossOvA m) = crossOvCol m ∧ subCol (crossOvB m) = crossOvCol m := by fin_cases m <;> decide
lemma subCol_crossUn (m : Fin 5) : subCol (crossUnA m) = crossUnBefore m ∧ subCol (crossUnB m) = crossUnAfter m := by fin_cases m <;> decide
lemma subPiece_cross (m : Fin 5) :
    subPiece (crossOvA m) = crossOv m ∧ subPiece (crossOvB m) = crossOv m ∧
    subPiece (crossUnA m) = crossUn m ∧ subPiece (crossUnB m) = crossUn m := by fin_cases m <;> decide
lemma cross_z_lt (m : Fin 5) : zTen (crossUn m) < zTen (crossOv m) := by
  have hm0 : mod5 0 = 0 := by decide
  have hm1 : mod5 1 = 1 := by decide
  have hm2 : mod5 2 = 2 := by decide
  have hm3 : mod5 3 = 3 := by decide
  have hm4 : mod5 4 = 4 := by decide
  have hm5 : mod5 5 = 0 := by decide
  have hm6 : mod5 6 = 1 := by decide
  have hm7 : mod5 7 = 2 := by decide
  have hm8 : mod5 8 = 3 := by decide
  have hm9 : mod5 9 = 4 := by decide
  fin_cases m <;> norm_num [crossUn, crossOv, zTen, zZ, zArr, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]

lemma disk_disjoint_open (k₁ k₂ : Fin 15) (hne : k₁ ≠ k₂) {xy : ℝ × ℝ}
    (h1 : dot2 (sub2 xy (allDiskCtr k₁)) (sub2 xy (allDiskCtr k₁)) < rB ^ 2)
    (h2 : dot2 (sub2 xy (allDiskCtr k₂)) (sub2 xy (allDiskCtr k₂)) < rB ^ 2) : False := by
  have hd := disk_disjoint_data k₁ k₂ hne
  have h1' : dot2 (sub2 (allDiskCtr k₁) xy) (sub2 (allDiskCtr k₁) xy) < rB ^ 2 := by
    convert h1 using 1; dsimp [dot2, sub2]; ring
  have hsum := dot2_sub_triangle (allDiskCtr k₁) xy (allDiskCtr k₂) (by norm_num [rB]) (by norm_num [rB]) h1' h2.le
  have hpos : 0 ≤ rB + rB := by norm_num [rB]
  nlinarith

lemma flat_chart_avoids_disk (s : Fin 20) (k : Fin 15)
    (hnl : (if subLab0 s < 10 then subLab0 s else if subLab0 s < 15 then subLab0 s else subLab0 s - 5) ≠ k.val)
    (hnr : (if subLab1 s < 10 then subLab1 s else if subLab1 s < 15 then subLab1 s else subLab1 s - 5) ≠ k.val)
    {q : K0C} (hq : q ∈ chartU (.flat s))
    (hd : dot2 (sub2 (xy3 q.val) (allDiskCtr k)) (sub2 (xy3 q.val) (allDiskCtr k)) < rB ^ 2) : False := by
  rcases hq with ⟨ht0, ht1, he, _⟩
  set t := dot2 (sub2 (xy3 q.val) (segA (subPiece s))) (dTen (subPiece s))
  set e := flatSide (subPiece s) (xy3 q.val)
  set pq := add2 (add2 (segAQ (subPiece s)) (smul2 t (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))
  have happrox : dot2 (sub2 (xy3 q.val) pq) (sub2 (xy3 q.val) pq) < (1 / 1000000 : ℝ) ^ 2 := by
    have hv := orthonormal_decomp (subPiece s) (xy3 q.val)
    rw [hv]; exact flat_pt_approx_Q (subPiece s) t e
  have hlt : dot2 (sub2 pq (allDiskCtr k)) (sub2 pq (allDiskCtr k)) < (rB + 1 / 1000000) ^ 2 := by
    have : dot2 (sub2 pq (xy3 q.val)) (sub2 pq (xy3 q.val)) < (1 / 1000000 : ℝ) ^ 2 := by
      convert happrox using 1; dsimp [dot2, sub2]; ring
    exact dot2_sub_triangle pq (xy3 q.val) (allDiskCtr k) (by norm_num) (by norm_num [rB]) this hd.le |>.trans_eq (by dsimp [rB]; ring)
  by_cases hinc : if hk : k.val < 10 then (subPiece s).val = k.val ∨ (subPiece s).val = (k.val + 1) % 10
                  else subPiece s = crossOv ⟨k.val - 10, by omega⟩ ∨ subPiece s = crossUn ⟨k.val - 10, by omega⟩
  · have hgt := disk_avoids_same_piece_subseg k s hinc hnl hnr t ⟨ht0.le, ht1.le⟩ e he.le
    nlinarith [show (0 : ℝ) < rB by norm_num [rB]]
  · have hni : if hk : k.val < 10 then (subPiece s).val ≠ k.val ∧ (subPiece s).val ≠ (k.val + 1) % 10
               else subPiece s ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ subPiece s ≠ crossUn ⟨k.val - 10, by omega⟩ := by
      split_ifs at hinc ⊢ <;> tauto
    have htv := subT_valid s
    have hlenQ := (segA_approx_and_len.1 (subPiece s)).2.2.2.2
    have hclamp : ∃ t' ∈ Set.Icc (0 : ℝ) (segLenQ (subPiece s)), |t - t'| ≤ 1 / 1000000 := by
      refine ⟨min t (segLenQ (subPiece s)), ⟨le_min (by linarith [htv.1, show 0 < tIn by norm_num [tIn]]) (by fin_cases s <;> norm_num [subPiece, segLenQ]), min_le_right _ _⟩, ?_⟩
      rw [abs_le]; by_cases hle : t ≤ segLenQ (subPiece s)
      · rw [min_eq_left hle]; norm_num
      · rw [min_eq_right (le_of_not_ge hle)]; constructor <;> linarith [ht1, htv.2.2, show (0 : ℝ) < tIn by norm_num [tIn]]
    obtain ⟨t', ht', htd⟩ := hclamp
    set pq' := add2 (add2 (segAQ (subPiece s)) (smul2 t' (dTen (subPiece s)))) (smul2 e (nTen (subPiece s)))
    have hgt0 := disk_avoids_flat k (subPiece s) hni t' ht'
    -- Shift along normal e (|e| ≤ wF) and t - t' (|t-t'| ≤ 1e-6)
    have hdp : dot2 (sub2 pq pq') (sub2 pq pq') ≤ (1 / 1000000 : ℝ) ^ 2 := by
      have hd_u := dot2_dTen_unit (subPiece s)
      have : sub2 pq pq' = smul2 (t - t') (dTen (subPiece s)) := by ext <;> simp [pq, pq', sub2, add2, smul2] <;> ring
      rw [this]; have : dot2 (smul2 (t - t') (dTen (subPiece s))) (smul2 (t - t') (dTen (subPiece s))) = (t - t') ^ 2 := by
        dsimp [dot2, smul2] at hd_u ⊢; linear_combination (t - t') ^ 2 * hd_u
      rw [this]; rw [abs_le] at htd; nlinarith
    have hde : dot2 (sub2 pq' (add2 (segAQ (subPiece s)) (smul2 t' (dTen (subPiece s))))) (sub2 pq' (add2 (segAQ (subPiece s)) (smul2 t' (dTen (subPiece s))))) ≤ wF ^ 2 := by
      have hn_u := dot2_nTen_unit (subPiece s)
      have : sub2 pq' (add2 (segAQ (subPiece s)) (smul2 t' (dTen (subPiece s)))) = smul2 e (nTen (subPiece s)) := by
        ext <;> simp [pq', sub2, add2, smul2]
      rw [this]; have : dot2 (smul2 e (nTen (subPiece s))) (smul2 e (nTen (subPiece s))) = e ^ 2 := by
        dsimp [dot2, smul2] at hn_u ⊢; linear_combination e ^ 2 * hn_u
      rw [this]; rw [abs_lt] at he; nlinarith
    have h1 := dot2_sub_rev_gt (allDiskCtr k) pq' (add2 (segAQ (subPiece s)) (smul2 t' (dTen (subPiece s))))
      (R := rB + 5 / 100000) (δ := wF) (by norm_num [rB]) (by norm_num [wF]) (by norm_num [wF, rB])
      (by rw [dot2_sub_comm]; exact hgt0) hde
    have h2 := dot2_sub_rev_gt (allDiskCtr k) pq pq'
      (R := rB + 5 / 100000 - wF) (δ := 1 / 1000000) (by norm_num [wF, rB]) (by norm_num) (by norm_num [wF, rB])
      h1 hdp
    rw [dot2_sub_comm] at h2
    dsimp [rB, wF] at h2 hlt; nlinarith

lemma flat_bend_disjoint (s : Fin 20) (b : Fin 10)
    (h1 : s ≠ bendLeftSub b) (h2 : s ≠ bendRightSub b) {q : K0C}
    (hs : q ∈ chartU (.flat s)) (hb : q ∈ chartU (.bend b)) : False := by
  let k : Fin 15 := ⟨b.val, by omega⟩
  have hnl : (if subLab0 s < 10 then subLab0 s else if subLab0 s < 15 then subLab0 s else subLab0 s - 5) ≠ k.val := by
    revert h1 h2; fin_cases s <;> fin_cases b <;> decide
  have hnr : (if subLab1 s < 10 then subLab1 s else if subLab1 s < 15 then subLab1 s else subLab1 s - 5) ≠ k.val := by
    revert h1 h2; fin_cases s <;> fin_cases b <;> decide
  have hctr : allDiskCtr k = BCtr b := by simp [allDiskCtr, k, b.isLt]
  exact flat_chart_avoids_disk s k hnl hnr hs (by rw [hctr]; exact hb.1)

lemma flat_cross_disjoint (s : Fin 20) (m : Fin 5)
    (h1 : s ≠ crossOvA m) (h2 : s ≠ crossOvB m) (h3 : s ≠ crossUnA m) (h4 : s ≠ crossUnB m)
    {q : K0C} (hs : q ∈ chartU (.flat s))
    (hd : dot2 (sub2 (xy3 q.val) (XCtr m)) (sub2 (xy3 q.val) (XCtr m)) < rX ^ 2) : False := by
  let k : Fin 15 := ⟨m.val + 10, by omega⟩
  have hnl : (if subLab0 s < 10 then subLab0 s else if subLab0 s < 15 then subLab0 s else subLab0 s - 5) ≠ k.val := by
    revert h1 h2 h3 h4; fin_cases s <;> fin_cases m <;> decide
  have hnr : (if subLab1 s < 10 then subLab1 s else if subLab1 s < 15 then subLab1 s else subLab1 s - 5) ≠ k.val := by
    revert h1 h2 h3 h4; fin_cases s <;> fin_cases m <;> decide
  have hctr : allDiskCtr k = XCtr m := by simp [allDiskCtr, k]
  exact flat_chart_avoids_disk s k hnl hnr hs (by rw [hctr]; exact hd)

lemma cross_arm_flatSide_sign (m : Fin 5) (s : Fin 20) {q : K0C} (hq : q ∈ chartU (.flat s)) :
    (s = crossOvA m → flatSide (crossUn m) (xy3 q.val) < 0) ∧
    (s = crossOvB m → 0 < flatSide (crossUn m) (xy3 q.val)) ∧
    (s = crossUnA m → 0 < (if crossArmSgnUnA m then (1 : ℝ) else -1) * flatSide (crossOv m) (xy3 q.val)) ∧
    (s = crossUnB m → (if crossArmSgnUnA m then (1 : ℝ) else -1) * flatSide (crossOv m) (xy3 q.val) < 0) := by
  have hshift : ∀ (i j : Fin 10) (t e : ℝ),
      |dot2 (sub2 (add2 (flatSegPt i t) (smul2 e (nTen i))) (segA j)) (nTen j) -
       dot2 (sub2 (add2 (add2 (segAQ i) (smul2 t (dTen i))) (smul2 e (nTen i))) (segAQ j)) (nTen j)| < 1 / 100000 := by
    intro i j t e
    have heq : sub2 (add2 (flatSegPt i t) (smul2 e (nTen i))) (segA j) -
        sub2 (add2 (add2 (segAQ i) (smul2 t (dTen i))) (smul2 e (nTen i))) (segAQ j) =
        sub2 (segA i) (segAQ i) - sub2 (segA j) (segAQ j) := by
      ext <;> simp [flatSegPt, sub2, add2, smul2] <;> ring
    have ha := segA_approx_and_len.1 i; have hb := segA_approx_and_len.1 j
    have hn := dot2_nTen_unit j
    rcases ha with ⟨ha1, ha2, _, _, _⟩
    rcases hb with ⟨hb1, hb2, _, _, _⟩
    rw [abs_lt] at ha1 ha2 hb1 hb2 ⊢
    have hnb1 : |(nTen j).1| ≤ 1 := abs_le.mpr ⟨by dsimp [dot2] at hn; nlinarith [sq_nonneg (nTen j).2], by dsimp [dot2] at hn; nlinarith [sq_nonneg (nTen j).2]⟩
    have hnb2 : |(nTen j).2| ≤ 1 := abs_le.mpr ⟨by dsimp [dot2] at hn; nlinarith [sq_nonneg (nTen j).1], by dsimp [dot2] at hn; nlinarith [sq_nonneg (nTen j).1]⟩
    rw [abs_le] at hnb1 hnb2
    dsimp [dot2, sub2, flatSegPt, add2, smul2, epsSeg] at ha1 ha2 hb1 hb2 ⊢
    constructor <;> nlinarith
  have hcs := cross_arm_signs m
  rcases hq with ⟨ht0, ht1, he, _⟩
  set t := dot2 (sub2 (xy3 q.val) (segA (subPiece s))) (dTen (subPiece s))
  set e := flatSide (subPiece s) (xy3 q.val)
  have hv := orthonormal_decomp (subPiece s) (xy3 q.val)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hp := (subPiece_cross m).1
    have h1 := hcs.1 t ⟨ht0.le, ht1.le⟩ e he.le
    have h2 := hshift (crossOv m) (crossUn m) t e
    rw [abs_lt] at h2; unfold flatSide; rw [hv]
    change dot2 (sub2 (add2 (flatSegPt (subPiece (crossOvA m)) t) (smul2 e (nTen (subPiece (crossOvA m))))) (segA (crossUn m))) (nTen (crossUn m)) < 0
    rw [hp]; linarith [h1, h2.1, h2.2]
  · rintro rfl
    have hp := (subPiece_cross m).2.1
    have h1 := hcs.2.1 t ⟨ht0.le, ht1.le⟩ e he.le
    have h2 := hshift (crossOv m) (crossUn m) t e
    rw [abs_lt] at h2; unfold flatSide; rw [hv]
    change 0 < dot2 (sub2 (add2 (flatSegPt (subPiece (crossOvB m)) t) (smul2 e (nTen (subPiece (crossOvB m))))) (segA (crossUn m))) (nTen (crossUn m))
    rw [hp]; linarith [h1, h2.1, h2.2]
  · rintro rfl
    have hp := (subPiece_cross m).2.2.1
    have h1 := hcs.2.2.1 t ⟨ht0.le, ht1.le⟩ e he.le
    have h2 := hshift (crossUn m) (crossOv m) t e
    rw [abs_lt] at h2; unfold flatSide; rw [hv]
    have h3 : dot2 (sub2 (add2 (flatSegPt (subPiece (crossUnA m)) t) (smul2 e (nTen (subPiece (crossUnA m))))) (segA (crossOv m))) (nTen (crossOv m)) =
        dot2 (sub2 (add2 (flatSegPt (crossUn m) t) (smul2 e (nTen (crossUn m)))) (segA (crossOv m))) (nTen (crossOv m)) := by rw [hp]
    change 0 < (if crossArmSgnUnA m then (1 : ℝ) else -1) * dot2 (sub2 (add2 (flatSegPt (subPiece (crossUnA m)) t) (smul2 e (nTen (subPiece (crossUnA m))))) (segA (crossOv m))) (nTen (crossOv m))
    rw [h3]
    cases hsg : crossArmSgnUnA m <;> simp only [hsg, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith [h1, h2.1, h2.2]
  · rintro rfl
    have hp := (subPiece_cross m).2.2.2
    have h1 := hcs.2.2.2 t ⟨ht0.le, ht1.le⟩ e he.le
    have h2 := hshift (crossUn m) (crossOv m) t e
    rw [abs_lt] at h2; unfold flatSide; rw [hv]
    have h3 : dot2 (sub2 (add2 (flatSegPt (subPiece (crossUnB m)) t) (smul2 e (nTen (subPiece (crossUnB m))))) (segA (crossOv m))) (nTen (crossOv m)) =
        dot2 (sub2 (add2 (flatSegPt (crossUn m) t) (smul2 e (nTen (crossUn m)))) (segA (crossOv m))) (nTen (crossOv m)) := by rw [hp]
    change (if crossArmSgnUnA m then (1 : ℝ) else -1) * dot2 (sub2 (add2 (flatSegPt (subPiece (crossUnB m)) t) (smul2 e (nTen (subPiece (crossUnB m))))) (segA (crossOv m))) (nTen (crossOv m)) < 0
    rw [h3]
    cases hsg : crossArmSgnUnA m <;> simp only [hsg, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith [h1, h2.1, h2.2]

set_option maxHeartbeats 1600000 in
lemma flat_flat_disjoint (s t : Fin 20) (hne : s ≠ t) {q : K0C}
    (hs : q ∈ chartU (.flat s)) (ht : q ∈ chartU (.flat t)) : False := by
  by_cases hp : subPiece s = subPiece t
  · have h1 := hs.1; have h2 := hs.2.1; have h3 := ht.1; have h4 := ht.2.1
    rw [hp] at h1 h2
    have hd : subT1 s - tIn ≤ subT0 t + tIn ∨ subT1 t - tIn ≤ subT0 s + tIn := by
      have hs_c : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨
                  s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 := by fin_cases s <;> simp
      have ht_c : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨
                  t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 := by fin_cases t <;> simp
      rcases hs_c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases ht_c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (try exact absurd rfl hne) <;> (try (exfalso; revert hp; decide)) <;>
        norm_num [subT0, subT1, tIn]
    rcases hd with hd | hd <;> linarith
  · -- Check if {subPiece s, subPiece t} is a crossing pair
    let i := subPiece s; let j := subPiece t
    have hcross_mono : ∀ (m : Fin 5) (a b : Fin 20),
        subPiece a = crossOv m → subPiece b = crossUn m →
        q ∈ chartU (.flat a) → q ∈ chartU (.flat b) → False := by
      intro m a b ha hb hqa hqb
      -- Check position of a relative to crossOvA m / crossOvB m!
      have hm0 : mod5 0 = 0 := by decide
      have hm1 : mod5 1 = 1 := by decide
      have hm2 : mod5 2 = 2 := by decide
      have hm3 : mod5 3 = 3 := by decide
      have hm4 : mod5 4 = 4 := by decide
      have hm5 : mod5 5 = 0 := by decide
      have hm6 : mod5 6 = 1 := by decide
      have hm7 : mod5 7 = 2 := by decide
      have hm8 : mod5 8 = 3 := by decide
      have hm9 : mod5 9 = 4 := by decide
      have hpos_d : 1 / 2 < dot2 (dTen (crossOv m)) (nTen (crossUn m)) := by
        fin_cases m <;> norm_num [crossOv, crossUn, dTen, nTen, dZ, nZ, dArr, n5, left2, smul2, dot2, Int.even_iff, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]
      have hshift : ∀ (u e : ℝ),
          |flatSide (crossUn m) (add2 (flatSegPt (crossOv m) u) (smul2 e (nTen (crossOv m)))) -
           dot2 (sub2 (add2 (add2 (segAQ (crossOv m)) (smul2 u (dTen (crossOv m)))) (smul2 e (nTen (crossOv m)))) (segAQ (crossUn m))) (nTen (crossUn m))| < 1 / 100000 := by
        intro u e
        have ha' := segA_approx_and_len.1 (crossOv m); have hb' := segA_approx_and_len.1 (crossUn m)
        have hn := dot2_nTen_unit (crossUn m)
        rcases ha' with ⟨ha1, ha2, _, _, _⟩
        rcases hb' with ⟨hb1, hb2, _, _, _⟩
        rw [abs_lt] at ha1 ha2 hb1 hb2 ⊢
        have hnb1 : |(nTen (crossUn m)).1| ≤ 1 := abs_le.mpr ⟨by dsimp [dot2] at hn; nlinarith [sq_nonneg (nTen (crossUn m)).2], by dsimp [dot2] at hn; nlinarith [sq_nonneg (nTen (crossUn m)).2]⟩
        have hnb2 : |(nTen (crossUn m)).2| ≤ 1 := abs_le.mpr ⟨by dsimp [dot2] at hn; nlinarith [sq_nonneg (nTen (crossUn m)).1], by dsimp [dot2] at hn; nlinarith [sq_nonneg (nTen (crossUn m)).1]⟩
        rw [abs_le] at hnb1 hnb2
        dsimp [flatSide, flatSegPt, dot2, sub2, add2, smul2, epsSeg] at ha1 ha2 hb1 hb2 ⊢
        constructor <;> nlinarith
      have hfs_un_lt : |flatSide (crossUn m) (xy3 q.val)| < wF := by rw [← hb]; exact hqb.2.2.1
      set u := dot2 (sub2 (xy3 q.val) (segA (crossOv m))) (dTen (crossOv m))
      set e := flatSide (crossOv m) (xy3 q.val)
      have hu0 : subT0 a + tIn < u := by have h := hqa.1; rw [ha] at h; exact h
      have hu1 : u < subT1 a - tIn := by have h := hqa.2.1; rw [ha] at h; exact h
      have he : |e| < wF := by have h := hqa.2.2.1; rw [ha] at h; exact h
      have hv : xy3 q.val = add2 (flatSegPt (crossOv m) u) (smul2 e (nTen (crossOv m))) := orthonormal_decomp (crossOv m) (xy3 q.val)
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨
                      a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 19 := by fin_cases a <;> simp
      have hcase : subT1 a - tIn ≤ subT1 (crossOvA m) - tIn ∨ subT0 (crossOvB m) + tIn ≤ subT0 a + tIn := by
        rcases hm_cases with rfl|rfl|rfl|rfl|rfl <;>
          rcases ha_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (try (exfalso; revert ha; decide)) <;>
          norm_num [crossOvA, crossOvB, subT0, subT1, tIn]
      have hlin_f : ∀ u1 u2 : ℝ, flatSide (crossUn m) (add2 (flatSegPt (crossOv m) u2) (smul2 e (nTen (crossOv m)))) -
          flatSide (crossUn m) (add2 (flatSegPt (crossOv m) u1) (smul2 e (nTen (crossOv m)))) =
          (u2 - u1) * dot2 (dTen (crossOv m)) (nTen (crossUn m)) := by
        intro u1 u2; dsimp [flatSide, flatSegPt, dot2, sub2, add2, smul2]; ring
      have hcs := cross_arm_signs m
      rcases hcase with hle | hge
      · have htv := subT_valid (crossOvA m)
        have htop := hcs.1 (subT1 (crossOvA m) - tIn) ⟨by linarith [htv.2.1], le_rfl⟩ e he.le
        have hsh := (abs_lt.mp (hshift (subT1 (crossOvA m) - tIn) e)).2
        have hmono := hlin_f u (subT1 (crossOvA m) - tIn)
        rw [← hv] at hmono
        have : flatSide (crossUn m) (xy3 q.val) < -4 / 100000 := by nlinarith
        rw [abs_lt] at hfs_un_lt; dsimp [wF] at hfs_un_lt; linarith
      · have htv := subT_valid (crossOvB m)
        have hbot := hcs.2.1 (subT0 (crossOvB m) + tIn) ⟨le_rfl, by linarith [htv.2.1]⟩ e he.le
        have hsh := (abs_lt.mp (hshift (subT0 (crossOvB m) + tIn) e)).1
        have hmono := hlin_f (subT0 (crossOvB m) + tIn) u
        rw [← hv] at hmono
        have : 4 / 100000 < flatSide (crossUn m) (xy3 q.val) := by nlinarith
        rw [abs_lt] at hfs_un_lt; dsimp [wF] at hfs_un_lt; linarith
    have hsep_pair : ∀ (a b : Fin 20), (subPiece a).val < (subPiece b).val →
        ¬((subPiece a = 1 ∧ subPiece b = 7) ∨ (subPiece a = 1 ∧ subPiece b = 8) ∨ (subPiece a = 1 ∧ subPiece b = 9) ∨ (subPiece a = 5 ∧ subPiece b = 7) ∨ (subPiece a = 7 ∧ subPiece b = 9)) →
        ¬(((subPiece a).val + 1 = (subPiece b).val) ∨ (subPiece a = 0 ∧ subPiece b = 9)) →
        q ∈ chartU (.flat a) → q ∈ chartU (.flat b) → False := by
      intro a b hlt hnc hna hqa hqb
      obtain ⟨N, M, hNu, hA, hB⟩ := flat_pair_sep_data (subPiece a) (subPiece b) hlt hnc hna
      have hnb : |N.1| ≤ 1 ∧ |N.2| ≤ 1 := by
        dsimp [dot2] at hNu; rw [abs_le, abs_le]; constructor <;> constructor <;> nlinarith [sq_nonneg N.1, sq_nonneg N.2]
      have hcl : ∀ c : Fin 20, q ∈ chartU (.flat c) → ∃ t' ∈ Set.Icc (0 : ℝ) (segLenQ (subPiece c)),
          |dot2 N (xy3 q.val) - dot2 N (add2 (add2 (segAQ (subPiece c)) (smul2 t' (dTen (subPiece c)))) (smul2 (flatSide (subPiece c) (xy3 q.val)) (nTen (subPiece c))))| < 1 / 100000 := by
        intro c hqc
        have htv := subT_valid c
        set tc := dot2 (sub2 (xy3 q.val) (segA (subPiece c))) (dTen (subPiece c))
        set t' := min tc (segLenQ (subPiece c))
        have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (segLenQ (subPiece c)) :=
          ⟨le_min (by linarith [hqc.1, htv.1, show 0 < tIn by norm_num [tIn]]) (by fin_cases c <;> norm_num [subPiece, segLenQ]), min_le_right _ _⟩
        have htd : |tc - t'| ≤ 1 / 1000000 := by
          rw [abs_le]; by_cases hle : tc ≤ segLenQ (subPiece c)
          · simp [t', hle]
          · simp only [t', min_eq_right (le_of_not_ge hle)]; constructor <;> linarith [hqc.2.1, htv.2.2, show (0 : ℝ) < tIn by norm_num [tIn]]
        refine ⟨t', ht'_mem, ?_⟩
        have hv : xy3 q.val = add2 (flatSegPt (subPiece c) tc) (smul2 (flatSide (subPiece c) (xy3 q.val)) (nTen (subPiece c))) :=
          orthonormal_decomp (subPiece c) (xy3 q.val)
        have hdiff_v : sub2 (xy3 q.val) (add2 (add2 (segAQ (subPiece c)) (smul2 t' (dTen (subPiece c)))) (smul2 (flatSide (subPiece c) (xy3 q.val)) (nTen (subPiece c)))) =
            add2 (sub2 (segA (subPiece c)) (segAQ (subPiece c))) (smul2 (tc - t') (dTen (subPiece c))) := by
          conv_lhs => arg 1; rw [hv]
          simp only [flatSegPt, sub2, add2, smul2]; ext <;> ring
        have hdsq : dot2 (add2 (sub2 (segA (subPiece c)) (segAQ (subPiece c))) (smul2 (tc - t') (dTen (subPiece c))))
            (add2 (sub2 (segA (subPiece c)) (segAQ (subPiece c))) (smul2 (tc - t') (dTen (subPiece c)))) < (2 / 1000000 : ℝ) ^ 2 := by
          have hdu := dot2_dTen_unit (subPiece c)
          have h2 : dot2 (smul2 (tc - t') (dTen (subPiece c))) (smul2 (tc - t') (dTen (subPiece c))) ≤ (1 / 1000000 : ℝ) ^ 2 := by
            have : dot2 (smul2 (tc - t') (dTen (subPiece c))) (smul2 (tc - t') (dTen (subPiece c))) = (tc - t') ^ 2 := by
              dsimp [dot2, smul2] at hdu ⊢; linear_combination (tc - t') ^ 2 * hdu
            rw [this]; rw [abs_le] at htd; nlinarith
          have := dot2_add_sq_lt _ _ (by norm_num) (by norm_num) (segA_err_sq (subPiece c)) h2
          linarith
        have hcs := dot2_cs N (sub2 (xy3 q.val) (add2 (add2 (segAQ (subPiece c)) (smul2 t' (dTen (subPiece c)))) (smul2 (flatSide (subPiece c) (xy3 q.val)) (nTen (subPiece c)))))
        rw [hNu, one_mul, hdiff_v] at hcs
        have heq_d : dot2 N (xy3 q.val) - dot2 N (add2 (add2 (segAQ (subPiece c)) (smul2 t' (dTen (subPiece c)))) (smul2 (flatSide (subPiece c) (xy3 q.val)) (nTen (subPiece c)))) =
            dot2 N (sub2 (xy3 q.val) (add2 (add2 (segAQ (subPiece c)) (smul2 t' (dTen (subPiece c)))) (smul2 (flatSide (subPiece c) (xy3 q.val)) (nTen (subPiece c))))) := by
          dsimp [dot2, sub2]; ring
        rw [heq_d, hdiff_v]
        have hsq : (dot2 N (add2 (sub2 (segA (subPiece c)) (segAQ (subPiece c))) (smul2 (tc - t') (dTen (subPiece c))))) ^ 2 < (1 / 100000 : ℝ) ^ 2 := by
          nlinarith
        nlinarith [sq_abs (dot2 N (add2 (sub2 (segA (subPiece c)) (segAQ (subPiece c))) (smul2 (tc - t') (dTen (subPiece c)))))]
      obtain ⟨ta, hta, hda⟩ := hcl a hqa
      obtain ⟨tb, htb, hdb⟩ := hcl b hqb
      have h1 := hA ta hta (flatSide (subPiece a) (xy3 q.val)) hqa.2.2.1.le
      have h2 := hB tb htb (flatSide (subPiece b) (xy3 q.val)) hqb.2.2.1.le
      rw [abs_lt] at hda hdb; linarith
    have hadj_disj : ∀ (b : Fin 10) (a c : Fin 20), subPiece a = b → subPiece c = next10 b →
        q ∈ chartU (.flat a) → q ∈ chartU (.flat c) → False := by
      intro b a c ha hc hqa hqc
      have hS1 : bendS b (xy3 q.val) < 0 := by
        have hup : dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) < segLen b - (19 / 100000 : ℝ) := by
          have h1 := hqa.2.1; have h2 := (subT_valid a).2.2; have h3 := (segA_approx_and_len.1 b).2.2.2.2
          rw [ha] at h1 h2; rw [abs_lt] at h3; dsimp [tIn, epsSeg] at h1 h2 h3; linarith
        exact bendS_on_left_flat_lt b hup (by rw [← ha]; exact hqa.2.2.1)
      have hS2 : wiTen b < bendS b (xy3 q.val) := by
        have ht_gt : tIn < dot2 (sub2 (xy3 q.val) (segA (next10 b))) (dTen (next10 b)) := by
          have h1 := hqc.1; have h2 := (subT_valid c).1; rw [hc] at h1; linarith
        exact bendS_on_right_flat_gt b ht_gt (by rw [← hc]; exact hqc.2.2.1)
      linarith [show (0 : ℝ) < wiTen b from wiArr_pos (mod5 b.val)]
    -- Dispatch all pairs (subPiece s, subPiece t)!
    rcases lt_or_gt_of_ne (show (subPiece s).val ≠ (subPiece t).val from fun h => hp (Fin.ext h)) with hlt | hgt
    · by_cases hc : (subPiece s = 1 ∧ subPiece t = 7) ∨ (subPiece s = 1 ∧ subPiece t = 8) ∨ (subPiece s = 1 ∧ subPiece t = 9) ∨ (subPiece s = 5 ∧ subPiece t = 7) ∨ (subPiece s = 7 ∧ subPiece t = 9)
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hcross_mono 0 s t h1 h2 hs ht
        · exact hcross_mono 1 t s h2 h1 ht hs
        · exact hcross_mono 2 s t h1 h2 hs ht
        · exact hcross_mono 3 t s h2 h1 ht hs
        · exact hcross_mono 4 s t h1 h2 hs ht
      · by_cases ha : (subPiece s).val + 1 = (subPiece t).val ∨ (subPiece s = 0 ∧ subPiece t = 9)
        · rcases ha with ha | ⟨h0, h9⟩
          · exact hadj_disj (subPiece s) s t rfl (by ext; simp [next10, ha, Nat.mod_eq_of_lt (subPiece t).isLt]) hs ht
          · exact hadj_disj 9 t s h9 (by simp [next10, h0]) ht hs
        · exact hsep_pair s t hlt hc ha hs ht
    · by_cases hc : (subPiece t = 1 ∧ subPiece s = 7) ∨ (subPiece t = 1 ∧ subPiece s = 8) ∨ (subPiece t = 1 ∧ subPiece s = 9) ∨ (subPiece t = 5 ∧ subPiece s = 7) ∨ (subPiece t = 7 ∧ subPiece s = 9)
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hcross_mono 0 t s h1 h2 ht hs
        · exact hcross_mono 1 s t h2 h1 hs ht
        · exact hcross_mono 2 t s h1 h2 ht hs
        · exact hcross_mono 3 s t h2 h1 hs ht
        · exact hcross_mono 4 t s h1 h2 ht hs
      · by_cases ha : (subPiece t).val + 1 = (subPiece s).val ∨ (subPiece t = 0 ∧ subPiece s = 9)
        · rcases ha with ha | ⟨h0, h9⟩
          · exact hadj_disj (subPiece t) t s rfl (by ext; simp [next10, ha, Nat.mod_eq_of_lt (subPiece s).isLt]) ht hs
          · exact hadj_disj 9 s t h9 (by simp [next10, h0]) hs ht
        · exact hsep_pair t s hgt hc ha ht hs

/-! ### Characterization of `allCurtains` inside each non-free chart & `chartU_cover` -/

lemma disk_avoids_other_bend (k : Fin 15) (b : Fin 10) (hne : k.val ≠ b.val)
    {xy : ℝ × ℝ} (hd : dot2 (sub2 xy (allDiskCtr k)) (sub2 xy (allDiskCtr k)) < rB ^ 2)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hxy : xy = bendPt b u) : False := by
  have hb := bendPt_near_BCtr b hu
  have hctr : allDiskCtr ⟨b.val, by omega⟩ = BCtr b := by simp [allDiskCtr, b.isLt]
  exact disk_disjoint_open k ⟨b.val, by omega⟩ (fun h => hne (congrArg Fin.val h)) hd
    (by rw [hctr, hxy]; exact lt_trans hb (by norm_num [rB]))

lemma disk_avoids_other_flat_curtain (k : Fin 15) (j : Fin 10)
    (hni : if hk : k.val < 10 then j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % 10
           else j ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ j ≠ crossUn ⟨k.val - 10, by omega⟩)
    {xy : ℝ × ℝ} (hd : dot2 (sub2 xy (allDiskCtr k)) (sub2 xy (allDiskCtr k)) < rB ^ 2)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (segLen j)) (hxy : xy = flatSegPt j t) : False := by
  obtain ⟨t', ht', happrox⟩ := flat_segPt_clamp_Q j ht
  have hgt := disk_avoids_flat k j hni t' ht'
  rw [hxy] at hd
  have h1 := dot2_sub_triangle (add2 (segAQ j) (smul2 t' (dTen j))) (flatSegPt j t) (allDiskCtr k)
    (R := 2 / 1000000) (δ := rB) (by norm_num) (by norm_num [rB]) (by rw [dot2_sub_comm]; exact happrox) hd.le
  dsimp [rB] at hgt h1; nlinarith

set_option maxHeartbeats 1600000 in
lemma bend_allCurtains_iff (b : Fin 10) {q : K0C} (hq : q ∈ chartU (.bend b)) :
    q.val ∈ allCurtains ↔ bendSide b (xy3 q.val) = 0 := by
  let k : Fin 15 := ⟨b.val, by omega⟩
  have hctr : allDiskCtr k = BCtr b := by simp [allDiskCtr, k, b.isLt]
  have hd : dot2 (sub2 (xy3 q.val) (allDiskCtr k)) (sub2 (xy3 q.val) (allDiskCtr k)) < rB ^ 2 := by
    rw [hctr]; exact hq.1
  constructor
  · intro hm
    rcases hm with hm | hm
    · obtain ⟨j, t, ht, hx, hy, hz⟩ := Set.mem_iUnion.mp hm
      have hxy : xy3 q.val = flatSegPt j t := Prod.ext hx hy
      by_cases hjb : j = b
      · subst j
        have hs_le : bendS b (xy3 q.val) ≤ 0 := by
          have hv := orthonormal_decomp b (xy3 q.val)
          rw [hxy, bendS_eq_flat]
          have hsub : sub2 (flatSegPt b t) (segB b) = smul2 (t - segLen b) (dTen b) := by
            rw [segB_eq_add_len]; ext <;> simp [flatSegPt, sub2, add2, smul2] <;> ring
          rw [hsub]
          have : dot2 (smul2 (t - segLen b) (dTen b)) (tanZ b.val) / kSlopeTen b =
              (t - segLen b) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) := by dsimp [dot2, smul2]; ring
          rw [this]; nlinarith [(bendS_ds_pos b).1, ht.2]
        rw [bendSide_of_s_le_zero b hs_le, hxy, flatSide_flatSegPt, mul_zero]
      · by_cases hjn : j = next10 b
        · subst j
          have hs_ge : wiTen b ≤ bendS b (xy3 q.val) := by
            rw [hxy]; suffices h : 0 ≤ bendS b (flatSegPt (next10 b) t) - wiTen b by linarith
            rw [bendS_sub_wi_eq_next]
            have hsub : sub2 (flatSegPt (next10 b) t) (segA (next10 b)) = smul2 t (dTen (next10 b)) := by
              ext <;> simp [flatSegPt, sub2, add2, smul2]
            rw [hsub]
            have : dot2 (smul2 t (dTen (next10 b))) (tanZ b.val) / kSlopeTen b =
                t * (dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b) := by dsimp [dot2, smul2]; ring
            rw [this]; nlinarith [(bendS_ds_pos b).2.1, ht.1]
          rw [bendSide_of_wi_le b hs_ge, hxy, flatSide_flatSegPt, mul_zero]
        · have hni : if hk : k.val < 10 then j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % 10
                     else j ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ j ≠ crossUn ⟨k.val - 10, by omega⟩ := by
            simp only [k, b.isLt, ↓reduceDIte]
            exact ⟨fun h => hjb (Fin.ext h), fun h => hjn (Fin.ext h)⟩
          exact (disk_avoids_other_flat_curtain k j hni hd ht hxy).elim
    · obtain ⟨j, u, hu, hx, hy, hz⟩ := Set.mem_iUnion.mp hm
      have hxy : xy3 q.val = bendPt j u := Prod.ext hx hy
      by_cases hjb : j = b
      · subst j
        unfold bendSide; rw [hxy, bendS_bendPt]
        change dot2 (sub2 (bendPt b u) (VZ ((b.val : ℤ) + 1))) (nuZ b.val) - wiTen b * profX (u * wiTen b / wiTen b) = 0
        rw [mul_div_cancel_right₀ _ (show wiTen b ≠ 0 from (wiArr_pos (mod5 b.val)).ne')]
        unfold bendPt
        have hn := nuZ_unit b.val; have ht := dot2_tanZ_nuZ b.val
        dsimp [dot2, sub2, add2, smul2] at hn ht ⊢
        linear_combination (tau0Z b + kSlopeTen b * (u * wiTen b)) * ht + (wiTen b * profX u) * hn
      · exact (disk_avoids_other_bend k j (fun h => hjb (Fin.ext h.symm)) hd hu hxy).elim
  · intro hbs
    set s := bendS b (xy3 q.val)
    by_cases hs0 : s ≤ 0
    · left; refine Set.mem_iUnion.mpr ⟨b, dot2 (sub2 (xy3 q.val) (segA b)) (dTen b), ?_, ?_, ?_, ?_⟩
      · have hfs0 : flatSide b (xy3 q.val) = 0 := by
          rw [bendSide_of_s_le_zero b hs0] at hbs
          have hcs := (bendCoeff_signs b).1
          have hne : bendCoeffL b ≠ 0 := by cases hsg : bendSgnL b <;> simp [hsg] at hcs <;> linarith
          exact (mul_eq_zero.mp hbs).resolve_left hne
        have hxy : xy3 q.val = flatSegPt b (dot2 (sub2 (xy3 q.val) (segA b)) (dTen b)) := by
          have := orthonormal_decomp b (xy3 q.val); rw [hfs0, smul2, zero_mul, zero_mul] at this
          simpa [add2] using this
        have hle : dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) ≤ segLen b := by
          generalize hu : dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) = u at hxy ⊢
          have hsub : sub2 (xy3 q.val) (segB b) = smul2 (u - segLen b) (dTen b) := by
            rw [hxy, segB_eq_add_len]; simp only [flatSegPt, sub2, add2, smul2]; ext <;> ring
          have : bendS b (xy3 q.val) = (u - segLen b) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) := by
            rw [bendS_eq_flat, hsub]; dsimp [dot2, smul2]; ring
          nlinarith [(bendS_ds_pos b).1]
        have hge : 0 ≤ dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) := by
          have hdist := dot2_sub_triangle (xy3 q.val) (BCtr b) (segB b) (R := rB) (δ := 1 / 100000) (by norm_num [rB]) (by norm_num)
            hq.1 (by rw [dot2_sub_comm]; exact (segB_near_BCtr b).le)
          have hlen_sq : dot2 (sub2 (xy3 q.val) (segB b)) (sub2 (xy3 q.val) (segB b)) = (dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) - segLen b) ^ 2 := by
            set u := dot2 (sub2 (xy3 q.val) (segA b)) (dTen b)
            have hsub : sub2 (xy3 q.val) (segB b) = smul2 (u - segLen b) (dTen b) := by
              rw [hxy, segB_eq_add_len]; ext <;> simp [flatSegPt, sub2, add2, smul2] <;> ring
            rw [hsub]; have hd := dot2_dTen_unit b
            dsimp [dot2, smul2] at hd ⊢; linear_combination (u - segLen b) ^ 2 * hd
          have hminL : (4 / 1000 : ℝ) < segLen b := by
            have h1 := (segA_approx_and_len.1 b).2.2.2.2; rw [abs_lt] at h1
            have h2 : (45 / 10000 : ℝ) < segLenQ b := by fin_cases b <;> norm_num [segLenQ]
            dsimp [epsSeg] at h1; linarith
          rw [hlen_sq] at hdist; dsimp [rB] at hdist; nlinarith
        exact ⟨hge, hle⟩
      · have hfs0 : flatSide b (xy3 q.val) = 0 := by
          rw [bendSide_of_s_le_zero b hs0] at hbs
          have hcs := (bendCoeff_signs b).1
          have hne : bendCoeffL b ≠ 0 := by cases hsg : bendSgnL b <;> simp [hsg] at hcs <;> linarith
          exact (mul_eq_zero.mp hbs).resolve_left hne
        have := orthonormal_decomp b (xy3 q.val); rw [hfs0] at this; simpa [xy3, smul2, add2] using congrArg Prod.fst this
      · have hfs0 : flatSide b (xy3 q.val) = 0 := by
          rw [bendSide_of_s_le_zero b hs0] at hbs
          have hcs := (bendCoeff_signs b).1
          have hne : bendCoeffL b ≠ 0 := by cases hsg : bendSgnL b <;> simp [hsg] at hcs <;> linarith
          exact (mul_eq_zero.mp hbs).resolve_left hne
        have := orthonormal_decomp b (xy3 q.val); rw [hfs0] at this; simpa [xy3, smul2, add2] using congrArg Prod.snd this
      · have := hq.2; rw [bendCurveZ_of_le_zero b hs0] at this; exact this.le
    · by_cases hs1 : wiTen b ≤ s
      · left; refine Set.mem_iUnion.mpr ⟨next10 b, dot2 (sub2 (xy3 q.val) (segA (next10 b))) (dTen (next10 b)), ?_, ?_, ?_, ?_⟩
        · have hfs0 : flatSide (next10 b) (xy3 q.val) = 0 := by
            rw [bendSide_of_wi_le b hs1] at hbs
            have hcs := (bendCoeff_signs b).2
            have hne : bendCoeffR b ≠ 0 := by cases hsg : bendSgnL b <;> simp [hsg] at hcs <;> linarith
            exact (mul_eq_zero.mp hbs).resolve_left hne
          have hxy : xy3 q.val = flatSegPt (next10 b) (dot2 (sub2 (xy3 q.val) (segA (next10 b))) (dTen (next10 b))) := by
            have := orthonormal_decomp (next10 b) (xy3 q.val); rw [hfs0, smul2, zero_mul, zero_mul] at this
            simpa [add2] using this
          have hge : 0 ≤ dot2 (sub2 (xy3 q.val) (segA (next10 b))) (dTen (next10 b)) := by
            generalize hu : dot2 (sub2 (xy3 q.val) (segA (next10 b))) (dTen (next10 b)) = u at hxy ⊢
            have hsub : sub2 (xy3 q.val) (segA (next10 b)) = smul2 u (dTen (next10 b)) := by
              rw [hxy]; simp only [flatSegPt, sub2, add2, smul2]; ext <;> ring
            have : bendS b (xy3 q.val) - wiTen b = u * (dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b) := by
              rw [bendS_sub_wi_eq_next, hsub]; dsimp [dot2, smul2]; ring
            nlinarith [(bendS_ds_pos b).2.1]
          have hle : dot2 (sub2 (xy3 q.val) (segA (next10 b))) (dTen (next10 b)) ≤ segLen (next10 b) := by
            have h1 := bendPt_near_BCtr b (u := 1) ⟨zero_le_one, le_rfl⟩
            rw [bendPt_one_eq_segA_next] at h1
            have hdist := dot2_sub_triangle (xy3 q.val) (BCtr b) (segA (next10 b)) (R := rB) (δ := rB - 3 / 100000) (by norm_num [rB]) (by norm_num [rB])
              hq.1 (by rw [dot2_sub_comm]; exact h1.le)
            have hlen_sq : dot2 (sub2 (xy3 q.val) (segA (next10 b))) (sub2 (xy3 q.val) (segA (next10 b))) =
                (dot2 (sub2 (xy3 q.val) (segA (next10 b))) (dTen (next10 b))) ^ 2 := by
              set u := dot2 (sub2 (xy3 q.val) (segA (next10 b))) (dTen (next10 b))
              have hsub : sub2 (xy3 q.val) (segA (next10 b)) = smul2 u (dTen (next10 b)) := by
                rw [hxy]; ext <;> simp [flatSegPt, sub2, add2, smul2]
              rw [hsub]; have hd := dot2_dTen_unit (next10 b)
              dsimp [dot2, smul2] at hd ⊢; linear_combination u ^ 2 * hd
            have hminL : (4 / 1000 : ℝ) < segLen (next10 b) := by
              have h1 := (segA_approx_and_len.1 (next10 b)).2.2.2.2; rw [abs_lt] at h1
              have h2 : (45 / 10000 : ℝ) < segLenQ (next10 b) := by fin_cases b <;> norm_num [next10, segLenQ]
              dsimp [epsSeg] at h1; linarith
            rw [hlen_sq] at hdist; dsimp [rB] at hdist; nlinarith
          exact ⟨hge, hle⟩
        · have hfs0 : flatSide (next10 b) (xy3 q.val) = 0 := by
            rw [bendSide_of_wi_le b hs1] at hbs
            have hcs := (bendCoeff_signs b).2
            have hne : bendCoeffR b ≠ 0 := by cases hsg : bendSgnL b <;> simp [hsg] at hcs <;> linarith
            exact (mul_eq_zero.mp hbs).resolve_left hne
          have := orthonormal_decomp (next10 b) (xy3 q.val); rw [hfs0] at this; simpa [xy3, smul2, add2] using congrArg Prod.fst this
        · have hfs0 : flatSide (next10 b) (xy3 q.val) = 0 := by
            rw [bendSide_of_wi_le b hs1] at hbs
            have hcs := (bendCoeff_signs b).2
            have hne : bendCoeffR b ≠ 0 := by cases hsg : bendSgnL b <;> simp [hsg] at hcs <;> linarith
            exact (mul_eq_zero.mp hbs).resolve_left hne
          have := orthonormal_decomp (next10 b) (xy3 q.val); rw [hfs0] at this; simpa [xy3, smul2, add2] using congrArg Prod.snd this
        · have := hq.2; rw [bendCurveZ_of_wi_le b hs1] at this; exact this.le
      · right; have hwi : 0 < wiTen b := wiArr_pos (mod5 b.val)
        refine Set.mem_iUnion.mpr ⟨b, s / wiTen b, ⟨(div_pos (lt_of_not_ge hs0) hwi).le, (div_lt_one hwi).mpr (lt_of_not_ge hs1) |>.le⟩, ?_, ?_, ?_⟩
        · have ht_u := tanZ_unit b.val; have hn_u := nuZ_unit b.val
          have htn : dot2 (tanZ b.val) (nuZ b.val) = 0 := dot2_tanZ_nuZ b.val
          have hk := kSlopeTen_ne_zero b
          have hd_t : dot2 (sub2 (xy3 q.val) (VZ ((b.val : ℤ) + 1))) (tanZ b.val) = tau0Z b + kSlopeTen b * s := by
            dsimp [s, bendS]; field_simp [hk]; ring
          have hd_n : dot2 (sub2 (xy3 q.val) (VZ ((b.val : ℤ) + 1))) (nuZ b.val) = wiTen b * profX (s / wiTen b) := by
            unfold bendSide at hbs; linarith
          have hxy_eq : xy3 q.val = bendPt b (s / wiTen b) := by
            unfold bendPt; rw [div_mul_cancel₀ _ hwi.ne']
            have hv : sub2 (xy3 q.val) (VZ ((b.val : ℤ) + 1)) =
                add2 (smul2 (tau0Z b + kSlopeTen b * s) (tanZ b.val)) (smul2 (wiTen b * profX (s / wiTen b)) (nuZ b.val)) := by
              have hdet : (tanZ b.val).1 * (nuZ b.val).2 - (tanZ b.val).2 * (nuZ b.val).1 ≠ 0 := by
                intro h0; have := tanZ_nuZ_det_sq b.val; rw [h0] at this; norm_num at this
              set w := sub2 (sub2 (xy3 q.val) (VZ ((b.val : ℤ) + 1)))
                (add2 (smul2 (tau0Z b + kSlopeTen b * s) (tanZ b.val)) (smul2 (wiTen b * profX (s / wiTen b)) (nuZ b.val)))
              have hw1 : dot2 w (tanZ b.val) = 0 := by dsimp [w, dot2, sub2, add2, smul2] at hd_t ht_u htn ⊢; linear_combination hd_t - (tau0Z b + kSlopeTen b * s) * ht_u - (wiTen b * profX (s / wiTen b)) * htn
              have hw2 : dot2 w (nuZ b.val) = 0 := by dsimp [w, dot2, sub2, add2, smul2] at hd_n hn_u htn ⊢; linear_combination hd_n - (tau0Z b + kSlopeTen b * s) * htn - (wiTen b * profX (s / wiTen b)) * hn_u
              have hw0 : w = (0, 0) := by
                dsimp [dot2] at hw1 hw2
                ext
                · apply mul_left_cancel₀ hdet; dsimp; linear_combination (nuZ b.val).2 * hw1 - (tanZ b.val).2 * hw2
                · apply mul_left_cancel₀ hdet; dsimp; linear_combination -(nuZ b.val).1 * hw1 + (tanZ b.val).1 * hw2
              ext
              · have := congrArg Prod.fst hw0; dsimp [w, sub2, add2, smul2] at this ⊢; linarith
              · have := congrArg Prod.snd hw0; dsimp [w, sub2, add2, smul2] at this ⊢; linarith
            ext
            · have := congrArg Prod.fst hv; dsimp [sub2, add2] at this ⊢; linarith
            · have := congrArg Prod.snd hv; dsimp [sub2, add2] at this ⊢; linarith
          exact congrArg Prod.fst hxy_eq
        · -- second coordinate identical!
          have ht_u := tanZ_unit b.val; have hn_u := nuZ_unit b.val
          have htn : dot2 (tanZ b.val) (nuZ b.val) = 0 := dot2_tanZ_nuZ b.val
          have hk := kSlopeTen_ne_zero b
          have hd_t : dot2 (sub2 (xy3 q.val) (VZ ((b.val : ℤ) + 1))) (tanZ b.val) = tau0Z b + kSlopeTen b * s := by
            dsimp [s, bendS]; field_simp [hk]; ring
          have hd_n : dot2 (sub2 (xy3 q.val) (VZ ((b.val : ℤ) + 1))) (nuZ b.val) = wiTen b * profX (s / wiTen b) := by
            unfold bendSide at hbs; linarith
          have hdet : (tanZ b.val).1 * (nuZ b.val).2 - (tanZ b.val).2 * (nuZ b.val).1 ≠ 0 := by
            intro h0; have := tanZ_nuZ_det_sq b.val; rw [h0] at this; norm_num at this
          set w := sub2 (sub2 (xy3 q.val) (VZ ((b.val : ℤ) + 1)))
            (add2 (smul2 (tau0Z b + kSlopeTen b * s) (tanZ b.val)) (smul2 (wiTen b * profX (s / wiTen b)) (nuZ b.val)))
          have hw1 : dot2 w (tanZ b.val) = 0 := by dsimp [w, dot2, sub2, add2, smul2] at hd_t ht_u htn ⊢; linear_combination hd_t - (tau0Z b + kSlopeTen b * s) * ht_u - (wiTen b * profX (s / wiTen b)) * htn
          have hw2 : dot2 w (nuZ b.val) = 0 := by dsimp [w, dot2, sub2, add2, smul2] at hd_n hn_u htn ⊢; linear_combination hd_n - (tau0Z b + kSlopeTen b * s) * htn - (wiTen b * profX (s / wiTen b)) * hn_u
          have hw0 : w.2 = 0 := by
            dsimp [dot2] at hw1 hw2
            apply mul_left_cancel₀ hdet; linear_combination -(nuZ b.val).1 * hw1 + (tanZ b.val).1 * hw2
          dsimp [w, bendPt, xy3, sub2, add2, smul2] at hw0 ⊢; rw [div_mul_cancel₀ _ hwi.ne']; linarith
        · exact hq.2.le

set_option maxHeartbeats 1600000 in
lemma flat_allCurtains_iff (s : Fin 20) {q : K0C} (hq : q ∈ chartU (.flat s)) :
    q.val ∈ allCurtains ↔ flatSide (subPiece s) (xy3 q.val) = 0 := by
  constructor
  · intro hm
    rcases hm with hm | hm
    · obtain ⟨j, t, ht, hx, hy, hz⟩ := Set.mem_iUnion.mp hm
      have hxy : xy3 q.val = flatSegPt j t := Prod.ext hx hy
      by_cases hjp : j = subPiece s
      · rw [hxy, hjp, flatSide_flatSegPt]
      · -- q lies in flatCurtain j with j ≠ subPiece s: find a subseg s' of j containing t, or a disk containing q!
        have hex : (∃ s' : Fin 20, subPiece s' = j ∧ t ∈ Set.Ioo (subT0 s' + tIn) (subT1 s' - tIn)) ∨
                   (∃ k : Fin 15, dot2 (sub2 (xy3 q.val) (allDiskCtr k)) (sub2 (xy3 q.val) (allDiskCtr k)) < rB ^ 2) := by
          have hlen_j := (segA_approx_and_len.1 j).2.2.2.2; rw [abs_lt] at hlen_j
          rcases subT_partition j t ht.1 (by dsimp [epsSeg] at hlen_j; linarith [ht.2]) with ⟨s', hs', h1, h2⟩ | ⟨s', hs', hend⟩
          · exact Or.inl ⟨s', hs', h1, h2⟩
          · right
            have hcap_in : ∀ (isEnd : Bool), |t - (if isEnd then subT1 s' else subT0 s')| ≤ tIn + 11 / 10000000 →
                ∃ k : Fin 15, dot2 (sub2 (xy3 q.val) (allDiskCtr k)) (sub2 (xy3 q.val) (allDiskCtr k)) < rB ^ 2 := by
              intro isEnd hdt
              let lab := if isEnd then subLab1 s' else subLab0 s'
              let k : Fin 15 := ⟨if lab < 10 then lab else if lab < 15 then lab else lab - 5, by fin_cases s' <;> cases isEnd <;> decide⟩
              refine ⟨k, ?_⟩
              have hc : dot2 (sub2 (add2 (segAQ (subPiece s')) (smul2 (if isEnd then subT1 s' else subT0 s') (dTen (subPiece s')))) (allDiskCtr k))
                  (sub2 (add2 (segAQ (subPiece s')) (smul2 (if isEnd then subT1 s' else subT0 s') (dTen (subPiece s')))) (allDiskCtr k)) < (2 / 10000 : ℝ) ^ 2 :=
                subseg_end_near_disk s' isEnd
              have hdu := dot2_dTen_unit (subPiece s')
              have hdiff : sub2 (xy3 q.val) (add2 (segAQ (subPiece s')) (smul2 (if isEnd then subT1 s' else subT0 s') (dTen (subPiece s')))) =
                  add2 (sub2 (segA (subPiece s')) (segAQ (subPiece s'))) (smul2 (t - (if isEnd then subT1 s' else subT0 s')) (dTen (subPiece s'))) := by
                rw [hxy, ← hs']; cases isEnd <;> ext <;> simp [flatSegPt, sub2, add2, smul2] <;> ring
              have hsh : dot2 (sub2 (xy3 q.val) (add2 (segAQ (subPiece s')) (smul2 (if isEnd then subT1 s' else subT0 s') (dTen (subPiece s')))))
                  (sub2 (xy3 q.val) (add2 (segAQ (subPiece s')) (smul2 (if isEnd then subT1 s' else subT0 s') (dTen (subPiece s'))))) < (tIn + 21 / 10000000) ^ 2 := by
                rw [hdiff]
                have h2 : dot2 (smul2 (t - (if isEnd then subT1 s' else subT0 s')) (dTen (subPiece s')))
                    (smul2 (t - (if isEnd then subT1 s' else subT0 s')) (dTen (subPiece s'))) ≤ (tIn + 11 / 10000000) ^ 2 := by
                  have : dot2 (smul2 (t - (if isEnd then subT1 s' else subT0 s')) (dTen (subPiece s')))
                      (smul2 (t - (if isEnd then subT1 s' else subT0 s')) (dTen (subPiece s'))) = (t - (if isEnd then subT1 s' else subT0 s')) ^ 2 := by
                    dsimp [dot2, smul2] at hdu ⊢; linear_combination (t - (if isEnd then subT1 s' else subT0 s')) ^ 2 * hdu
                  rw [this]; rw [abs_le] at hdt; nlinarith
                exact (dot2_add_sq_lt _ _ (ra := 1 / 1000000) (rb := tIn + 11 / 10000000) (by norm_num) (by norm_num [tIn]) (segA_err_sq (subPiece s')) h2).trans_eq (by ring)
              have htri := dot2_sub_triangle (xy3 q.val) (add2 (segAQ (subPiece s')) (smul2 (if isEnd then subT1 s' else subT0 s') (dTen (subPiece s')))) (allDiskCtr k)
                (R := tIn + 21 / 10000000) (δ := 2 / 10000) (by norm_num [tIn]) (by norm_num) hsh hc.le
              dsimp [rB, tIn] at htri ⊢; linarith
            rcases hend with hl | hr
            · exact hcap_in false (by simpa using hl)
            · exact hcap_in true (by simpa using hr)
        rcases hex with ⟨s', hs', h1, h2⟩ | ⟨k, hd⟩
        · have hzlt : q.val.2.2 < hScale * (zTen (subPiece s') : ℝ) := by
            by_contra hge; push_neg at hge; rw [hs'] at hge
            have heq : q.val.2.2 = hScale * (zTen j : ℝ) := le_antisymm hz hge
            exact q.prop (flatCurtain_of_mem_flat ⟨t, ht, hx, hy, heq⟩)
          have hmem : q ∈ chartU (.flat s') := ⟨by rw [hxy, hs', dot2_flatSegPt_sub_segA]; exact h1, by rw [hxy, hs', dot2_flatSegPt_sub_segA]; exact h2, by rw [hxy, hs', flatSide_flatSegPt]; simp; norm_num [wF], hzlt⟩
          exact (flat_flat_disjoint s s' (fun h => hjp (h ▸ hs').symm) hq hmem).elim
        · -- q lies in disk k (bend or crossing), while q ∈ chartU (.flat s) AND q ∈ flatCurtain j!
          -- Since j ≠ subPiece s, check whether s can be incident to k!
          by_cases hnl : (if subLab0 s < 10 then subLab0 s else if subLab0 s < 15 then subLab0 s else subLab0 s - 5) = k.val ∨
                         (if subLab1 s < 10 then subLab1 s else if subLab1 s < 15 then subLab1 s else subLab1 s - 5) = k.val
          · by_cases hk : k.val < 10
            · -- bend b = k: flatCurtain j with j ≠ subPiece s inside disk b implies j = b or next10 b, and flat s is the other side, contradicting bendS!
              let b : Fin 10 := ⟨k.val, hk⟩
              have hjb : j = b ∨ j = next10 b := by
                by_contra hno; push_neg at hno
                have hni : if hk' : k.val < 10 then j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % 10
                           else j ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ j ≠ crossUn ⟨k.val - 10, by omega⟩ := by
                  simp only [hk, ↓reduceDIte]; exact ⟨fun h => hno.1 (Fin.ext h), fun h => hno.2 (Fin.ext h)⟩
                exact disk_avoids_other_flat_curtain k j hni hd ht hxy
              have hs_lr : s = bendLeftSub b ∨ s = bendRightSub b := by
                have hdec : ∀ (s0 : Fin 20) (b0 : Fin 10),
                    ((if subLab0 s0 < 10 then subLab0 s0 else if subLab0 s0 < 15 then subLab0 s0 else subLab0 s0 - 5) = b0.val ∨
                     (if subLab1 s0 < 10 then subLab1 s0 else if subLab1 s0 < 15 then subLab1 s0 else subLab1 s0 - 5) = b0.val) →
                    s0 = bendLeftSub b0 ∨ s0 = bendRightSub b0 := by decide
                exact hdec s b (by simpa using hnl)
              rcases hs_lr with rfl | rfl <;> rcases hjb with rfl | rfl
              · exact (hjp (subPiece_bendLeft b).symm).elim
              · have hq' := hq; dsimp only [chartU] at hq'; rw [subPiece_bendLeft] at hq'
                have h1 := bendS_on_left_flat_lt b (by have h := hq'.2.1; have h2 := (subT_valid (bendLeftSub b)).2.2; have h3 := (segA_approx_and_len.1 b).2.2.2.2; rw [subPiece_bendLeft] at h2; rw [abs_lt] at h3; dsimp [tIn, epsSeg] at h h2 h3; linarith) hq'.2.2.1
                have h2 : wiTen b ≤ bendS b (xy3 q.val) := by
                  rw [hxy]; suffices 0 ≤ bendS b (flatSegPt (next10 b) t) - wiTen b by linarith
                  rw [bendS_sub_wi_eq_next]; have : sub2 (flatSegPt (next10 b) t) (segA (next10 b)) = smul2 t (dTen (next10 b)) := by ext <;> simp [flatSegPt, sub2, add2, smul2]
                  rw [this]; have : dot2 (smul2 t (dTen (next10 b))) (tanZ b.val) / kSlopeTen b = t * (dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b) := by dsimp [dot2, smul2]; ring
                  rw [this]; nlinarith [(bendS_ds_pos b).2.1, ht.1]
                linarith [show (0 : ℝ) < wiTen b from wiArr_pos (mod5 b.val)]
              · have hq' := hq; dsimp only [chartU] at hq'; rw [subPiece_bendRight] at hq'
                have h1 := bendS_on_right_flat_gt b (by have h := hq'.1; have h2 := (subT_valid (bendRightSub b)).1; linarith) hq'.2.2.1
                have h2 : bendS b (xy3 q.val) ≤ 0 := by
                  rw [hxy, bendS_eq_flat, segB_eq_add_len]; have : sub2 (flatSegPt b t) (flatSegPt b (segLen b)) = smul2 (t - segLen b) (dTen b) := by ext <;> simp [flatSegPt, sub2, add2, smul2] <;> ring
                  rw [this]; have : dot2 (smul2 (t - segLen b) (dTen b)) (tanZ b.val) / kSlopeTen b = (t - segLen b) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) := by dsimp [dot2, smul2]; ring
                  rw [this]; nlinarith [(bendS_ds_pos b).1, ht.2]
                linarith [show (0 : ℝ) < wiTen b from wiArr_pos (mod5 b.val)]
              · exact (hjp (subPiece_bendRight b).symm).elim
            · -- crossing m = k - 10: flat s is an arm of m, j is the other piece of m -> contradicts cross_arm_flatSide_sign!
              let m : Fin 5 := ⟨k.val - 10, by omega⟩
              have hj_m : j = crossOv m ∨ j = crossUn m := by
                by_contra hno; push_neg at hno
                have hni : if hk' : k.val < 10 then j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % 10
                           else j ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ j ≠ crossUn ⟨k.val - 10, by omega⟩ := by
                  simp only [hk, ↓reduceDIte]; exact hno
                exact disk_avoids_other_flat_curtain k j hni hd ht hxy
              have hs_m : s = crossOvA m ∨ s = crossOvB m ∨ s = crossUnA m ∨ s = crossUnB m := by
                have hdec : ∀ (s0 : Fin 20) (m0 : Fin 5),
                    ((if subLab0 s0 < 10 then subLab0 s0 else if subLab0 s0 < 15 then subLab0 s0 else subLab0 s0 - 5) = m0.val + 10 ∨
                     (if subLab1 s0 < 10 then subLab1 s0 else if subLab1 s0 < 15 then subLab1 s0 else subLab1 s0 - 5) = m0.val + 10) →
                    s0 = crossOvA m0 ∨ s0 = crossOvB m0 ∨ s0 = crossUnA m0 ∨ s0 = crossUnB m0 := by decide
                exact hdec s m (by simpa [m, show k.val - 10 + 10 = k.val by omega] using hnl)
              have hsg := cross_arm_flatSide_sign m s hq
              rcases hs_m with rfl | rfl | rfl | rfl <;> rcases hj_m with rfl | rfl
              · exact (hjp (subPiece_cross m).1.symm).elim
              · linarith [hsg.1 rfl, show flatSide (crossUn m) (xy3 q.val) = 0 by rw [hxy, flatSide_flatSegPt]]
              · exact (hjp (subPiece_cross m).2.1.symm).elim
              · linarith [hsg.2.1 rfl, show flatSide (crossUn m) (xy3 q.val) = 0 by rw [hxy, flatSide_flatSegPt]]
              · have := hsg.2.2.1 rfl; rw [hxy, flatSide_flatSegPt, mul_zero] at this; linarith
              · exact (hjp (subPiece_cross m).2.2.1.symm).elim
              · have := hsg.2.2.2 rfl; rw [hxy, flatSide_flatSegPt, mul_zero] at this; linarith
              · exact (hjp (subPiece_cross m).2.2.2.symm).elim
          · push_neg at hnl
            exact (flat_chart_avoids_disk s k hnl.1 hnl.2 hq hd).elim
    · obtain ⟨b, u, hu, hx, hy, hz⟩ := Set.mem_iUnion.mp hm
      let k : Fin 15 := ⟨b.val, by omega⟩
      have hd : dot2 (sub2 (xy3 q.val) (allDiskCtr k)) (sub2 (xy3 q.val) (allDiskCtr k)) < rB ^ 2 := by
        simp only [allDiskCtr, k, b.isLt, ↓reduceDIte]
        rw [show xy3 q.val = bendPt b u from Prod.ext hx hy]
        exact lt_trans (bendPt_near_BCtr b hu) (by norm_num [rB])
      have hb_mem : q ∈ chartU (.bend b) := by
        refine ⟨by simpa [allDiskCtr, k, b.isLt] using hd, ?_⟩
        rw [show xy3 q.val = bendPt b u from Prod.ext hx hy, bendCurveZ_bendPt]
        by_contra hge; push_neg at hge
        exact q.prop (bendCurtain_of_mem_bend ⟨u, hu, hx, hy, le_antisymm hz hge⟩)
      by_cases h1 : s = bendLeftSub b
      · subst h1
        have hq' := hq; dsimp only [chartU] at hq'; rw [subPiece_bendLeft] at hq'
        have hs0 := bendS_on_left_flat_lt b (by have h := hq'.2.1; have h2 := (subT_valid (bendLeftSub b)).2.2; have h3 := (segA_approx_and_len.1 b).2.2.2.2; rw [subPiece_bendLeft] at h2; rw [abs_lt] at h3; dsimp [tIn, epsSeg] at h h2 h3; linarith) hq'.2.2.1
        rw [show xy3 q.val = bendPt b u from Prod.ext hx hy, bendS_bendPt] at hs0
        nlinarith [hu.1, show (0 : ℝ) < wiTen b from wiArr_pos (mod5 b.val)]
      · by_cases h2 : s = bendRightSub b
        · subst h2
          have hq' := hq; dsimp only [chartU] at hq'; rw [subPiece_bendRight] at hq'
          have hs1 := bendS_on_right_flat_gt b (by have h := hq'.1; have h2 := (subT_valid (bendRightSub b)).1; linarith) hq'.2.2.1
          rw [show xy3 q.val = bendPt b u from Prod.ext hx hy, bendS_bendPt] at hs1
          nlinarith [hu.2, show (0 : ℝ) < wiTen b from wiArr_pos (mod5 b.val)]
        · exact (flat_bend_disjoint s b h1 h2 hq hb_mem).elim
  · intro hfs
    left; refine Set.mem_iUnion.mpr ⟨subPiece s, dot2 (sub2 (xy3 q.val) (segA (subPiece s))) (dTen (subPiece s)), ?_, ?_, ?_, hq.2.2.2.le⟩
    · have htv := subT_valid s; have hl := (segA_approx_and_len.1 (subPiece s)).2.2.2.2; rw [abs_lt] at hl
      have hq1 := hq.1; have hq2 := hq.2.1
      dsimp [tIn, epsSeg] at hq1 hq2 hl
      exact ⟨by linarith [htv.1], by linarith [htv.2.2]⟩
    · have := orthonormal_decomp (subPiece s) (xy3 q.val); rw [hfs] at this; simpa [xy3, smul2, add2] using congrArg Prod.fst this
    · have := orthonormal_decomp (subPiece s) (xy3 q.val); rw [hfs] at this; simpa [xy3, smul2, add2] using congrArg Prod.snd this


/-!
## Part 3 Tail: `crossHi`/`crossLo` curtain characterizations, `chartU_cover`, `fox3Cocycle`, meridians `γ₁, γ₂`, and `not_isUnknotted_mobiusF`
-/

lemma cross_pt_in_seg (m : Fin 5) (isOv : Bool) {xy : ℝ × ℝ}
    (hd : dot2 (sub2 xy (XCtr m)) (sub2 xy (XCtr m)) < rX ^ 2)
    (hfs : flatSide (if isOv then crossOv m else crossUn m) xy = 0) :
    dot2 (sub2 xy (segA (if isOv then crossOv m else crossUn m))) (dTen (if isOv then crossOv m else crossUn m)) ∈
      Set.Icc (0 : ℝ) (segLen (if isOv then crossOv m else crossUn m)) := by
  let j := if isOv then crossOv m else crossUn m
  let tc := if isOv then crossOvT m else crossUnT m
  have hcp := cross_params_approx m
  have hnear : dot2 (sub2 (add2 (segAQ j) (smul2 tc (dTen j))) (XCtr m))
      (sub2 (add2 (segAQ j) (smul2 tc (dTen j))) (XCtr m)) < (1 / 100000 : ℝ) ^ 2 := by
    cases isOv
    · simpa [j, tc] using hcp.2.1
    · simpa [j, tc] using hcp.1
  have hnear' : dot2 (sub2 (flatSegPt j tc) (XCtr m)) (sub2 (flatSegPt j tc) (XCtr m)) < (2 / 100000 : ℝ) ^ 2 := by
    have hsh := flat_pt_approx_Q j tc 0
    simp only [smul2, zero_mul, add2, add_zero] at hsh
    have := dot2_sub_triangle (flatSegPt j tc) (add2 (segAQ j) (smul2 tc (dTen j))) (XCtr m)
      (by norm_num) (by norm_num) hsh hnear.le
    linarith
  have hdist : dot2 (sub2 xy (flatSegPt j tc)) (sub2 xy (flatSegPt j tc)) < (rX + 2 / 100000) ^ 2 := by
    exact dot2_sub_triangle xy (XCtr m) (flatSegPt j tc) (R := rX) (δ := 2 / 100000) (by norm_num [rX]) (by norm_num)
      hd (by rw [dot2_sub_comm]; exact hnear'.le)
  set t := dot2 (sub2 xy (segA j)) (dTen j)
  have hxy : xy = flatSegPt j t := by
    have hv := orthonormal_decomp j xy; rw [hfs] at hv; simpa [smul2, add2] using hv
  have hsq : dot2 (sub2 xy (flatSegPt j tc)) (sub2 xy (flatSegPt j tc)) = (t - tc) ^ 2 := by
    rw [hxy]; have hdu := dot2_dTen_unit j
    dsimp [flatSegPt, dot2, sub2, add2, smul2] at hdu ⊢; linear_combination (t - tc) ^ 2 * hdu
  rw [hsq] at hdist
  have hdt : |t - tc| < rX + 2 / 100000 := by nlinarith [sq_abs (t - tc), show (0 : ℝ) < rX + 2 / 100000 by norm_num [rX]]
  rw [abs_lt] at hdt
  have hlen := (segA_approx_and_len.1 j).2.2.2.2; rw [abs_lt] at hlen
  have hbnd : 0 < tc - 2 * rX ∧ tc + 2 * rX < segLenQ j := by
    cases isOv <;> simp only [j, tc, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨hcp.2.2.2.2.1, hcp.2.2.2.2.2⟩
    · exact ⟨hcp.2.2.1, hcp.2.2.2.1⟩
  dsimp [rX, epsSeg] at hdt hlen hbnd ⊢
  exact ⟨by linarith, by linarith⟩

lemma crossLo_allCurtains_iff (m : Fin 5) {q : K0C} (hq : q ∈ chartU (.crossLo m)) :
    q.val ∈ allCurtains ↔ flatSide (crossOv m) (xy3 q.val) = 0 ∨ flatSide (crossUn m) (xy3 q.val) = 0 := by
  let k : Fin 15 := ⟨m.val + 10, by omega⟩
  have hctr : allDiskCtr k = XCtr m := by simp [allDiskCtr, k]
  have hd : dot2 (sub2 (xy3 q.val) (allDiskCtr k)) (sub2 (xy3 q.val) (allDiskCtr k)) < rB ^ 2 := by
    rw [hctr]; exact hq.1
  constructor
  · intro hm
    rcases hm with hm | hm
    · obtain ⟨j, t, ht, hx, hy, _⟩ := Set.mem_iUnion.mp hm
      have hxy : xy3 q.val = flatSegPt j t := Prod.ext hx hy
      by_cases h1 : j = crossOv m
      · left; rw [hxy, h1, flatSide_flatSegPt]
      · by_cases h2 : j = crossUn m
        · right; rw [hxy, h2, flatSide_flatSegPt]
        · have hni : if hk : k.val < 10 then j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % 10
                     else j ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ j ≠ crossUn ⟨k.val - 10, by omega⟩ := by
            have hge : ¬ (k.val < 10) := by dsimp [k]; omega
            simp only [hge, ↓reduceDIte]; exact ⟨h1, h2⟩
          exact (disk_avoids_other_flat_curtain k j hni hd ht hxy).elim
    · obtain ⟨b, u, hu, hx, hy, _⟩ := Set.mem_iUnion.mp hm
      exact (disk_avoids_other_bend k b (by dsimp [k]; omega) hd hu (Prod.ext hx hy)).elim
  · rintro (h1 | h2)
    · left; refine Set.mem_iUnion.mpr ⟨crossOv m, dot2 (sub2 (xy3 q.val) (segA (crossOv m))) (dTen (crossOv m)),
        cross_pt_in_seg m true hq.1 h1, ?_, ?_, (lt_trans hq.2 (hScale_zTen_lt (cross_z_lt m))).le⟩
      · have := orthonormal_decomp (crossOv m) (xy3 q.val); rw [h1] at this; simpa [xy3, smul2, add2] using congrArg Prod.fst this
      · have := orthonormal_decomp (crossOv m) (xy3 q.val); rw [h1] at this; simpa [xy3, smul2, add2] using congrArg Prod.snd this
    · left; refine Set.mem_iUnion.mpr ⟨crossUn m, dot2 (sub2 (xy3 q.val) (segA (crossUn m))) (dTen (crossUn m)),
        cross_pt_in_seg m false hq.1 h2, ?_, ?_, hq.2.le⟩
      · have := orthonormal_decomp (crossUn m) (xy3 q.val); rw [h2] at this; simpa [xy3, smul2, add2] using congrArg Prod.fst this
      · have := orthonormal_decomp (crossUn m) (xy3 q.val); rw [h2] at this; simpa [xy3, smul2, add2] using congrArg Prod.snd this

lemma crossHi_allCurtains_iff (m : Fin 5) {q : K0C} (hq : q ∈ chartU (.crossHi m)) :
    q.val ∈ allCurtains ↔ flatSide (crossOv m) (xy3 q.val) = 0 := by
  let k : Fin 15 := ⟨m.val + 10, by omega⟩
  have hctr : allDiskCtr k = XCtr m := by simp [allDiskCtr, k]
  have hd : dot2 (sub2 (xy3 q.val) (allDiskCtr k)) (sub2 (xy3 q.val) (allDiskCtr k)) < rB ^ 2 := by
    rw [hctr]; exact hq.1
  constructor
  · intro hm
    rcases hm with hm | hm
    · obtain ⟨j, t, ht, hx, hy, hz⟩ := Set.mem_iUnion.mp hm
      have hxy : xy3 q.val = flatSegPt j t := Prod.ext hx hy
      by_cases h1 : j = crossOv m
      · rw [hxy, h1, flatSide_flatSegPt]
      · by_cases h2 : j = crossUn m
        · subst h2
          rcases hq.2.2 with hzg | hne
          · linarith
          · rw [hxy, flatSide_flatSegPt] at hne; exact (hne rfl).elim
        · have hni : if hk : k.val < 10 then j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % 10
                     else j ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ j ≠ crossUn ⟨k.val - 10, by omega⟩ := by
            have hge : ¬ (k.val < 10) := by dsimp [k]; omega
            simp only [hge, ↓reduceDIte]; exact ⟨h1, h2⟩
          exact (disk_avoids_other_flat_curtain k j hni hd ht hxy).elim
    · obtain ⟨b, u, hu, hx, hy, _⟩ := Set.mem_iUnion.mp hm
      exact (disk_avoids_other_bend k b (by dsimp [k]; omega) hd hu (Prod.ext hx hy)).elim
  · intro h1
    left; refine Set.mem_iUnion.mpr ⟨crossOv m, dot2 (sub2 (xy3 q.val) (segA (crossOv m))) (dTen (crossOv m)),
      cross_pt_in_seg m true hq.1 h1, ?_, ?_, hq.2.1.le⟩
    · have := orthonormal_decomp (crossOv m) (xy3 q.val); rw [h1] at this; simpa [xy3, smul2, add2] using congrArg Prod.fst this
    · have := orthonormal_decomp (crossOv m) (xy3 q.val); rw [h1] at this; simpa [xy3, smul2, add2] using congrArg Prod.snd this

lemma chartU_cover (q : K0C) : ∃ c : Chart, q ∈ chartU c := by
  by_cases hm : q.val ∈ allCurtains
  · rcases hm with hm | hm
    · obtain ⟨j, t, ht, hx, hy, hz⟩ := Set.mem_iUnion.mp hm
      have hzlt : q.val.2.2 < hScale * (zTen j : ℝ) := by
        by_contra hge; push_neg at hge
        exact q.prop (flatCurtain_of_mem_flat ⟨t, ht, hx, hy, le_antisymm hz hge⟩)
      have hxy : xy3 q.val = flatSegPt j t := Prod.ext hx hy
      have hlen_j := (segA_approx_and_len.1 j).2.2.2.2; rw [abs_lt] at hlen_j
      -- Partition `[0, segLen j]` into subseg interiors and endpoint caps of width `tIn`!
      have hcap_in : ∀ (s : Fin 20) (isEnd : Bool), subPiece s = j →
          |t - (if isEnd then subT1 s else subT0 s)| ≤ tIn + 11 / 10000000 →
          ∃ c : Chart, q ∈ chartU c := by
        intro s isEnd hsj hdt
        let lab := if isEnd then subLab1 s else subLab0 s
        let k : Fin 15 := ⟨if lab < 10 then lab else if lab < 15 then lab else lab - 5, by fin_cases s <;> cases isEnd <;> decide⟩
        have hc := subseg_end_near_disk s isEnd
        have hdu := dot2_dTen_unit j
        have hsh : dot2 (sub2 (xy3 q.val) (add2 (segAQ j) (smul2 (if isEnd then subT1 s else subT0 s) (dTen j))))
            (sub2 (xy3 q.val) (add2 (segAQ j) (smul2 (if isEnd then subT1 s else subT0 s) (dTen j)))) < (tIn + 21 / 10000000) ^ 2 := by
          have heq : sub2 (xy3 q.val) (add2 (segAQ j) (smul2 (if isEnd then subT1 s else subT0 s) (dTen j))) =
              add2 (sub2 (segA j) (segAQ j)) (smul2 (t - (if isEnd then subT1 s else subT0 s)) (dTen j)) := by
            rw [hxy]; cases isEnd <;> ext <;> simp [flatSegPt, sub2, add2, smul2] <;> ring
          rw [heq]
          have h2 : dot2 (smul2 (t - (if isEnd then subT1 s else subT0 s)) (dTen j))
              (smul2 (t - (if isEnd then subT1 s else subT0 s)) (dTen j)) ≤ (tIn + 11 / 10000000) ^ 2 := by
            have : dot2 (smul2 (t - (if isEnd then subT1 s else subT0 s)) (dTen j))
                (smul2 (t - (if isEnd then subT1 s else subT0 s)) (dTen j)) = (t - (if isEnd then subT1 s else subT0 s)) ^ 2 := by
              dsimp [dot2, smul2] at hdu ⊢; linear_combination (t - (if isEnd then subT1 s else subT0 s)) ^ 2 * hdu
            rw [this]; rw [abs_le] at hdt; nlinarith
          exact (dot2_add_sq_lt _ _ (ra := 1 / 1000000) (rb := tIn + 11 / 10000000) (by norm_num) (by norm_num [tIn]) (segA_err_sq j) h2).trans_eq (by ring)
        rw [hsj] at hc
        have hd_k : dot2 (sub2 (xy3 q.val) (allDiskCtr k)) (sub2 (xy3 q.val) (allDiskCtr k)) < rB ^ 2 := by
          have h1 := dot2_sub_triangle (xy3 q.val) (add2 (segAQ j) (smul2 (if isEnd then subT1 s else subT0 s) (dTen j))) (allDiskCtr k)
            (R := tIn + 21 / 10000000) (δ := 2 / 10000) (by norm_num [tIn]) (by norm_num) hsh hc.le
          dsimp [rB, tIn] at h1 ⊢; linarith
        by_cases hk : k.val < 10
        · let b : Fin 10 := ⟨k.val, hk⟩
          have hctr : allDiskCtr k = BCtr b := by simp [allDiskCtr, hk, b]
          refine ⟨.bend b, by rw [hctr] at hd_k; exact hd_k, ?_⟩
          have hjb : j = b ∨ j = next10 b := by
            by_contra hno; push_neg at hno
            have hni : if hk' : k.val < 10 then j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % 10
                       else j ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ j ≠ crossUn ⟨k.val - 10, by omega⟩ := by
              simp only [hk, ↓reduceDIte]; exact ⟨fun h => hno.1 (Fin.ext h), fun h => hno.2 (Fin.ext h)⟩
            exact disk_avoids_other_flat_curtain k j hni hd_k ht hxy
          rcases hjb with hjb | hjb
          · rw [hjb] at ht hxy hzlt
            have hs_le : bendS b (xy3 q.val) ≤ 0 := by
              rw [hxy, bendS_eq_flat, segB_eq_add_len]
              have : sub2 (flatSegPt b t) (flatSegPt b (segLen b)) = smul2 (t - segLen b) (dTen b) := by
                ext <;> simp [flatSegPt, sub2, add2, smul2] <;> ring
              rw [this]; have : dot2 (smul2 (t - segLen b) (dTen b)) (tanZ b.val) / kSlopeTen b = (t - segLen b) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) := by dsimp [dot2, smul2]; ring
              rw [this]; nlinarith [(bendS_ds_pos b).1, ht.2]
            rw [bendCurveZ_of_le_zero b hs_le]; exact hzlt
          · rw [hjb] at ht hxy hzlt
            have hs_ge : wiTen b ≤ bendS b (xy3 q.val) := by
              rw [hxy]; suffices 0 ≤ bendS b (flatSegPt (next10 b) t) - wiTen b by linarith
              rw [bendS_sub_wi_eq_next]
              have : sub2 (flatSegPt (next10 b) t) (segA (next10 b)) = smul2 t (dTen (next10 b)) := by
                ext <;> simp [flatSegPt, sub2, add2, smul2]
              rw [this]; have : dot2 (smul2 t (dTen (next10 b))) (tanZ b.val) / kSlopeTen b = t * (dot2 (dTen (next10 b)) (tanZ b.val) / kSlopeTen b) := by dsimp [dot2, smul2]; ring
              rw [this]; nlinarith [(bendS_ds_pos b).2.1, ht.1]
            rw [bendCurveZ_of_wi_le b hs_ge]; exact hzlt
        · let m : Fin 5 := ⟨k.val - 10, by omega⟩
          have hctr : allDiskCtr k = XCtr m := by simp [allDiskCtr, hk, m]
          have hdx : dot2 (sub2 (xy3 q.val) (XCtr m)) (sub2 (xy3 q.val) (XCtr m)) < rX ^ 2 := by
            rw [hctr] at hd_k; exact hd_k
          have hjm : j = crossOv m ∨ j = crossUn m := by
            by_contra hno; push_neg at hno
            have hni : if hk' : k.val < 10 then j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % 10
                       else j ≠ crossOv ⟨k.val - 10, by omega⟩ ∧ j ≠ crossUn ⟨k.val - 10, by omega⟩ := by
              simp only [hk, ↓reduceDIte]; exact hno
            exact disk_avoids_other_flat_curtain k j hni hd_k ht hxy
          by_cases hzl : q.val.2.2 < hScale * (zTen (crossUn m) : ℝ)
          · exact ⟨.crossLo m, hdx, hzl⟩
          · push_neg at hzl
            rcases hjm with hjm | hjm
            · rw [hjm] at hzlt hxy
              refine ⟨.crossHi m, hdx, hzlt, ?_⟩
              by_cases hzg : hScale * (zTen (crossUn m) : ℝ) < q.val.2.2
              · left; exact hzg
              · right; intro hfs0
                have hzeq : q.val.2.2 = hScale * (zTen (crossUn m) : ℝ) := le_antisymm (not_lt.mp hzg) hzl
                have hseg := cross_pt_in_seg m false hdx hfs0
                have hv := orthonormal_decomp (crossUn m) (xy3 q.val); rw [hfs0] at hv
                exact q.prop (flatCurtain_of_mem_flat ⟨_, hseg, by simpa [xy3, smul2, add2] using congrArg Prod.fst hv,
                  by simpa [xy3, smul2, add2] using congrArg Prod.snd hv, hzeq⟩)
            · rw [hjm] at hzlt; linarith
      have hin_flat : ∀ s : Fin 20, subPiece s = j → subT0 s + tIn < t → t < subT1 s - tIn →
          ∃ c : Chart, q ∈ chartU c := fun s hs h1 h2 =>
        ⟨.flat s, by rw [hs, hxy, dot2_flatSegPt_sub_segA]; exact h1,
          by rw [hs, hxy, dot2_flatSegPt_sub_segA]; exact h2,
          by rw [hs, hxy, flatSide_flatSegPt]; simp; norm_num [wF],
          by rw [hs]; exact hzlt⟩
      have htu : t ∈ Set.Icc (0 : ℝ) (segLenQ j + 1 / 10000000) := ⟨ht.1, by dsimp [epsSeg] at hlen_j; linarith [ht.2]⟩
      rcases subT_partition j t ht.1 (by dsimp [epsSeg] at hlen_j; linarith [ht.2]) with ⟨s, hs, h1, h2⟩ | ⟨s, hs, hl | hr⟩
      · exact hin_flat s hs h1 h2
      · exact hcap_in s false hs (by simpa using hl)
      · exact hcap_in s true hs (by simpa using hr)
    · obtain ⟨b, u, hu, hx, hy, hz⟩ := Set.mem_iUnion.mp hm
      refine ⟨.bend b, ?_, ?_⟩
      · rw [show xy3 q.val = bendPt b u from Prod.ext hx hy]
        exact lt_trans (bendPt_near_BCtr b hu) (by norm_num [rB])
      · rw [show xy3 q.val = bendPt b u from Prod.ext hx hy, bendCurveZ_bendPt]
        by_contra hge; push_neg at hge
        exact q.prop (bendCurtain_of_mem_bend ⟨u, hu, hx, hy, le_antisymm hz hge⟩)
  · exact ⟨.free, hm⟩

/-! ### Cocycle identity `chartG_coc` and local constancy `chartG_loc` -/

lemma chartG_flat_bend_free (s : Fin 20) (b : Fin 10) {q : K0C}
    (hs : q ∈ chartU (.flat s)) (hb : q ∈ chartU (.bend b)) (hf : q ∈ chartU .free) :
    chartPhi (.bend b) q.val * gFlatBend s b = chartPhi (.flat s) q.val := by
  by_cases h1 : s = bendLeftSub b
  · subst h1
    have hfs_ne : flatSide b (xy3 q.val) ≠ 0 := by
      have := (flat_allCurtains_iff (bendLeftSub b) hs).not.mp hf
      rwa [subPiece_bendLeft] at this
    have hs_lt : bendS b (xy3 q.val) < 0 := by
      have hup := hs.2.1; rw [subPiece_bendLeft] at hup
      have htv := (subT_valid (bendLeftSub b)).2.2; rw [subPiece_bendLeft] at htv
      have hl := (segA_approx_and_len.1 b).2.2.2.2; rw [abs_lt] at hl
      have hv := orthonormal_decomp b (xy3 q.val); have hds := bendS_ds_pos b
      rw [bendS_eq_flat]
      have hsub : sub2 (xy3 q.val) (segB b) = add2 (smul2 (dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) - segLen b) (dTen b))
          (smul2 (flatSide b (xy3 q.val)) (nTen b)) := by
        rw [segB_eq_add_len]; ext
        · have := congrArg Prod.fst hv; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
        · have := congrArg Prod.snd hv; dsimp [flatSegPt, sub2, add2, smul2] at this ⊢; linarith
      rw [hsub]; have hlin : dot2 (add2 (smul2 (dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) - segLen b) (dTen b)) (smul2 (flatSide b (xy3 q.val)) (nTen b))) (tanZ b.val) / kSlopeTen b =
          (dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) - segLen b) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) +
          flatSide b (xy3 q.val) * (dot2 (nTen b) (tanZ b.val) / kSlopeTen b) := by dsimp [dot2, add2, smul2]; ring
      rw [hlin]
      have he : |flatSide b (xy3 q.val)| < wF := by have := hs.2.2.1; rwa [subPiece_bendLeft] at this
      have h2 : flatSide b (xy3 q.val) * (dot2 (nTen b) (tanZ b.val) / kSlopeTen b) ≤ wF * |dot2 (nTen b) (tanZ b.val) / kSlopeTen b| := by
        have hm : |flatSide b (xy3 q.val)| * |dot2 (nTen b) (tanZ b.val) / kSlopeTen b| ≤ wF * |dot2 (nTen b) (tanZ b.val) / kSlopeTen b| :=
          mul_le_mul_of_nonneg_right he.le (abs_nonneg _)
        exact (le_abs_self _).trans (by rw [abs_mul]; exact hm)
      have hdt : dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) < segLen b - 19 / 100000 := by
        dsimp [tIn, epsSeg] at hup htv hl; linarith
      have h1 : (dot2 (sub2 (xy3 q.val) (segA b)) (dTen b) - segLen b) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) < -(19 / 100000 : ℝ) * (dot2 (dTen b) (tanZ b.val) / kSlopeTen b) := by
        nlinarith [hds.1]
      linarith [hds.2.2.2.2.1]
    have hbs := bendSide_of_s_le_zero b hs_lt.le
    have hcs := (bendCoeff_signs b).1
    dsimp [chartPhi, gFlatBend]
    rw [if_pos rfl, subPiece_bendLeft, subCol_bendLeft, hbs]
    have hpm : permOf (bendCol b) (bendCoeffL b * flatSide b (xy3 q.val)) =
        permOf (bendCol b) (flatSide b (xy3 q.val)) * sgnPerm (bendSgnL b) (bendCol b) := by
      cases hsg : bendSgnL b
      · have hneg : bendCoeffL b < 0 := by simpa [hsg] using hcs
        have : permOf (bendCol b) (bendCoeffL b * flatSide b (xy3 q.val)) = permOf (bendCol b) (-flatSide b (xy3 q.val)) := by
          unfold permOf
          have : 0 < bendCoeffL b * flatSide b (xy3 q.val) ↔ 0 < -flatSide b (xy3 q.val) := by
            constructor <;> intro h <;> nlinarith
          simp [this]
        rw [this, permOf_neg _ hfs_ne]; simp [sgnPerm]
      · have hpos : 0 < bendCoeffL b := by simpa [hsg] using hcs
        have : permOf (bendCol b) (bendCoeffL b * flatSide b (xy3 q.val)) = permOf (bendCol b) (flatSide b (xy3 q.val)) := by
          unfold permOf
          have : 0 < bendCoeffL b * flatSide b (xy3 q.val) ↔ 0 < flatSide b (xy3 q.val) := by
            constructor <;> intro h <;> nlinarith
          simp [this]
        rw [this]; simp [sgnPerm]
    rw [hpm, mul_assoc, sgnPerm_mul_self, mul_one]
  · by_cases h2 : s = bendRightSub b
    · subst h2
      have hne_lr : bendRightSub b ≠ bendLeftSub b := by fin_cases b <;> decide
      have hfs_ne : flatSide (next10 b) (xy3 q.val) ≠ 0 := by
        have := (flat_allCurtains_iff (bendRightSub b) hs).not.mp hf
        rwa [subPiece_bendRight] at this
      have hs_gt : wiTen b < bendS b (xy3 q.val) := by
        have hlo := hs.1; rw [subPiece_bendRight] at hlo
        have htv := (subT_valid (bendRightSub b)).1
        exact bendS_on_right_flat_gt b (by linarith) (by have := hs.2.2.1; rwa [subPiece_bendRight] at this)
      have hbs := bendSide_of_wi_le b hs_gt.le
      have hcs := (bendCoeff_signs b).2
      dsimp [chartPhi, gFlatBend]
      rw [if_neg hne_lr, if_pos rfl, subPiece_bendRight, subCol_bendRight, hbs]
      have hpm : permOf (bendCol b) (bendCoeffR b * flatSide (next10 b) (xy3 q.val)) =
          permOf (bendCol b) (flatSide (next10 b) (xy3 q.val)) * sgnPerm (!bendSgnL b) (bendCol b) := by
        cases hsg : bendSgnL b
        · have hpos : 0 < bendCoeffR b := by simpa [hsg] using hcs
          have : permOf (bendCol b) (bendCoeffR b * flatSide (next10 b) (xy3 q.val)) = permOf (bendCol b) (flatSide (next10 b) (xy3 q.val)) := by
            unfold permOf; simp [show 0 < bendCoeffR b * flatSide (next10 b) (xy3 q.val) ↔ 0 < flatSide (next10 b) (xy3 q.val) from ⟨fun h => by nlinarith, fun h => by nlinarith⟩]
          rw [this]; simp [sgnPerm]
        · have hneg : bendCoeffR b < 0 := by simpa [hsg] using hcs
          have : permOf (bendCol b) (bendCoeffR b * flatSide (next10 b) (xy3 q.val)) = permOf (bendCol b) (-flatSide (next10 b) (xy3 q.val)) := by
            unfold permOf; simp [show 0 < bendCoeffR b * flatSide (next10 b) (xy3 q.val) ↔ 0 < -flatSide (next10 b) (xy3 q.val) from ⟨fun h => by nlinarith, fun h => by nlinarith⟩]
          rw [this, permOf_neg _ hfs_ne]; simp [sgnPerm]
      rw [hpm, mul_assoc, sgnPerm_mul_self, mul_one]
    · exact (flat_bend_disjoint s b h1 h2 hs hb).elim

lemma chartG_flat_crossHi_free (s : Fin 20) (m : Fin 5) {q : K0C}
    (hs : q ∈ chartU (.flat s)) (hh : q ∈ chartU (.crossHi m)) (hf : q ∈ chartU .free) :
    chartPhi (.crossHi m) q.val * gFlatCrossHi s m q.val = chartPhi (.flat s) q.val := by
  have hd := cross_arms_distinct m
  have hpc := subPiece_cross m; have hco := subCol_crossOv m; have hcu := subCol_crossUn m
  have hsg := cross_arm_flatSide_sign m s hs
  have hov_ne : flatSide (crossOv m) (xy3 q.val) ≠ 0 := (crossHi_allCurtains_iff m hh).not.mp hf
  by_cases h1 : s = crossOvA m
  · subst h1
    simp only [chartPhi, gFlatCrossHi, true_or, ↓reduceIte, hpc.1, hco.1]
    rw [permOf_mul_sgn _ hov_ne, mul_assoc, sgnPerm_mul_self, mul_one]
  · by_cases h2 : s = crossOvB m
    · subst h2
      simp only [chartPhi, gFlatCrossHi, or_true, ↓reduceIte, hpc.2.1, hco.2]
      rw [permOf_mul_sgn _ hov_ne, mul_assoc, sgnPerm_mul_self, mul_one]
    · by_cases h3 : s = crossUnA m
      · subst h3
        have hpos : 0 < if crossArmSgnUnA m then flatSide (crossOv m) (xy3 q.val) else -flatSide (crossOv m) (xy3 q.val) := by
          have := hsg.2.2.1 rfl; cases hsb : crossArmSgnUnA m <;> simp [hsb] at this ⊢ <;> linarith
        simp only [chartPhi, gFlatCrossHi, hd.2.1.symm, hd.2.2.2.1.symm, or_self, ↓reduceIte, hpc.2.2.1, hcu.1]
        simp [permOf, hpos]
      · by_cases h4 : s = crossUnB m
        · subst h4
          have hneg : ¬ (0 < if crossArmSgnUnA m then flatSide (crossOv m) (xy3 q.val) else -flatSide (crossOv m) (xy3 q.val)) := by
            have := hsg.2.2.2 rfl; cases hsb : crossArmSgnUnA m <;> simp [hsb] at this ⊢ <;> linarith
          have hun_ne : flatSide (crossUn m) (xy3 q.val) ≠ 0 := by
            have := (flat_allCurtains_iff (crossUnB m) hs).not.mp hf; rwa [hpc.2.2.2] at this
          simp only [chartPhi, gFlatCrossHi, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, or_self, ↓reduceIte, hpc.2.2.2, hcu.2]
          simp only [permOf, hneg, ↓reduceIte, ← mul_assoc, foxTau_mul_self, one_mul]
        · exact (flat_cross_disjoint s m h1 h2 h3 h4 hs hh.1).elim

lemma chartG_flat_crossLo_free (s : Fin 20) (m : Fin 5) {q : K0C}
    (hs : q ∈ chartU (.flat s)) (hl : q ∈ chartU (.crossLo m)) (hf : q ∈ chartU .free) :
    chartPhi (.crossLo m) q.val * gFlatCrossLo s m = chartPhi (.flat s) q.val := by
  have hd := cross_arms_distinct m
  have hpc := subPiece_cross m; have hco := subCol_crossOv m; have hcu := subCol_crossUn m
  have hsg := cross_arm_flatSide_sign m s hs
  have hov_ne : flatSide (crossOv m) (xy3 q.val) ≠ 0 := fun h0 => hf ((crossLo_allCurtains_iff m hl).mpr (Or.inl h0))
  by_cases h1 : s = crossOvA m
  · subst h1
    have hun_neg : ¬ (0 < flatSide (crossUn m) (xy3 q.val)) := not_lt.mpr (hsg.1 rfl).le
    simp only [chartPhi, gFlatCrossLo, ↓reduceIte, hpc.1, hco.1]
    have hpu : permOf (crossUnBefore m) (flatSide (crossUn m) (xy3 q.val)) = foxTau (crossUnBefore m) := by
      simp [permOf, hun_neg]
    rw [hpu]
    rw [show permOf (crossOvCol m) (if crossArmSgnUnA m then flatSide (crossOv m) (xy3 q.val) else -flatSide (crossOv m) (xy3 q.val)) * foxTau (crossUnBefore m) *
        (foxTau (crossUnBefore m) * sgnPerm (crossArmSgnUnA m) (crossOvCol m)) =
        permOf (crossOvCol m) (if crossArmSgnUnA m then flatSide (crossOv m) (xy3 q.val) else -flatSide (crossOv m) (xy3 q.val)) *
        (foxTau (crossUnBefore m) * foxTau (crossUnBefore m)) * sgnPerm (crossArmSgnUnA m) (crossOvCol m) by group]
    rw [foxTau_mul_self, mul_one, permOf_mul_sgn _ hov_ne, mul_assoc, sgnPerm_mul_self, mul_one]
  · by_cases h2 : s = crossOvB m
    · subst h2
      have hun_pos : 0 < flatSide (crossUn m) (xy3 q.val) := hsg.2.1 rfl
      simp only [chartPhi, gFlatCrossLo, hd.1.symm, ↓reduceIte, hpc.2.1, hco.2]
      have hpu : permOf (crossUnBefore m) (flatSide (crossUn m) (xy3 q.val)) = 1 := by
        simp [permOf, hun_pos]
      rw [hpu, mul_one, permOf_mul_sgn _ hov_ne, mul_assoc, sgnPerm_mul_self, mul_one]
    · by_cases h3 : s = crossUnA m
      · subst h3
        have hpos : 0 < if crossArmSgnUnA m then flatSide (crossOv m) (xy3 q.val) else -flatSide (crossOv m) (xy3 q.val) := by
          have := hsg.2.2.1 rfl; cases hsb : crossArmSgnUnA m <;> simp [hsb] at this ⊢ <;> linarith
        simp only [chartPhi, gFlatCrossLo, hd.2.1.symm, hd.2.2.2.1.symm, ↓reduceIte, hpc.2.2.1, hcu.1, mul_one]
        simp [permOf, hpos]
      · by_cases h4 : s = crossUnB m
        · subst h4
          have hneg : ¬ (0 < if crossArmSgnUnA m then flatSide (crossOv m) (xy3 q.val) else -flatSide (crossOv m) (xy3 q.val)) := by
            have := hsg.2.2.2 rfl; cases hsb : crossArmSgnUnA m <;> simp [hsb] at this ⊢ <;> linarith
          simp only [chartPhi, gFlatCrossLo, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, ↓reduceIte, hpc.2.2.2, hcu.2]
          unfold permOf; simp only [hneg, ↓reduceIte]
          split_ifs
          · rw [mul_one, foxTau_mul_self]
          · rw [cross_fox_eq, mul_assoc, foxTau_mul_self, mul_one]
        · exact (flat_cross_disjoint s m h1 h2 h3 h4 hs hl.1).elim

lemma chartG_flat_crossHi_crossLo (s : Fin 20) (m : Fin 5) {q : K0C}
    (hs : q ∈ chartU (.flat s)) (hh : q ∈ chartU (.crossHi m)) (hl : q ∈ chartU (.crossLo m)) :
    permOf (crossUnBefore m) (flatSide (crossUn m) (xy3 q.val)) * gFlatCrossHi s m q.val = gFlatCrossLo s m := by
  have hd := cross_arms_distinct m
  have hsg := cross_arm_flatSide_sign m s hs
  by_cases h1 : s = crossOvA m
  · subst h1
    have hneg : ¬ (0 < flatSide (crossUn m) (xy3 q.val)) := not_lt.mpr (hsg.1 rfl).le
    simp [gFlatCrossHi, gFlatCrossLo, permOf, hneg]
  · by_cases h2 : s = crossOvB m
    · subst h2
      have hpos : 0 < flatSide (crossUn m) (xy3 q.val) := hsg.2.1 rfl
      simp [gFlatCrossHi, gFlatCrossLo, hd.1.symm, permOf, hpos]
    · by_cases h3 : s = crossUnA m
      · subst h3
        simp [gFlatCrossHi, gFlatCrossLo, hd.2.1.symm, hd.2.2.2.1.symm, permOf_mul_self]
      · by_cases h4 : s = crossUnB m
        · subst h4
          simp only [gFlatCrossHi, gFlatCrossLo, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, or_self, ↓reduceIte]
          unfold permOf; split_ifs
          · simp
          · rw [← mul_assoc, cross_fox_eq', mul_assoc, foxTau_mul_self, mul_one]
        · exact (flat_cross_disjoint s m h1 h2 h3 h4 hs hh.1).elim

/-- Any cyclic group triple `{i, j, k}` satisfies the cocycle relation in all 6 permutations once one holds. -/
lemma coc_of_symm {a b c : Equiv.Perm (Fin 3)} (h : b * a = c) :
    b * a = c ∧ c⁻¹ * b = a⁻¹ ∧ a * c⁻¹ = b⁻¹ ∧ a⁻¹ * b⁻¹ = c⁻¹ ∧ b⁻¹ * c = a ∧ c * a⁻¹ = b := by
  subst h
  refine ⟨rfl, by group, by group, by group, by group, by group⟩

lemma chartG_coc (i j k : Chart) (q : K0C) (hi : q ∈ chartU i) (hj : q ∈ chartU j) (hk : q ∈ chartU k) :
    chartG j k q.val * chartG i j q.val = chartG i k q.val := by
  by_cases hij : i = j; · subst hij; simp [chartG_id]
  by_cases hjk : j = k; · subst hjk; simp [chartG_id]
  by_cases hik : i = k; · subst hik; rw [chartG_symm i j, chartG_id, inv_mul_cancel]
  have hbb : ∀ a b : Fin 10, a ≠ b → q ∈ chartU (.bend a) → q ∈ chartU (.bend b) → False := fun a b hne ha hb =>
    disk_disjoint_open ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (fun h => hne (Fin.ext (congrArg (fun x : Fin 15 => x.val) h)))
      (by simpa [allDiskCtr, a.isLt] using ha.1) (by simpa [allDiskCtr, b.isLt] using hb.1)
  have hxx : ∀ m m' : Fin 5, m ≠ m' → dot2 (sub2 (xy3 q.val) (XCtr m)) (sub2 (xy3 q.val) (XCtr m)) < rX ^ 2 →
      dot2 (sub2 (xy3 q.val) (XCtr m')) (sub2 (xy3 q.val) (XCtr m')) < rX ^ 2 → False := fun m m' hne h1 h2 =>
    disk_disjoint_open ⟨m.val + 10, by omega⟩ ⟨m'.val + 10, by omega⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      (by simpa [allDiskCtr, rX, rB] using h1) (by simpa [allDiskCtr, rX, rB] using h2)
  have hbx : ∀ (b : Fin 10) (m : Fin 5), q ∈ chartU (.bend b) →
      dot2 (sub2 (xy3 q.val) (XCtr m)) (sub2 (xy3 q.val) (XCtr m)) < rX ^ 2 → False := fun b m hb hx =>
    disk_disjoint_open ⟨b.val, by omega⟩ ⟨m.val + 10, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (by simpa [allDiskCtr, b.isLt] using hb.1) (by simpa [allDiskCtr, rX, rB] using hx)
  have hxx_eq : ∀ m m' : Fin 5,
      dot2 (sub2 (xy3 q.val) (XCtr m)) (sub2 (xy3 q.val) (XCtr m)) < rX ^ 2 →
      dot2 (sub2 (xy3 q.val) (XCtr m')) (sub2 (xy3 q.val) (XCtr m')) < rX ^ 2 → m = m' :=
    fun m m' h1 h2 => by_contra fun hne => hxx m m' hne h1 h2
  have hfb : ∀ s b, q ∈ chartU (.flat s) → q ∈ chartU (.bend b) → q ∈ chartU .free →
      chartPhi (.bend b) q.val * gFlatBend s b = chartPhi (.flat s) q.val :=
    fun s b hs hb hf => chartG_flat_bend_free s b hs hb hf
  have hfh : ∀ s m, q ∈ chartU (.flat s) → q ∈ chartU (.crossHi m) → q ∈ chartU .free →
      chartPhi (.crossHi m) q.val * gFlatCrossHi s m q.val = chartPhi (.flat s) q.val :=
    fun s m hs hh hf => chartG_flat_crossHi_free s m hs hh hf
  have hfl : ∀ s m, q ∈ chartU (.flat s) → q ∈ chartU (.crossLo m) → q ∈ chartU .free →
      chartPhi (.crossLo m) q.val * gFlatCrossLo s m = chartPhi (.flat s) q.val :=
    fun s m hs hl hf => chartG_flat_crossLo_free s m hs hl hf
  have hhl : ∀ m, q ∈ chartU (.crossHi m) → q ∈ chartU (.crossLo m) → q ∈ chartU .free →
      chartPhi (.crossLo m) q.val * permOf (crossUnBefore m) (flatSide (crossUn m) (xy3 q.val)) = chartPhi (.crossHi m) q.val := by
    intro m _ _ _; dsimp [chartPhi]; rw [mul_assoc, permOf_mul_self, mul_one]
  have hfhl : ∀ s m, q ∈ chartU (.flat s) → q ∈ chartU (.crossHi m) → q ∈ chartU (.crossLo m) →
      permOf (crossUnBefore m) (flatSide (crossUn m) (xy3 q.val)) * gFlatCrossHi s m q.val = gFlatCrossLo s m :=
    fun s m hs hh hl => chartG_flat_crossHi_crossLo s m hs hh hl
  match i, j, k with
  | .free, .free, _ => exact (hij rfl).elim
  | _, .free, .free => exact (hjk rfl).elim
  | .free, _, .free => exact (hik rfl).elim
  | .bend a, .bend b, _ => exact (hbb a b (fun h => hij (by rw [h])) hi hj).elim
  | _, .bend a, .bend b => exact (hbb a b (fun h => hjk (by rw [h])) hj hk).elim
  | .bend a, _, .bend b => exact (hbb a b (fun h => hik (by rw [h])) hi hk).elim
  | .flat a, .flat b, _ => exact (flat_flat_disjoint a b (fun h => hij (by rw [h])) hi hj).elim
  | _, .flat a, .flat b => exact (flat_flat_disjoint a b (fun h => hjk (by rw [h])) hj hk).elim
  | .flat a, _, .flat b => exact (flat_flat_disjoint a b (fun h => hik (by rw [h])) hi hk).elim
  | .crossHi a, .crossHi b, _ => exact (hxx a b (fun h => hij (by rw [h])) hi.1 hj.1).elim
  | _, .crossHi a, .crossHi b => exact (hxx a b (fun h => hjk (by rw [h])) hj.1 hk.1).elim
  | .crossHi a, _, .crossHi b => exact (hxx a b (fun h => hik (by rw [h])) hi.1 hk.1).elim
  | .crossLo a, .crossLo b, _ => exact (hxx a b (fun h => hij (by rw [h])) hi.1 hj.1).elim
  | _, .crossLo a, .crossLo b => exact (hxx a b (fun h => hjk (by rw [h])) hj.1 hk.1).elim
  | .crossLo a, _, .crossLo b => exact (hxx a b (fun h => hik (by rw [h])) hi.1 hk.1).elim
  | .bend b, .crossHi m, _ => exact (hbx b m hi hj.1).elim
  | .bend b, .crossLo m, _ => exact (hbx b m hi hj.1).elim
  | .crossHi m, .bend b, _ => exact (hbx b m hj hi.1).elim
  | .crossLo m, .bend b, _ => exact (hbx b m hj hi.1).elim
  | .bend b, _, .crossHi m => exact (hbx b m hi hk.1).elim
  | .bend b, _, .crossLo m => exact (hbx b m hi hk.1).elim
  | .crossHi m, _, .bend b => exact (hbx b m hk hi.1).elim
  | .crossLo m, _, .bend b => exact (hbx b m hk hi.1).elim
  | _, .bend b, .crossHi m => exact (hbx b m hj hk.1).elim
  | _, .bend b, .crossLo m => exact (hbx b m hj hk.1).elim
  | _, .crossHi m, .bend b => exact (hbx b m hk hj.1).elim
  | _, .crossLo m, .bend b => exact (hbx b m hk hj.1).elim
  -- {free, flat s, bend b}
  | .flat s, .bend b, .free => simpa [chartG] using (coc_of_symm (hfb s b hi hj hk)).1
  | .bend b, .free, .flat s => simpa [chartG] using (coc_of_symm (hfb s b hk hi hj)).2.1
  | .free, .flat s, .bend b => simpa [chartG] using (coc_of_symm (hfb s b hj hk hi)).2.2.1
  | .free, .bend b, .flat s => simpa [chartG] using (coc_of_symm (hfb s b hk hj hi)).2.2.2.1
  | .flat s, .free, .bend b => simpa [chartG] using (coc_of_symm (hfb s b hi hk hj)).2.2.2.2.1
  | .bend b, .flat s, .free => simpa [chartG] using (coc_of_symm (hfb s b hj hi hk)).2.2.2.2.2
  -- {free, flat s, crossHi m}
  | .flat s, .crossHi m, .free => simpa [chartG] using (coc_of_symm (hfh s m hi hj hk)).1
  | .crossHi m, .free, .flat s => simpa [chartG] using (coc_of_symm (hfh s m hk hi hj)).2.1
  | .free, .flat s, .crossHi m => simpa [chartG] using (coc_of_symm (hfh s m hj hk hi)).2.2.1
  | .free, .crossHi m, .flat s => simpa [chartG] using (coc_of_symm (hfh s m hk hj hi)).2.2.2.1
  | .flat s, .free, .crossHi m => simpa [chartG] using (coc_of_symm (hfh s m hi hk hj)).2.2.2.2.1
  | .crossHi m, .flat s, .free => simpa [chartG] using (coc_of_symm (hfh s m hj hi hk)).2.2.2.2.2
  -- {free, flat s, crossLo m}
  | .flat s, .crossLo m, .free => simpa [chartG] using (coc_of_symm (hfl s m hi hj hk)).1
  | .crossLo m, .free, .flat s => simpa [chartG] using (coc_of_symm (hfl s m hk hi hj)).2.1
  | .free, .flat s, .crossLo m => simpa [chartG] using (coc_of_symm (hfl s m hj hk hi)).2.2.1
  | .free, .crossLo m, .flat s => simpa [chartG] using (coc_of_symm (hfl s m hk hj hi)).2.2.2.1
  | .flat s, .free, .crossLo m => simpa [chartG] using (coc_of_symm (hfl s m hi hk hj)).2.2.2.2.1
  | .crossLo m, .flat s, .free => simpa [chartG] using (coc_of_symm (hfl s m hj hi hk)).2.2.2.2.2
  -- {free, crossHi m, crossLo m}
  | .crossHi m, .crossLo m', .free =>
    have hm := hxx_eq m m' hi.1 hj.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hhl m hi hj hk)).1
  | .crossLo m', .free, .crossHi m =>
    have hm := hxx_eq m m' hk.1 hi.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hhl m hk hi hj)).2.1
  | .free, .crossHi m, .crossLo m' =>
    have hm := hxx_eq m m' hj.1 hk.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hhl m hj hk hi)).2.2.1
  | .free, .crossLo m', .crossHi m =>
    have hm := hxx_eq m m' hk.1 hj.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hhl m hk hj hi)).2.2.2.1
  | .crossHi m, .free, .crossLo m' =>
    have hm := hxx_eq m m' hi.1 hk.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hhl m hi hk hj)).2.2.2.2.1
  | .crossLo m', .crossHi m, .free =>
    have hm := hxx_eq m m' hj.1 hi.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hhl m hj hi hk)).2.2.2.2.2
  -- {flat s, crossHi m, crossLo m}
  | .flat s, .crossHi m, .crossLo m' =>
    have hm := hxx_eq m m' hj.1 hk.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hfhl s m hi hj hk)).1
  | .crossHi m, .crossLo m', .flat s =>
    have hm := hxx_eq m m' hi.1 hj.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hfhl s m hk hi hj)).2.1
  | .crossLo m', .flat s, .crossHi m =>
    have hm := hxx_eq m m' hk.1 hi.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hfhl s m hj hk hi)).2.2.1
  | .crossLo m', .crossHi m, .flat s =>
    have hm := hxx_eq m m' hj.1 hi.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hfhl s m hk hj hi)).2.2.2.1
  | .flat s, .crossLo m', .crossHi m =>
    have hm := hxx_eq m m' hk.1 hj.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hfhl s m hi hk hj)).2.2.2.2.1
  | .crossHi m, .flat s, .crossLo m' =>
    have hm := hxx_eq m m' hi.1 hk.1; subst hm; simpa [chartG, permOf_inv] using (coc_of_symm (hfhl s m hj hi hk)).2.2.2.2.2

lemma chartG_loc (i j : Chart) (q : K0C) (hi : q ∈ chartU i) (hj : q ∈ chartU j) :
    ∃ V, IsOpen V ∧ q ∈ V ∧ V ⊆ chartU i ∩ chartU j ∧ ∀ y ∈ V, chartG i j y.val = chartG i j q.val := by
  have hxy : Continuous (fun y : K0C => xy3 y.val) := by
    unfold xy3; exact (continuous_fst.comp continuous_subtype_val).prodMk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have hfs_c : ∀ p : Fin 10, Continuous (fun y : K0C => flatSide p (xy3 y.val)) := fun p => by
    unfold flatSide dot2 sub2; fun_prop
  have hbs_c : ∀ b : Fin 10, Continuous (fun y : K0C => bendSide b (xy3 y.val)) := fun b => by
    unfold bendSide bendS dot2 sub2; exact (by fun_prop : Continuous _).sub (continuous_const.mul (contDiff_profX.continuous.comp (by fun_prop)))
  have hperm_loc : ∀ (c : Fin 3) (f : K0C → ℝ), Continuous f → f q ≠ 0 →
      ∃ W, IsOpen W ∧ q ∈ W ∧ ∀ y ∈ W, permOf c (f y) = permOf c (f q) := by
    intro c f hf hne
    by_cases hp : 0 < f q
    · refine ⟨{y | 0 < f y}, isOpen_lt continuous_const hf, hp, fun y hy => by simp [permOf, hp, show 0 < f y from hy]⟩
    · have hn : f q < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
      refine ⟨{y | f y < 0}, isOpen_lt hf continuous_const, hn, fun y hy => by simp [permOf, not_lt.mpr hn.le, not_lt.mpr (show f y < 0 from hy).le]⟩
  -- For constant transitions, V = U i ∩ U j works directly!
  have hconst : (∀ y ∈ chartU i ∩ chartU j, chartG i j y.val = chartG i j q.val) →
      ∃ V, IsOpen V ∧ q ∈ V ∧ V ⊆ chartU i ∩ chartU j ∧ ∀ y ∈ V, chartG i j y.val = chartG i j q.val :=
    fun h => ⟨chartU i ∩ chartU j, (isOpen_chartU i).inter (isOpen_chartU j), ⟨hi, hj⟩, Set.Subset.rfl, h⟩
  have hphi_loc : ∀ (c : Chart), q ∈ chartU c → q ∈ chartU .free →
      ∃ W, IsOpen W ∧ q ∈ W ∧ ∀ y ∈ W, chartPhi c y.val = chartPhi c q.val := by
    intro c hc hf
    cases c with
    | free => exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩
    | bend b =>
      have hne := (bend_allCurtains_iff b hc).not.mp hf
      obtain ⟨W, hWo, hqW, hW⟩ := hperm_loc (bendCol b) (fun y => bendSide b (xy3 y.val)) (hbs_c b) hne
      exact ⟨W, hWo, hqW, hW⟩
    | flat s =>
      have hne := (flat_allCurtains_iff s hc).not.mp hf
      obtain ⟨W, hWo, hqW, hW⟩ := hperm_loc (subCol s) (fun y => flatSide (subPiece s) (xy3 y.val)) (hfs_c (subPiece s)) hne
      exact ⟨W, hWo, hqW, hW⟩
    | crossHi m =>
      have hne := (crossHi_allCurtains_iff m hc).not.mp hf
      have hf_c : Continuous (fun y : K0C => if crossArmSgnUnA m then flatSide (crossOv m) (xy3 y.val) else -flatSide (crossOv m) (xy3 y.val)) := by
        cases crossArmSgnUnA m <;> [exact (hfs_c (crossOv m)).neg; exact hfs_c (crossOv m)]
      have hne' : (if crossArmSgnUnA m then flatSide (crossOv m) (xy3 q.val) else -flatSide (crossOv m) (xy3 q.val)) ≠ 0 := by
        cases crossArmSgnUnA m <;> simp [hne]
      obtain ⟨W, hWo, hqW, hW⟩ := hperm_loc (crossOvCol m) _ hf_c hne'
      exact ⟨W, hWo, hqW, hW⟩
    | crossLo m =>
      have hne := (crossLo_allCurtains_iff m hc).not.mp hf
      push_neg at hne
      have hf_c : Continuous (fun y : K0C => if crossArmSgnUnA m then flatSide (crossOv m) (xy3 y.val) else -flatSide (crossOv m) (xy3 y.val)) := by
        cases crossArmSgnUnA m <;> [exact (hfs_c (crossOv m)).neg; exact hfs_c (crossOv m)]
      have hne1 : (if crossArmSgnUnA m then flatSide (crossOv m) (xy3 q.val) else -flatSide (crossOv m) (xy3 q.val)) ≠ 0 := by
        cases crossArmSgnUnA m <;> simp [hne.1]
      obtain ⟨W1, hW1o, hq1, hW1⟩ := hperm_loc (crossOvCol m) _ hf_c hne1
      obtain ⟨W2, hW2o, hq2, hW2⟩ := hperm_loc (crossUnBefore m) (fun y => flatSide (crossUn m) (xy3 y.val)) (hfs_c (crossUn m)) hne.2
      exact ⟨W1 ∩ W2, hW1o.inter hW2o, ⟨hq1, hq2⟩, fun y ⟨hy1, hy2⟩ => by dsimp [chartPhi]; rw [hW1 y hy1, hW2 y hy2]⟩
  cases i <;> cases j
  · exact hconst fun _ _ => rfl
  · obtain ⟨W, hWo, hqW, hW⟩ := hphi_loc _ hj hi; exact ⟨W ∩ (chartU .free ∩ chartU _), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by dsimp [chartG]; rw [hW y hy.1]⟩
  · obtain ⟨W, hWo, hqW, hW⟩ := hphi_loc _ hj hi; exact ⟨W ∩ (chartU .free ∩ chartU _), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by dsimp [chartG]; rw [hW y hy.1]⟩
  · obtain ⟨W, hWo, hqW, hW⟩ := hphi_loc _ hj hi; exact ⟨W ∩ (chartU .free ∩ chartU _), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by dsimp [chartG]; rw [hW y hy.1]⟩
  · obtain ⟨W, hWo, hqW, hW⟩ := hphi_loc _ hj hi; exact ⟨W ∩ (chartU .free ∩ chartU _), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by dsimp [chartG]; rw [hW y hy.1]⟩
  · obtain ⟨W, hWo, hqW, hW⟩ := hphi_loc _ hi hj; exact ⟨W ∩ (chartU _ ∩ chartU .free), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by dsimp [chartG]; rw [hW y hy.1]⟩
  · exact hconst fun _ _ => rfl
  · exact hconst fun _ _ => rfl
  · exact hconst fun _ _ => rfl
  · exact hconst fun _ _ => rfl
  · obtain ⟨W, hWo, hqW, hW⟩ := hphi_loc _ hi hj; exact ⟨W ∩ (chartU _ ∩ chartU .free), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by dsimp [chartG]; rw [hW y hy.1]⟩
  · exact hconst fun _ _ => rfl
  · exact hconst fun _ _ => rfl
  · -- flat s, crossHi m
    rename_i s m
    by_cases hA : s = crossUnA m
    · have hne : flatSide (crossUn m) (xy3 q.val) ≠ 0 := by
        rcases hj.2.2 with hzg | hne
        · exfalso; have hsp : subPiece s = crossUn m := by rw [hA]; exact (subPiece_cross m).2.2.1
          have hzi : q.val.2.2 < hScale * (zTen (crossUn m) : ℝ) := by rw [← hsp]; exact hi.2.2.2
          have hzl : hScale * (zTen (crossUn m) : ℝ) < hScale * (zTen (crossOv m) : ℝ) := mul_lt_mul_of_pos_left (by exact_mod_cast cross_z_lt m) hScale_pos
          linarith [hzg]
        · exact hne
      obtain ⟨W, hWo, hqW, hW⟩ := hperm_loc (crossUnBefore m) (fun y => flatSide (crossUn m) (xy3 y.val)) (hfs_c (crossUn m)) hne
      refine ⟨W ∩ (chartU (.flat s) ∩ chartU (.crossHi m)), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => ?_⟩
      have hd := cross_arms_distinct m; subst hA
      simp [chartG, gFlatCrossHi, hd.2.1.symm, hd.2.2.2.1.symm, hW y hy.1]
    · by_cases hB : s = crossUnB m
      · have hne : flatSide (crossUn m) (xy3 q.val) ≠ 0 := by
          rcases hj.2.2 with hzg | hne
          · exfalso; have hsp : subPiece s = crossUn m := by rw [hB]; exact (subPiece_cross m).2.2.2
            have hzi : q.val.2.2 < hScale * (zTen (crossUn m) : ℝ) := by rw [← hsp]; exact hi.2.2.2
            have hzl : hScale * (zTen (crossUn m) : ℝ) < hScale * (zTen (crossOv m) : ℝ) := mul_lt_mul_of_pos_left (by exact_mod_cast cross_z_lt m) hScale_pos
            linarith [hzg]
          · exact hne
        obtain ⟨W, hWo, hqW, hW⟩ := hperm_loc (crossUnAfter m) (fun y => flatSide (crossUn m) (xy3 y.val)) (hfs_c (crossUn m)) hne
        refine ⟨W ∩ (chartU (.flat s) ∩ chartU (.crossHi m)), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => ?_⟩
        have hd := cross_arms_distinct m; subst hB
        simp [chartG, gFlatCrossHi, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, hW y hy.1]
      · exact hconst fun y _ => by simp [chartG, gFlatCrossHi, hA, hB]
  · exact hconst fun _ _ => rfl
  · obtain ⟨W, hWo, hqW, hW⟩ := hphi_loc _ hi hj; exact ⟨W ∩ (chartU _ ∩ chartU .free), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by dsimp [chartG]; rw [hW y hy.1]⟩
  · exact hconst fun _ _ => rfl
  · -- crossHi m, flat s
    rename_i m s
    by_cases hA : s = crossUnA m
    · have hne : flatSide (crossUn m) (xy3 q.val) ≠ 0 := by
        rcases hi.2.2 with hzg | hne
        · have hsp : subPiece s = crossUn m := by rw [hA]; exact (subPiece_cross m).2.2.1
          have hzi := hj.2.2.2; rw [hsp] at hzi; linarith [hzg]
        · exact hne
      obtain ⟨W, hWo, hqW, hW⟩ := hperm_loc (crossUnBefore m) (fun y => flatSide (crossUn m) (xy3 y.val)) (hfs_c (crossUn m)) hne
      refine ⟨W ∩ (chartU (.crossHi m) ∩ chartU (.flat s)), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => ?_⟩
      have hd := cross_arms_distinct m; subst hA
      simp [chartG, gFlatCrossHi, hd.2.1.symm, hd.2.2.2.1.symm, hW y hy.1]
    · by_cases hB : s = crossUnB m
      · have hne : flatSide (crossUn m) (xy3 q.val) ≠ 0 := by
          rcases hi.2.2 with hzg | hne
          · have hsp : subPiece s = crossUn m := by rw [hB]; exact (subPiece_cross m).2.2.2
            have hzi := hj.2.2.2; rw [hsp] at hzi; linarith [hzg]
          · exact hne
        obtain ⟨W, hWo, hqW, hW⟩ := hperm_loc (crossUnAfter m) (fun y => flatSide (crossUn m) (xy3 y.val)) (hfs_c (crossUn m)) hne
        refine ⟨W ∩ (chartU (.crossHi m) ∩ chartU (.flat s)), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => ?_⟩
        have hd := cross_arms_distinct m; subst hB
        simp [chartG, gFlatCrossHi, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, hW y hy.1]
      · exact hconst fun y _ => by simp [chartG, gFlatCrossHi, hA, hB]
  · exact hconst fun _ _ => rfl
  · -- crossHi m, crossLo m'
    rename_i m m'
    by_cases hm : m = m'
    · subst hm
      have hne : flatSide (crossUn m) (xy3 q.val) ≠ 0 := by
        rcases hi.2.2 with hzg | hne
        · linarith [hj.2]
        · exact hne
      obtain ⟨W, hWo, hqW, hW⟩ := hperm_loc (crossUnBefore m) (fun y => flatSide (crossUn m) (xy3 y.val)) (hfs_c (crossUn m)) hne
      exact ⟨W ∩ (chartU (.crossHi m) ∩ chartU (.crossLo m)), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by simp [chartG, hW y hy.1]⟩
    · exact hconst fun _ _ => by simp [chartG, hm]
  · obtain ⟨W, hWo, hqW, hW⟩ := hphi_loc _ hi hj; exact ⟨W ∩ (chartU _ ∩ chartU .free), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by dsimp [chartG]; rw [hW y hy.1]⟩
  · exact hconst fun _ _ => rfl
  · exact hconst fun _ _ => rfl
  · -- crossLo m, crossHi m'
    rename_i m m'
    by_cases hm : m = m'
    · subst hm
      have hne : flatSide (crossUn m) (xy3 q.val) ≠ 0 := by
        rcases hj.2.2 with hzg | hne
        · linarith [hi.2]
        · exact hne
      obtain ⟨W, hWo, hqW, hW⟩ := hperm_loc (crossUnBefore m) (fun y => flatSide (crossUn m) (xy3 y.val)) (hfs_c (crossUn m)) hne
      exact ⟨W ∩ (chartU (.crossLo m) ∩ chartU (.crossHi m)), hWo.inter ((isOpen_chartU _).inter (isOpen_chartU _)), ⟨hqW, hi, hj⟩, Set.inter_subset_right, fun y hy => by simp [chartG, hW y hy.1]⟩
    · exact hconst fun _ _ => by simp [chartG, hm]
  · exact hconst fun _ _ => rfl

def fox3Cocycle : CocycleData K0C Chart where
  U := chartU
  hopen := isOpen_chartU
  hcover := chartU_cover
  g := fun i j q => chartG i j q.val
  hid := fun i q _ => chartG_id i q.val
  hcoc := chartG_coc
  hloc := chartG_loc

theorem fox3_isCoveringMap : IsCoveringMap (cocycleProj fox3Cocycle) :=
  cocycle_isCoveringMap fox3Cocycle

/-! ### Meridian loops `γ₁, γ₂`, non-commuting monodromy, and `not_isUnknotted_mobiusF` -/

/-- Every point with `5 * hScale < p.2.2` lies outside `allCurtains`. -/
lemma not_mem_allCurtains_of_z_gt {p : ℝ × ℝ × ℝ} (hz : 5 * hScale < p.2.2) :
    p ∉ allCurtains := by
  intro hm
  have hpe := profEta_pos
  have hpy_le : ∀ u : ℝ, profY u ≤ profEta := by
    intro u
    by_cases h0 : u ≤ 0; · rw [profY_of_nonpos h0]; exact hpe.le
    by_cases h1 : 1 ≤ u; · rw [profY_of_one_le h1]
    exact (profY_strictMonoOn ⟨(lt_of_not_ge h0).le, (lt_of_not_ge h1).le⟩ ⟨zero_le_one, le_rfl⟩ (lt_of_not_ge h1)).le
  rcases hm with hm | hm
  · obtain ⟨j, _, _, _, _, hzj⟩ := Set.mem_iUnion.mp hm
    have hj : (zTen j : ℝ) ≤ 4 := by
      fin_cases j <;> norm_num [zTen, zZ, zArr, show mod5 0 = 0 by decide, show mod5 1 = 1 by decide, show mod5 2 = 2 by decide, show mod5 3 = 3 by decide, show mod5 4 = 4 by decide, show mod5 5 = 0 by decide, show mod5 6 = 1 by decide, show mod5 7 = 2 by decide, show mod5 8 = 3 by decide, show mod5 9 = 4 by decide]
    nlinarith [hScale_pos]
  · obtain ⟨b, u, hu, _, _, hzb⟩ := Set.mem_iUnion.mp hm
    unfold bendZPt at hzb
    have hpy0 : 0 ≤ profY u := by
      by_cases h0 : u = 0; · subst h0; rw [profY_zero]
      exact (profY_strictMonoOn ⟨le_rfl, zero_le_one⟩ hu (lt_of_le_of_ne hu.1 (Ne.symm h0))).le.trans_eq rfl |> fun h => by
        rw [profY_zero] at h; exact h
    have hmax : bendZPt b u ≤ 4 * hScale := by
      unfold bendZPt
      have hst := hScale_step b.val
      have h1 : (zTen b : ℝ) ≤ 4 := by
        fin_cases b <;> norm_num [zTen, zZ, zArr, show mod5 0 = 0 by decide, show mod5 1 = 1 by decide, show mod5 2 = 2 by decide, show mod5 3 = 3 by decide, show mod5 4 = 4 by decide, show mod5 5 = 0 by decide, show mod5 6 = 1 by decide, show mod5 7 = 2 by decide, show mod5 8 = 3 by decide, show mod5 9 = 4 by decide]
      have h2 : (zZ ((b.val : ℤ) + 1) : ℝ) ≤ 4 := by
        fin_cases b <;> norm_num [zZ, zArr, show mod5 1 = 1 by decide, show mod5 2 = 2 by decide, show mod5 3 = 3 by decide, show mod5 4 = 4 by decide, show mod5 5 = 0 by decide, show mod5 6 = 1 by decide, show mod5 7 = 2 by decide, show mod5 8 = 3 by decide, show mod5 9 = 4 by decide, show mod5 10 = 0 by decide]
      by_cases he : 0 ≤ epsTen b
      · have hpos : 0 ≤ epsTen b * wiTen b := mul_nonneg he (wiArr_pos (mod5 b.val)).le
        have hmul : epsTen b * wiTen b * profY u ≤ epsTen b * wiTen b * profEta := mul_le_mul_of_nonneg_left (hpy_le u) hpos
        dsimp [epsTen, wiTen, zTen] at hmul ⊢
        nlinarith [hmul, hst, h2, hScale_pos]
      · have hneg : epsTen b * wiTen b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) (wiArr_pos (mod5 b.val)).le
        have hmul : epsTen b * wiTen b * profY u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpy0
        dsimp [epsTen, wiTen, zTen] at hmul ⊢
        nlinarith [hmul, h1, hScale_pos]
    unfold bendZPt at hmax; linarith [hScale_pos, hz, hzb, hmax]

lemma not_mem_K0_of_z_gt {p : ℝ × ℝ × ℝ} (hz : 5 * hScale < p.2.2) : p ∉ K0 := fun hp =>
  not_mem_allCurtains_of_z_gt hz (by
    rcases (mem_K0_iff p).mp hp with ⟨j, t, ht, hx, hy, hzj⟩ | ⟨b, u, hu, hx, hy, hzb⟩
    · left; exact Set.mem_iUnion.mpr ⟨j, t, ht, hx, hy, hzj.le⟩
    · right; exact Set.mem_iUnion.mpr ⟨b, u, hu, hx, hy, hzb.le⟩)

def seg3 (p q : ℝ × ℝ × ℝ) (t : Set.Icc (0 : ℝ) 1) : ℝ × ℝ × ℝ :=
  ((1 - t.val) * p.1 + t.val * q.1, (1 - t.val) * p.2.1 + t.val * q.2.1, (1 - t.val) * p.2.2 + t.val * q.2.2)

lemma continuous_seg3 (p q : ℝ × ℝ × ℝ) : Continuous (seg3 p q) := by
  unfold seg3; fun_prop

def segPath (p q : ℝ × ℝ × ℝ) (h : ∀ t : Set.Icc (0 : ℝ) 1, seg3 p q t ∉ K0) :
    Path (⟨p, by simpa [seg3] using h ⟨0, by simp⟩⟩ : K0C) (⟨q, by simpa [seg3] using h ⟨1, by simp⟩⟩ : K0C) where
  toFun := fun t => ⟨seg3 p q t, h t⟩
  continuous_toFun := (continuous_seg3 p q).subtype_mk _
  source' := by ext <;> simp [seg3]
  target' := by ext <;> simp [seg3]

lemma lift_stay_chart {c : Chart} {a b : K0C} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ chartU c) (s : Fin 3) :
    ∃ l : C(Set.Icc (0 : ℝ) 1, CocycleSpace fox3Cocycle),
      (∀ t, cocycleProj fox3Cocycle (l t) = γ t) ∧
      l ⟨0, by simp⟩ = cocycleMk fox3Cocycle c a (show a ∈ chartU c by rw [← γ.source]; exact hγ ⟨0, by simp⟩) s ∧
      l ⟨1, by simp⟩ = cocycleMk fox3Cocycle c b (show b ∈ chartU c by rw [← γ.target]; exact hγ ⟨1, by simp⟩) s := by
  refine ⟨⟨fun t => cocycleMk fox3Cocycle c (γ t) (hγ t) s, ?_⟩, fun _ => rfl, ?_, ?_⟩
  · unfold cocycleMk
    exact (continuous_quotient_mk'.comp (continuous_sigmaMk (i := c))).comp
      ((γ.continuous.subtype_mk hγ).prodMk continuous_const)
  · simp [cocycleMk]
  · simp [cocycleMk]

lemma free_point_of_mer_xy (isTwo : Bool) (e : ℝ) (he : |e| ≤ wF) (z : ℝ)
    (hne : e ≠ 0 ∨ hScale * (zTen (if isTwo then 7 else 1) : ℝ) < z) :
    let p := if isTwo then 7 else 1
    let P := add2 (flatSegPt p (if isTwo then merT2 else merT1)) (smul2 e (nTen p))
    (P.1, P.2, z) ∉ allCurtains := by
  intro p P hm
  have hP_near : dot2 (sub2 P (if isTwo then merP2 else merP1)) (sub2 P (if isTwo then merP2 else merP1)) < (1 / 1000 : ℝ) ^ 2 := by
    have hq := flat_pt_approx_Q p (if isTwo then merT2 else merT1) e
    have he_sq : dot2 (smul2 e (nTen p)) (smul2 e (nTen p)) ≤ wF ^ 2 := by
      have hn := dot2_nTen_unit p
      have : dot2 (smul2 e (nTen p)) (smul2 e (nTen p)) = e ^ 2 := by
        dsimp [dot2, smul2] at hn ⊢; linear_combination e ^ 2 * hn
      rw [this]; rw [abs_le] at he; nlinarith
    have hq2 : dot2 (sub2 (add2 (add2 (segAQ p) (smul2 (if isTwo then merT2 else merT1) (dTen p))) (smul2 e (nTen p)))
        (if isTwo then merP2 else merP1))
        (sub2 (add2 (add2 (segAQ p) (smul2 (if isTwo then merT2 else merT1) (dTen p))) (smul2 e (nTen p)))
        (if isTwo then merP2 else merP1)) ≤ wF ^ 2 := by
      have : sub2 (add2 (add2 (segAQ p) (smul2 (if isTwo then merT2 else merT1) (dTen p))) (smul2 e (nTen p)))
          (if isTwo then merP2 else merP1) = smul2 e (nTen p) := by
        cases isTwo <;> ext <;> simp [p, merP1, merP2, sub2, add2, smul2]
      rw [this]; exact he_sq
    have := dot2_sub_triangle P _ (if isTwo then merP2 else merP1) (by norm_num) (by norm_num [wF]) hq hq2
    dsimp [wF] at this; linarith
  rcases hm with hm | hm
  · obtain ⟨j, t, ht, hx, hy, hzj⟩ := Set.mem_iUnion.mp hm
    have hxy : P = flatSegPt j t := Prod.ext hx hy
    by_cases hjp : j = p
    · subst hjp
      have hfe : flatSide p P = e := flatSide_add_normal p _ e
      rw [hxy, flatSide_flatSegPt] at hfe
      rcases hne with h0 | hzg
      · exact h0 hfe.symm
      · linarith
    · obtain ⟨t', ht', hcl⟩ := flat_segPt_clamp_Q j ht
      have hgt := mer_avoids_other_flat isTwo j hjp t' ht'
      rw [← hxy] at hcl
      have h2 : dot2 (sub2 (add2 (segAQ j) (smul2 t' (dTen j))) (if isTwo then merP2 else merP1))
          (sub2 (add2 (segAQ j) (smul2 t' (dTen j))) (if isTwo then merP2 else merP1)) ≤ (1 / 1000 + 2 / 1000000 : ℝ) ^ 2 := by
        have := dot2_sub_triangle (add2 (segAQ j) (smul2 t' (dTen j))) P (if isTwo then merP2 else merP1)
          (R := 2 / 1000000) (δ := 1 / 1000) (by norm_num) (by norm_num) (by rw [dot2_sub_comm]; exact hcl) hP_near.le
        linarith
      nlinarith
  · obtain ⟨b, u, hu, hx, hy, _⟩ := Set.mem_iUnion.mp hm
    have hgt := mer_avoids_bends isTwo b
    have hb := bendPt_near_BCtr b hu
    rw [← Prod.ext hx hy] at hb
    have h1 := dot2_sub_triangle (BCtr b) P (if isTwo then merP2 else merP1)
      (R := rB) (δ := 1 / 1000) (by norm_num [rB]) (by norm_num) (by rw [dot2_sub_comm]; exact lt_trans hb (by norm_num [rB])) hP_near.le
    dsimp [rB] at h1; nlinarith

def basePt : ℝ × ℝ × ℝ := (0, 0, 5 * hScale + hScale)
lemma basePt_free : basePt ∉ allCurtains := not_mem_allCurtains_of_z_gt (by dsimp [basePt]; linarith [hScale_pos])
lemma basePt_K0C : basePt ∈ K0ᶜ := fun h => basePt_free (by
  rcases (mem_K0_iff basePt).mp h with ⟨j, t, ht, hx, hy, hz⟩ | ⟨b, u, hu, hx, hy, hz⟩
  · left; exact Set.mem_iUnion.mpr ⟨j, t, ht, hx, hy, hz.le⟩
  · right; exact Set.mem_iUnion.mpr ⟨b, u, hu, hx, hy, hz.le⟩)

def baseK0 : K0C := ⟨basePt, basePt_K0C⟩

private lemma lift_trans_proj {a b c : K0C} {x y z : CocycleSpace fox3Cocycle}
    (γ₁ : Path a b) (γ₂ : Path b c) (l₁ : Path x y) (l₂ : Path y z)
    (h₁ : ∀ t, cocycleProj fox3Cocycle (l₁ t) = γ₁ t)
    (h₂ : ∀ t, cocycleProj fox3Cocycle (l₂ t) = γ₂ t) :
    ∀ t, cocycleProj fox3Cocycle ((l₁.trans l₂) t) = (γ₁.trans γ₂) t := fun t => by
  rw [Path.trans_apply, Path.trans_apply]
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [dif_pos h, dif_pos h]; exact h₁ _
  · rw [dif_neg h, dif_neg h]; exact h₂ _

/-- Construct a rectangular meridian loop from `baseK0` around flat subsegment `s` (`isTwo = false` → `s=2, col=0`, `isTwo = true` → `s=12, col=1`), whose lift acts by `foxTau (subCol s)` on sheets over `baseK0`! -/
lemma meridian_lift_action (isTwo : Bool) :
    let s : Fin 20 := if isTwo then 12 else 2
    ∃ γ : Path baseK0 baseK0,
      ∀ (k : Fin 3),
        ∃ l : C(Set.Icc (0 : ℝ) 1, CocycleSpace fox3Cocycle),
          (∀ t, cocycleProj fox3Cocycle (l t) = γ t) ∧
          l ⟨0, by simp⟩ = cocycleMk fox3Cocycle .free baseK0 basePt_free k ∧
          l ⟨1, by simp⟩ = cocycleMk fox3Cocycle .free baseK0 basePt_free (foxTau (subCol s) k) := by
  intro s
  let p : Fin 10 := if isTwo then 7 else 1
  have hp_eq : subPiece s = p := by cases isTwo <;> decide
  let tm : ℝ := if isTwo then merT2 else merT1
  let e : ℝ := wF / 2
  have he_pos : 0 < e := by norm_num [e, wF]
  have he_le : |e| ≤ wF := by rw [abs_of_pos he_pos]; norm_num [e, wF]
  have hne_le : |-e| ≤ wF := by simpa using he_le
  let zHi : ℝ := 5 * hScale + hScale
  let zLo : ℝ := hScale * (zTen p : ℝ) - hScale / 2
  have hzHi_gt : 5 * hScale < zHi := by dsimp [zHi]; linarith [hScale_pos]
  have hzLo_lt : zLo < hScale * (zTen p : ℝ) := by dsimp [zLo]; linarith [hScale_pos]
  let pL : ℝ × ℝ := add2 (flatSegPt p tm) (smul2 (-e) (nTen p))
  let pR : ℝ × ℝ := add2 (flatSegPt p tm) (smul2 e (nTen p))
  let A : ℝ × ℝ × ℝ := (pL.1, pL.2, zHi)
  let B : ℝ × ℝ × ℝ := (pL.1, pL.2, zLo)
  let C : ℝ × ℝ × ℝ := (pR.1, pR.2, zLo)
  let D : ℝ × ℝ × ℝ := (pR.1, pR.2, zHi)
  have hsub_K0C : ∀ {x : ℝ × ℝ × ℝ}, x ∉ allCurtains → x ∉ K0 := fun {x} hx h => hx (by
    rcases (mem_K0_iff x).mp h with ⟨j, t, ht, hx1, hy1, hz1⟩ | ⟨b, u, hu, hx1, hy1, hz1⟩
    · left; exact Set.mem_iUnion.mpr ⟨j, t, ht, hx1, hy1, hz1.le⟩
    · right; exact Set.mem_iUnion.mpr ⟨b, u, hu, hx1, hy1, hz1.le⟩)
  have hA_free : A ∉ allCurtains := not_mem_allCurtains_of_z_gt hzHi_gt
  have hB_free : B ∉ allCurtains := free_point_of_mer_xy isTwo (-e) hne_le zLo (Or.inl (by linarith))
  have hC_free : C ∉ allCurtains := free_point_of_mer_xy isTwo e he_le zLo (Or.inl (by linarith))
  have hD_free : D ∉ allCurtains := not_mem_allCurtains_of_z_gt hzHi_gt
  have h1_free : ∀ t : Set.Icc (0 : ℝ) 1, seg3 basePt A t ∉ allCurtains := fun t =>
    not_mem_allCurtains_of_z_gt (by dsimp [seg3, basePt, A, zHi]; linarith [hScale_pos])
  have h2_free : ∀ t : Set.Icc (0 : ℝ) 1, seg3 A B t ∉ allCurtains := fun t => by
    have : seg3 A B t = (pL.1, pL.2, (1 - t.val) * zHi + t.val * zLo) := by ext <;> simp [seg3, A, B] <;> ring
    rw [this]; exact free_point_of_mer_xy isTwo (-e) hne_le _ (Or.inl (by linarith))
  have h3_flat : ∀ t : Set.Icc (0 : ℝ) 1, seg3 B C t ∉ K0 := fun t h => by
    have hz : (seg3 B C t).2.2 = zLo := by dsimp [seg3, B, C]; ring
    have he_t : |((2 * t.val - 1) * e)| ≤ wF := by
      rw [abs_mul, abs_of_pos he_pos]
      have : |2 * t.val - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]
      dsimp [e, wF] at *; linarith
    have hxy_eq : xy3 (seg3 B C t) = add2 (flatSegPt p tm) (smul2 ((2 * t.val - 1) * e) (nTen p)) := by
      ext <;> dsimp [xy3, seg3, B, C, pL, pR, add2, smul2] <;> ring
    have hP_near : dot2 (sub2 (xy3 (seg3 B C t)) (if isTwo then merP2 else merP1))
        (sub2 (xy3 (seg3 B C t)) (if isTwo then merP2 else merP1)) < (1 / 1000 : ℝ) ^ 2 := by
      rw [hxy_eq]
      have hq := flat_pt_approx_Q p tm ((2 * t.val - 1) * e)
      have he_sq : dot2 (smul2 ((2 * t.val - 1) * e) (nTen p)) (smul2 ((2 * t.val - 1) * e) (nTen p)) ≤ wF ^ 2 := by
        have hn := dot2_nTen_unit p
        have : dot2 (smul2 ((2 * t.val - 1) * e) (nTen p)) (smul2 ((2 * t.val - 1) * e) (nTen p)) = ((2 * t.val - 1) * e) ^ 2 := by
          dsimp [dot2, smul2] at hn ⊢; linear_combination ((2 * t.val - 1) * e) ^ 2 * hn
        rw [this]; rw [abs_le] at he_t; nlinarith
      have hq2 : dot2 (sub2 (add2 (add2 (segAQ p) (smul2 tm (dTen p))) (smul2 ((2 * t.val - 1) * e) (nTen p)))
          (if isTwo then merP2 else merP1))
          (sub2 (add2 (add2 (segAQ p) (smul2 tm (dTen p))) (smul2 ((2 * t.val - 1) * e) (nTen p)))
          (if isTwo then merP2 else merP1)) ≤ wF ^ 2 := by
        have : sub2 (add2 (add2 (segAQ p) (smul2 tm (dTen p))) (smul2 ((2 * t.val - 1) * e) (nTen p)))
            (if isTwo then merP2 else merP1) = smul2 ((2 * t.val - 1) * e) (nTen p) := by
          cases isTwo <;> ext <;> simp [p, tm, merP1, merP2, sub2, add2, smul2]
        rw [this]; exact he_sq
      have := dot2_sub_triangle _ _ (if isTwo then merP2 else merP1) (by norm_num) (by norm_num [wF]) hq hq2
      dsimp [wF] at this; linarith
    rcases (mem_K0_iff (seg3 B C t)).mp h with ⟨j, u, hu, hx, hy, hzj⟩ | ⟨b, u, hu, hx, hy, _⟩
    · by_cases hjp : j = p
      · subst hjp; linarith [hz, hzj]
      · obtain ⟨u', hu', hcl⟩ := flat_segPt_clamp_Q j hu
        have hgt := mer_avoids_other_flat isTwo j hjp u' hu'
        have hxyj : xy3 (seg3 B C t) = flatSegPt j u := Prod.ext hx hy
        rw [← hxyj] at hcl
        have h2 := dot2_sub_triangle (add2 (segAQ j) (smul2 u' (dTen j))) (xy3 (seg3 B C t)) (if isTwo then merP2 else merP1)
          (R := 2 / 1000000) (δ := 1 / 1000) (by norm_num) (by norm_num) (by rw [dot2_sub_comm]; exact hcl) hP_near.le
        nlinarith
    · have hgt := mer_avoids_bends isTwo b
      have hb := bendPt_near_BCtr b hu
      have hxyb : xy3 (seg3 B C t) = bendPt b u := Prod.ext hx hy
      rw [← hxyb] at hb
      have h1 := dot2_sub_triangle (BCtr b) (xy3 (seg3 B C t)) (if isTwo then merP2 else merP1)
        (R := rB) (δ := 1 / 1000) (by norm_num [rB]) (by norm_num) (by rw [dot2_sub_comm]; exact lt_trans hb (by norm_num [rB])) hP_near.le
      dsimp [rB] at h1; nlinarith
  have h4_free : ∀ t : Set.Icc (0 : ℝ) 1, seg3 C D t ∉ allCurtains := fun t => by
    have : seg3 C D t = (pR.1, pR.2, (1 - t.val) * zLo + t.val * zHi) := by ext <;> simp [seg3, C, D] <;> ring
    rw [this]; exact free_point_of_mer_xy isTwo e he_le _ (Or.inl (by linarith))
  have h5_free : ∀ t : Set.Icc (0 : ℝ) 1, seg3 D basePt t ∉ allCurtains := fun t =>
    not_mem_allCurtains_of_z_gt (by dsimp [seg3, D, basePt, zHi]; linarith [hScale_pos])
  let p1 := segPath basePt A (fun t => hsub_K0C (h1_free t))
  let p2 := segPath A B (fun t => hsub_K0C (h2_free t))
  let p3 := segPath B C h3_flat
  let p4 := segPath C D (fun t => hsub_K0C (h4_free t))
  let p5 := segPath D basePt (fun t => hsub_K0C (h5_free t))
  let γ : Path baseK0 baseK0 := ((p1.trans p2).trans p3).trans (p4.trans p5)
  refine ⟨γ, fun k => ?_⟩
  have hm := mer_in_subseg
  have hB_flat : (⟨B, hsub_K0C hB_free⟩ : K0C) ∈ chartU (.flat s) := by
    have hxy : xy3 B = add2 (flatSegPt p tm) (smul2 (-e) (nTen p)) := rfl
    refine ⟨?_, ?_, ?_, by rw [hp_eq]; exact hzLo_lt⟩
    · rw [hp_eq, hxy]; have hdn := dot2_dTen_nTen p; have hd := dot2_dTen_unit p
      have : dot2 (sub2 (add2 (flatSegPt p tm) (smul2 (-e) (nTen p))) (segA p)) (dTen p) = tm := by
        dsimp [flatSegPt, dot2, sub2, add2, smul2] at hdn hd ⊢; linear_combination tm * hd + (-e) * hdn
      rw [this]; cases isTwo <;> simp only [s, tm, ↓reduceIte, Bool.false_eq_true] <;> linarith [hm.1, hm.2.2.1]
    · rw [hp_eq, hxy]; have hdn := dot2_dTen_nTen p; have hd := dot2_dTen_unit p
      have : dot2 (sub2 (add2 (flatSegPt p tm) (smul2 (-e) (nTen p))) (segA p)) (dTen p) = tm := by
        dsimp [flatSegPt, dot2, sub2, add2, smul2] at hdn hd ⊢; linear_combination tm * hd + (-e) * hdn
      rw [this]; cases isTwo <;> simp only [s, tm, ↓reduceIte, Bool.false_eq_true] <;> linarith [hm.2.1, hm.2.2.2]
    · rw [hp_eq, hxy, flatSide_add_normal, abs_neg, abs_of_pos he_pos]; norm_num [e, wF]
  have hC_flat : (⟨C, hsub_K0C hC_free⟩ : K0C) ∈ chartU (.flat s) := by
    have hxy : xy3 C = add2 (flatSegPt p tm) (smul2 e (nTen p)) := rfl
    refine ⟨?_, ?_, ?_, by rw [hp_eq]; exact hzLo_lt⟩
    · rw [hp_eq, hxy]; have hdn := dot2_dTen_nTen p; have hd := dot2_dTen_unit p
      have : dot2 (sub2 (add2 (flatSegPt p tm) (smul2 e (nTen p))) (segA p)) (dTen p) = tm := by
        dsimp [flatSegPt, dot2, sub2, add2, smul2] at hdn hd ⊢; linear_combination tm * hd + e * hdn
      rw [this]; cases isTwo <;> simp only [s, tm, ↓reduceIte, Bool.false_eq_true] <;> linarith [hm.1, hm.2.2.1]
    · rw [hp_eq, hxy]; have hdn := dot2_dTen_nTen p; have hd := dot2_dTen_unit p
      have : dot2 (sub2 (add2 (flatSegPt p tm) (smul2 e (nTen p))) (segA p)) (dTen p) = tm := by
        dsimp [flatSegPt, dot2, sub2, add2, smul2] at hdn hd ⊢; linear_combination tm * hd + e * hdn
      rw [this]; cases isTwo <;> simp only [s, tm, ↓reduceIte, Bool.false_eq_true] <;> linarith [hm.2.1, hm.2.2.2]
    · rw [hp_eq, hxy, flatSide_add_normal, abs_of_pos he_pos]; norm_num [e, wF]
  have hB_eq : cocycleMk fox3Cocycle .free ⟨B, hsub_K0C hB_free⟩ hB_free k =
      cocycleMk fox3Cocycle (.flat s) ⟨B, hsub_K0C hB_free⟩ hB_flat (foxTau (subCol s) k) := by
    refine (cocycleMk_eq_iff fox3Cocycle .free (.flat s) ⟨B, hsub_K0C hB_free⟩ hB_free hB_flat k (foxTau (subCol s) k)).mpr ?_
    change foxTau (subCol s) k = (chartPhi (.flat s) B)⁻¹ k
    dsimp [chartPhi]; rw [hp_eq, show xy3 B = add2 (flatSegPt p tm) (smul2 (-e) (nTen p)) from rfl,
      flatSide_add_normal]
    rw [show (permOf (subCol s) (-e)).symm = (permOf (subCol s) (-e))⁻¹ from rfl, permOf_inv]
    simp [permOf, not_lt.mpr (by linarith : -e ≤ 0)]
  have hC_eq : cocycleMk fox3Cocycle (.flat s) ⟨C, hsub_K0C hC_free⟩ hC_flat (foxTau (subCol s) k) =
      cocycleMk fox3Cocycle .free ⟨C, hsub_K0C hC_free⟩ hC_free (foxTau (subCol s) k) := by
    refine (cocycleMk_eq_iff fox3Cocycle (.flat s) .free ⟨C, hsub_K0C hC_free⟩ hC_flat hC_free (foxTau (subCol s) k) (foxTau (subCol s) k)).mpr ?_
    change foxTau (subCol s) k = chartPhi (.flat s) C (foxTau (subCol s) k)
    dsimp [chartPhi]; rw [hp_eq, show xy3 C = add2 (flatSegPt p tm) (smul2 e (nTen p)) from rfl,
      flatSide_add_normal]
    simp [permOf, he_pos]
  obtain ⟨l1, hl1p, hl10, hl11⟩ := lift_stay_chart (c := .free) (p1.trans p2) (fun t => by
    show ((p1.trans p2) t).val ∉ allCurtains
    rw [Path.trans_apply]; split_ifs <;> [exact h1_free _; exact h2_free _]) k
  obtain ⟨l2, hl2p, hl20, hl21⟩ := lift_stay_chart (c := .flat s) p3 (fun t => by
    have hz : (seg3 B C t).2.2 = zLo := by dsimp [seg3, B, C]; ring
    have hxy : xy3 (seg3 B C t) = add2 (flatSegPt p tm) (smul2 ((2 * t.val - 1) * e) (nTen p)) := by
      ext <;> dsimp [xy3, seg3, B, C, pL, pR, add2, smul2] <;> ring
    change subT0 s + tIn < dot2 (sub2 (xy3 (seg3 B C t)) (segA (subPiece s))) (dTen (subPiece s)) ∧
      dot2 (sub2 (xy3 (seg3 B C t)) (segA (subPiece s))) (dTen (subPiece s)) < subT1 s - tIn ∧
      |flatSide (subPiece s) (xy3 (seg3 B C t))| < wF ∧ (seg3 B C t).2.2 < hScale * ↑(zTen (subPiece s))
    refine ⟨?_, ?_, ?_, by rw [hp_eq, hz]; exact hzLo_lt⟩
    · rw [hp_eq, hxy]; have hdn := dot2_dTen_nTen p; have hd := dot2_dTen_unit p
      have : dot2 (sub2 (add2 (flatSegPt p tm) (smul2 ((2 * t.val - 1) * e) (nTen p))) (segA p)) (dTen p) = tm := by
        dsimp [flatSegPt, dot2, sub2, add2, smul2] at hdn hd ⊢; linear_combination tm * hd + ((2 * t.val - 1) * e) * hdn
      rw [this]; cases isTwo <;> simp only [s, tm, ↓reduceIte, Bool.false_eq_true] <;> linarith [hm.1, hm.2.2.1]
    · rw [hp_eq, hxy]; have hdn := dot2_dTen_nTen p; have hd := dot2_dTen_unit p
      have : dot2 (sub2 (add2 (flatSegPt p tm) (smul2 ((2 * t.val - 1) * e) (nTen p))) (segA p)) (dTen p) = tm := by
        dsimp [flatSegPt, dot2, sub2, add2, smul2] at hdn hd ⊢; linear_combination tm * hd + ((2 * t.val - 1) * e) * hdn
      rw [this]; cases isTwo <;> simp only [s, tm, ↓reduceIte, Bool.false_eq_true] <;> linarith [hm.2.1, hm.2.2.2]
    · rw [hp_eq, hxy, flatSide_add_normal, abs_mul, abs_of_pos he_pos]
      have : |2 * t.val - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]
      dsimp [e, wF] at *; linarith) (foxTau (subCol s) k)
  obtain ⟨l3, hl3p, hl30, hl31⟩ := lift_stay_chart (c := .free) (p4.trans p5) (fun t => by
    show ((p4.trans p5) t).val ∉ allCurtains
    rw [Path.trans_apply]; split_ifs <;> [exact h4_free _; exact h5_free _]) (foxTau (subCol s) k)
  let p12 : Path _ _ := ⟨l1, hl10, hl11.trans hB_eq⟩
  let p23 : Path _ _ := ⟨l2, hl20, hl21.trans hC_eq⟩
  let p34 : Path _ _ := ⟨l3, hl30, hl31⟩
  let L : Path _ _ := (p12.trans p23).trans p34
  refine ⟨L.toContinuousMap, lift_trans_proj ((p1.trans p2).trans p3) (p4.trans p5) (p12.trans p23) p34
    (lift_trans_proj (p1.trans p2) p3 p12 p23 hl1p hl2p) hl3p, L.source, L.target⟩

/-! ### Homeomorphism `ℝ × ℝ × ℝ ≃ₜ E 3` and `not_isUnknotted_mobiusF` -/

def toE3Homeomorph : (ℝ × ℝ × ℝ) ≃ₜ E 3 where
  toFun p := toE3 (p.1 / Wstrip, p.2.1 / Wstrip, p.2.2 / Wstrip)
  invFun v := (v 0 * Wstrip, v 1 * Wstrip, v 2 * Wstrip)
  left_inv p := by
    have hW := Wstrip_pos.ne'
    ext <;> simp [toE3, div_mul_cancel₀ _ hW]
  right_inv v := by
    have hW := Wstrip_pos.ne'
    ext i; fin_cases i <;> simp [toE3, mul_div_cancel_right₀ _ hW]
  continuous_toFun := by
    rw [EuclideanSpace.equiv (Fin 3) ℝ |>.toHomeomorph.isInducing.continuous_iff]
    refine continuous_pi fun i => ?_
    fin_cases i <;> (simp only [Function.comp_def, toE3, LinearIsometryEquiv.apply_symm_apply]; fun_prop)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact ((EuclideanSpace.proj 0).continuous).mul continuous_const
    · exact ((EuclideanSpace.proj 1).continuous).mul continuous_const
    · exact ((EuclideanSpace.proj 2).continuous).mul continuous_const

lemma toE3Homeomorph_image_K0 : toE3Homeomorph '' K0 = bandBoundary mobiusF := by
  ext v; constructor
  · rintro ⟨p, ⟨q, hq2, rfl⟩, rfl⟩
    refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1 / Wstrip, 0], by simp, ?_⟩
    have hW := Wstrip_pos.ne'
    have hq_eq : (q.1, yLow) = q := Prod.ext rfl (show q.2 = yLow from hq2).symm
    simp [mobiusF, toE3Homeomorph, div_mul_cancel₀ _ hW, hq_eq]
  · rintro ⟨x, hx1, rfl⟩
    refine ⟨smoothF (x 0 * Wstrip, yLow), ⟨(x 0 * Wstrip, yLow), rfl, rfl⟩, ?_⟩
    simp [mobiusF, toE3Homeomorph, show x 1 = 0 from hx1]

private lemma mem_bandBoundary_of_symm_mem_K0 {y : EuclideanSpace ℝ (Fin 3)} (h : toE3Homeomorph.symm y ∈ K0) :
    y ∈ bandBoundary mobiusF := by
  rw [← toE3Homeomorph_image_K0]
  exact ⟨_, h, toE3Homeomorph.apply_symm_apply y⟩

theorem not_isUnknotted_mobiusF : ¬ isUnknottedI (bandBoundary mobiusF) := by
  intro hunk
  -- Transport the 3-sheeted covering map `cocycleProj fox3Cocycle` across `toE3Homeomorph`!
  let ψ : ↥((bandBoundary mobiusF)ᶜ) ≃ₜ K0C :=
    { toFun := fun v => ⟨toE3Homeomorph.symm v.val, fun h => v.prop (mem_bandBoundary_of_symm_mem_K0 h)⟩
      invFun := fun p => ⟨toE3Homeomorph p.val, fun h => p.prop (by rw [← toE3Homeomorph_image_K0] at h; rcases h with ⟨q, hq, hqe⟩; rwa [toE3Homeomorph.injective hqe] at hq)⟩
      left_inv := fun v => Subtype.ext (toE3Homeomorph.apply_symm_apply v.val)
      right_inv := fun p => Subtype.ext (toE3Homeomorph.symm_apply_apply p.val)
      continuous_toFun := (toE3Homeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (toE3Homeomorph.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hcov : IsCoveringMap (ψ.symm ∘ cocycleProj fox3Cocycle) :=
    fox3_isCoveringMap.homeomorph_comp ψ.symm
  obtain ⟨γ₁, hγ₁⟩ := meridian_lift_action false
  obtain ⟨γ₂, hγ₂⟩ := meridian_lift_action true
  let x₀ : ↥((bandBoundary mobiusF)ᶜ) := ψ.symm baseK0
  let β₁ : Path x₀ x₀ := γ₁.map ψ.symm.continuous
  let β₂ : Path x₀ x₀ := γ₂.map ψ.symm.continuous
  have hcol1 : subCol (2 : Fin 20) = 0 := by decide
  have hcol2 : subCol (12 : Fin 20) = 1 := by decide
  obtain ⟨l1a, hl1ap, hl1a0, hl1a1⟩ := hγ₁ 0
  obtain ⟨l1b, hl1bp, hl1b0, hl1b1⟩ := hγ₂ (foxTau 0 0)
  obtain ⟨l2a, hl2ap, hl2a0, hl2a1⟩ := hγ₂ 0
  obtain ⟨l2b, hl2bp, hl2b0, hl2b1⟩ := hγ₁ (foxTau 1 0)
  simp only [Bool.false_eq_true, ↓reduceIte, hcol1] at hl1a1 hl2b1
  simp only [↓reduceIte, hcol2] at hl1b1 hl2a1
  let L1 : Path _ _ := (⟨l1a, hl1a0, hl1a1⟩ : Path _ _).trans ⟨l1b, hl1b0, hl1b1⟩
  let L2 : Path _ _ := (⟨l2a, hl2a0, hl2a1⟩ : Path _ _).trans ⟨l2b, hl2b0, hl2b1⟩
  have heq := unknot_covering_comm hunk hcov β₁ β₂
    (cocycleMk fox3Cocycle .free baseK0 basePt_free 0)
    L1.toContinuousMap L2.toContinuousMap rfl L1.source L2.source
    (fun t => by
      change ψ.symm (cocycleProj fox3Cocycle (if (t : ℝ) ≤ 1/2 then l1a _ else l1b _)) =
        if (t : ℝ) ≤ 1/2 then ψ.symm (γ₁ _) else ψ.symm (γ₂ _)
      split_ifs <;> [exact congrArg ψ.symm (hl1ap _); exact congrArg ψ.symm (hl1bp _)])
    (fun t => by
      change ψ.symm (cocycleProj fox3Cocycle (if (t : ℝ) ≤ 1/2 then l2a _ else l2b _)) =
        if (t : ℝ) ≤ 1/2 then ψ.symm (γ₂ _) else ψ.symm (γ₁ _)
      split_ifs <;> [exact congrArg ψ.symm (hl2ap _); exact congrArg ψ.symm (hl2bp _)])
  have h1 : L1 ⟨1, by simp⟩ = cocycleMk fox3Cocycle .free baseK0 basePt_free (foxTau 1 (foxTau 0 0)) := L1.target
  have h2 : L2 ⟨1, by simp⟩ = cocycleMk fox3Cocycle .free baseK0 basePt_free (foxTau 0 (foxTau 1 0)) := L2.target
  have heq' : foxTau 0 (foxTau 1 0) = fox3Cocycle.g .free .free baseK0 (foxTau 1 (foxTau 0 0)) :=
    (cocycleMk_eq_iff fox3Cocycle .free .free baseK0 basePt_free basePt_free
      (foxTau 1 (foxTau 0 0)) (foxTau 0 (foxTau 1 0))).mp (by rw [← h1, ← h2]; exact heq)
  dsimp [fox3Cocycle] at heq'; rw [chartG_id] at heq'
  exact absurd heq' (by decide)

end
end Proof2310

end BandAndFoxPart

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_10000_c2.main) := by
  intro h
  have h1 := h Proof2310.Lband Proof2310.Lband_pos Proof2310.mobiusF
    ⟨Proof2310.mobiusF_contDiff, Proof2310.mobiusF_isometry, Proof2310.mobiusF_orbit⟩
    Proof2310.not_isUnknotted_mobiusF
  linarith [Proof2310.Lband_lt_three]
