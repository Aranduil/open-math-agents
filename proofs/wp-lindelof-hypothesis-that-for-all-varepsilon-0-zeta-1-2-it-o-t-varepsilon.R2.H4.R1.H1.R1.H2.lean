import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H1_R1

-- 改编自 lefttosolve2/open-math-agents @ 9a3fcaa9，Apache-2.0。
-- 原文件为 Erdos462.erdos_462.R1.H1.R2.H4.R1.H1.R1.H2.lean，沿用 @laurilehtinen 对 OpenAI 证明的移植。
-- 本题将数域上的比较定理与临界线上的分析估计相接。

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace WidthLE
section Semiring
variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}
lemma mono (hx : WidthLE x h) (h' : h ≤ k) : WidthLE x k :=
  fun σ => (hx σ).trans (Real.exp_le_exp.mpr h')
lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le
lemma one : WidthLE (1 : R) 0 := by
  intro σ; simp
lemma map {S : Type*} [Semiring S] (hx : WidthLE x h) (f : R →+* S) :
    WidthLE (f x) h :=
  fun σ => hx (σ.comp f)
lemma natCast {n : ℕ} (hn : n ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_natCast, Complex.norm_natCast]
lemma mul (hx : WidthLE x h) (hy : WidthLE y k) : WidthLE (x * y) (h + k) := by
  intro σ
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (Real.exp_pos _).le
lemma pow (hx : WidthLE x h) (n : ℕ) : WidthLE (x ^ n) (n * h) := by
  intro σ
  rw [map_pow, norm_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx σ) _
lemma add_of_le (hx : WidthLE x h) (hy : WidthLE y k) {u : ℝ}
    (hu : Real.exp h + Real.exp k ≤ Real.exp u) : WidthLE (x + y) u := by
  intro σ
  rw [map_add]
  exact (norm_add_le _ _).trans ((add_le_add (hx σ) (hy σ)).trans hu)
lemma add_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x + y) (h + Real.log 2) := by
  apply hx.add_of_le hy
  rw [Real.exp_add, Real.exp_log (by norm_num), mul_two]
lemma add (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x + y) (max h k + Real.log 2) :=
  (hx.mono (le_max_left h k)).add_same (hy.mono (le_max_right h k))
variable {ι : Type*} {s : Finset ι} {f : ι → R}
lemma sum_of_le {u : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (u i))
    (hs : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp h) : WidthLE (∑ i ∈ s, f i) h := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le_of_le _ (fun i hi => hf i hi σ)).trans hs
lemma sum_of_card (hf : ∀ i ∈ s, WidthLE (f i) h)
    (hs : s.card ≤ Real.exp k) : WidthLE (∑ i ∈ s, f i) (h + k) := by
  apply sum_of_le hf
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
lemma sum (hf : ∀ i ∈ s, WidthLE (f i) h) :
    WidthLE (∑ i ∈ s, f i) (h + Real.log s.card) := by
  apply sum_of_card hf
  rcases (Nat.cast_nonneg (α := ℝ) s.card).eq_or_lt with he | hp
  · exact he ▸ (Real.exp_pos _).le
  exact (Real.exp_log hp).ge
end Semiring
lemma prod {R : Type*} [CommSemiring R] {ι : Type*} {s : Finset ι} {f : ι → R}
    {h : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (h i)) :
    WidthLE (∏ i ∈ s, f i) (∑ i ∈ s, h i) := by
  intro σ
  rw [map_prod, norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => hf i hi σ)
section Ring
variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}
lemma intCast {n : ℤ} (hn : |(n : ℝ)| ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_intCast, Complex.norm_intCast]
lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ
lemma sub (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x - y) (max h k + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma sub_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x - y) (h + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add_same hy.neg
end Ring
end WidthLE
open NumberField
variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}
lemma exists_embedding_of_ringOfIntegers (σ : 𝓞 K →+* ℂ) :
    ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  have inj : Function.Injective σ := by
    let := σ.toAlgebra
    exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
      (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩
omit [NumberField K] in
lemma WidthLE.embedding (hx : WidthLE x h) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ Real.exp h :=
  hx (σ.comp (algebraMap _ _))
omit [NumberField K] in
lemma WidthLE.place (hx : WidthLE x h) (v : InfinitePlace K) :
    v x ≤ Real.exp h := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact hx.embedding _
lemma WidthLE.of_embedding (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp h) : WidthLE x h := by
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' x]
  exact hx σ'
lemma WidthLE.of_place (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp h) : WidthLE x h :=
  .of_embedding fun σ => hx (.mk σ)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Coord ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
variable (K : Type*) [Field K] [NumberField K]
private def coords :
    ((K →+* ℂ) → ℂ) ≃L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :=
  (canonicalEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv
def widthCoordCost : ℝ :=
  max ‖(coords K).toContinuousLinearMap‖ ‖(coords K).symm.toContinuousLinearMap‖ + 1
lemma widthCoordCost_pos : 0 < widthCoordCost K := by
  unfold widthCoordCost
  positivity
variable {K}
private lemma coords_embedding (x : K) (i) :
    coords K (canonicalEmbedding K x) i = ((integralBasis K).repr x i : ℂ) :=
  canonicalEmbedding.integralBasis_repr_apply _ _ _
private lemma map_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E ≃L[ℂ] F)
    {x : E} {h C : ℝ} (hx : ‖x‖ ≤ Real.exp h) (hf : ‖f.toContinuousLinearMap‖ ≤ C) :
    ‖f x‖ ≤ Real.exp (h + C) := by
  rw [add_comm, Real.exp_add]
  refine (f.toContinuousLinearMap.le_opNorm x).trans ?_
  have hC : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  exact mul_le_mul (hf.trans hC) hx (norm_nonneg _) (Real.exp_pos _).le
variable {h : ℝ}
private lemma coordK {x : K} (hx : WidthLE x h) (i) :
    |((integralBasis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  rw [← Complex.norm_ratCast, ← coords_embedding]
  apply (norm_le_pi_norm _ _).trans
  refine map_bound _ ?_ ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hx
lemma widthLE_of_coordK {x : K}
    (hx : ∀ i, |((integralBasis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  suffices ‖canonicalEmbedding K x‖ ≤ Real.exp (h + widthCoordCost K) from
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mp this
  rw [← (coords K).symm_apply_apply (canonicalEmbedding K x)]
  refine map_bound _ ?_ ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [coords_embedding, Complex.norm_ratCast]
  exact hx i
variable {x : 𝓞 K}
lemma WidthLE.coord (hx : WidthLE x h) (i) :
    |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  simpa [integralBasis_repr_apply] using coordK (hx.map (algebraMap _ K)) i
lemma WidthLE.of_coord
    (hx : ∀ i, |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  apply WidthLE.of_embedding
  suffices WidthLE (algebraMap _ K x) (h + widthCoordCost K) from this
  apply widthLE_of_coordK
  simpa [integralBasis_repr_apply] using hx
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Pad ===
section
noncomputable section
open NumberField Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
section
structure Pad (K : Type) [Field K] (Q h : ℝ) where
  G : Type
  H : Type
  [groupG : AddCommGroup G]
  [finiteG : Finite G]
  [finiteH : Finite H]
  red : 𝓞 K →+ G
  rep : G → 𝓞 K
  red_rep (g) : red (rep g) = g
  tag : 𝓞 K → H
  tag_inj {x y : 𝓞 K} {g g' : G}
    (hx : WidthLE x h) (hy : WidthLE y h)
    (e : tag (x - rep g) = tag (y - rep g')) :
    x - rep g = y - rep g'
  log_G : log (Nat.card G) ≤ Q ^ 6
  log_H : log (Nat.card H) ≤ log (Nat.card G) + 1 / Q ^ 496
  rep_width (g) : WidthLE (rep g) (h + 1000 * log Q)
  sub_width {x : 𝓞 K} (hx : WidthLE x h) (g) :
    WidthLE (x - rep g) (h + 1000 * log Q)
noncomputable instance _inst_pad_g {K : Type} [Field K] {Q h : ℝ} (p : Pad K Q h) : AddCommGroup p.G := p.groupG
noncomputable instance _inst_pad_fg {K : Type} [Field K] {Q h : ℝ} (p : Pad K Q h) : Finite p.G := p.finiteG
noncomputable instance _inst_pad_fh {K : Type} [Field K] {Q h : ℝ} (p : Pad K Q h) : Finite p.H := p.finiteH
instance {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h) : Nonempty P.H :=
  ⟨P.tag 0⟩
end
variable (K : Type) [Field K] [NumberField K]
private abbrev Idx := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
private abbrev coord := (RingOfIntegers.basis K).equivFun
private def reduce (L : ℕ) : 𝓞 K →+ (Idx K → ZMod L) where
  toFun x i := coord K x i
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp
variable {K}
private def repr {L : ℕ} (g : Idx K → ZMod L) : 𝓞 K :=
  (coord K).symm (fun i => (g i).val)
variable {L : ℕ} [NeZero L]
private lemma reduce_repr (g : Idx K → ZMod L) :
    reduce K L (repr g) = g := by
  ext i
  change (coord K (repr g) i : ZMod L) = _
  rw [repr, LinearEquiv.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
private lemma repr_width (g : Idx K → ZMod L) :
    WidthLE (repr g) (log L + widthCoordCost K) := by
  apply WidthLE.of_coord
  intro i
  rw [exp_log (Nat.cast_pos.mpr (NeZero.pos L)), ← Module.Basis.equivFun_apply]
  change |(coord K (repr g) i : ℝ)| ≤ _
  rw [repr, LinearEquiv.apply_symm_apply, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (g i).val_lt.le
private lemma tag_inj {h : ℝ} {M : ℕ} (hM : L + 2 * exp (h + widthCoordCost K) ≤ M)
    {x y : 𝓞 K} {g g' : Idx K → ZMod L}
    (hx : WidthLE x h) (hy : WidthLE y h)
    (e : reduce K M (x - repr g) = reduce K M (y - repr g')) :
    x - repr g = y - repr g' := by
  apply (coord K).injective
  ext i
  rw [← sub_eq_zero]
  apply Int.eq_zero_of_abs_lt_dvd (m := M)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun e i
  · have eval {z : 𝓞 K} (hz : WidthLE z h) :
        |(coord K z i : ℝ)| ≤ exp (h + widthCoordCost K) := by
      simpa [coord, Module.Basis.equivFun_apply] using hz.coord i
    rw [← Int.cast_lt (R := ℝ)]
    simp only [repr, map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply,
      Int.cast_abs, Int.cast_sub, Int.cast_natCast]
    have hv (z : ZMod L) : (z.val : ℝ) ∈ Set.Ico 0 (L : ℝ) :=
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr z.val_lt⟩
    obtain ⟨_, _⟩ := abs_le.mp (eval hx)
    obtain ⟨_, _⟩ := abs_le.mp (eval hy)
    obtain ⟨_, _⟩ := hv (g i)
    obtain ⟨_, _⟩ := hv (g' i)
    rw [abs_lt]
    constructor <;> linarith
private lemma lengths {Q C h : ℝ} (hQ : 1000 ≤ Q)
    (hC : 0 < C) (hCQ : C ≤ log Q) (hh : 0 ≤ h) :
    ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ L + 2 * exp (h + C) ≤ M ∧
      log L ≤ h + 499 * log Q ∧ log M - log L ≤ 1 / Q ^ 497 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  let t := exp (h + C)
  have t1 : 1 ≤ t := one_le_exp (by linarith)
  let L := ⌈3 * t * Q ^ 497⌉₊
  let M := ⌈L + 2 * t⌉₊
  have l : 0 < L := by unfold L; positivity
  have m : 0 < M := by unfold M; positivity
  have l' : 0 < (L : ℝ) := Nat.cast_pos.mpr l
  have m' : 0 < (M : ℝ) := Nat.cast_pos.mpr m
  refine ⟨L, M, l, m, Nat.le_ceil _, ?_, ?_⟩
  · rw [log_le_iff_le_exp l']
    calc
      (L : ℝ) ≤ 3 * t * Q ^ 497 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 4 * t * Q ^ 497 := by
        linarith only [one_le_mul_of_one_le_of_one_le t1 (one_le_pow₀ (n := 497) q1)]
      _ ≤ Q * t * Q ^ 497 := by gcongr; linarith
      _ = exp (log Q + (h + C) + (497 : ℕ) * log Q) := by
        rw [exp_add, exp_add, exp_nat_mul, exp_log q0]
      _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith)
  · rw [← log_div m'.ne' l'.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one l'.ne', div_le_div_iff₀ l' (by positivity), one_mul]
    have me : (M : ℝ) < L + 2 * t + 1 := Nat.ceil_lt_add_one (by positivity)
    calc
      _ ≤ 3 * t * Q ^ 497 := by gcongr; linarith
      _ ≤ L := Nat.le_ceil _
variable (K)
private lemma log_card (n : ℕ) :
    log (Nat.card (Idx K → ZMod n)) = Nat.card (Idx K) * log n := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.cast_pow, log_pow]
theorem pads_exist :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ {h}, 0 ≤ h → h ≤ Q ^ 4 → Nonempty (Pad K Q h) := by
  refine ⟨max 1000 (max (exp (widthCoordCost K)) (Nat.card (Idx K))), ?_⟩
  intro Q hQ h h0 h4
  obtain ⟨q, hw⟩ := max_le_iff.mp hQ
  obtain ⟨hc, hd⟩ := max_le_iff.mp hw
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  have qlog : 0 ≤ log Q := log_nonneg q1
  have q2 : log 2 ≤ log Q := log_le_log (by norm_num) (by linarith)
  have c := (le_log_iff_exp_le q0).mpr hc
  obtain ⟨L, M, hl, hm, hM, hL, hgap⟩ := lengths q (widthCoordCost_pos K) c h0
  have : NeZero L := ⟨hl.ne'⟩
  have : NeZero M := ⟨hm.ne'⟩
  refine ⟨{
    G := Idx K → ZMod L
    H := Idx K → ZMod M
    red := reduce K L
    rep := repr
    red_rep := reduce_repr
    tag := reduce K M
    tag_inj := tag_inj hM
    log_G := ?_
    log_H := ?_
    rep_width g := (repr_width g).mono (by linarith)
    sub_width := ?_
  }⟩
  · rw [log_card, pow_succ Q 5, pow_succ' Q 4, mul_comm _ (log L)]
    have : log Q ≤ Q ^ 4 :=
      (log_le_self q0.le).trans (le_self_pow₀ q1 (by decide))
    have lm : log L ≤ 500 * Q ^ 4 := by linarith
    exact mul_le_mul (lm.trans (by gcongr; linarith)) hd (by positivity) (by positivity)
  · rw [log_card, log_card, add_comm, ← sub_le_iff_le_add, ← mul_sub]
    calc
      _ ≤ Nat.card (Idx K) * (1 / Q ^ 497) := by gcongr
      _ ≤ Q * (1 / Q ^ 497) := by gcongr
      _ = 1 / Q ^ 496 := by field_simp
  · intro x hx g
    apply (hx.sub (repr_width g)).mono
    rw [← max_add_add_right, max_le_iff]
    constructor <;> linarith
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
variable {n : ℕ} (f : Fan n)
def normal (j : Fin (n + 1)) : Plane :=
  f.y - f.cut j • f.x
lemma normal_ne_zero (j : Fin (n + 1)) : f.normal j ≠ 0 :=
  f.diff_ne _
def sides : Bin n → Finset Plane
  | .back => {-f.x}
  | .low => {f.x, -f.normal 0}
  | .mid i => {f.x, f.normal i.castSucc, -f.normal i.succ}
  | .high => {f.x, f.normal (Fin.last _)}
lemma side_ne_zero {i : Bin n} {v : Plane} (hv : v ∈ f.sides i) : v ≠ 0 := by
  intro h
  subst v
  cases i <;> simp [sides, eq_comm (a := (0 : Plane)), f.x_ne_zero, normal_ne_zero] at hv
lemma card_sides (i : Bin n) : (f.sides i).card ≤ 3 := by
  have h (a b : Plane) : ({a, b} : Finset Plane).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  cases i
  · simp [sides]
  · exact (h ..).trans (by decide)
  · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (h ..))
  · exact (h ..).trans (by decide)
lemma mem_inside_iff {i : Bin n} {P : Plane} :
    P ∈ f.inside i ↔ ∀ v ∈ f.sides i, 0 < ⟪v, P⟫ := by
  cases i <;>
    simp [inside, sides, normal, inner_sub_left, real_inner_smul_left]
lemma mem_cover_iff {i : Bin n} {P : Plane} :
    P ∈ f.cover i ↔ ∀ v ∈ f.sides i, 0 ≤ ⟪v, P⟫ := by
  cases i <;>
    simp [cover, sides, normal, inner_sub_left, real_inner_smul_left]
lemma inside_subset_cover (i : Bin n) : f.inside i ⊆ f.cover i :=
  fun _ hi => f.mem_cover_iff.mpr fun v hv => (f.mem_inside_iff.mp hi v hv).le
inductive Search (f : Fan n) : Finset Plane → ℕ → Prop where
  | leaf {path d} (i : Bin n) (h : f.sides i ⊆ path) : Search f path d
  | branch {path d} (v : Plane) (v0 : v ≠ 0)
      (plus : Search f (insert v path) d)
      (minus : Search f (insert (-v) path) d) :
      Search f path (d + 1)
private lemma front_leaf {d a : ℕ} (ha : a ≤ n + 1) (path : Finset Plane)
    (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), a = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  match a with
  | 0 =>
    apply Search.leaf .low
    simpa [sides, Finset.insert_subset_iff, hx] using hi 0 rfl
  | a + 1 =>
    obtain ha | rfl := lt_or_eq_of_le (Nat.le_of_succ_le_succ ha)
    · let i : Fin n := ⟨a, ha⟩
      apply Search.leaf (.mid i)
      simp [sides, Finset.insert_subset_iff, hx, lo i.castSucc rfl, hi i.succ rfl]
    · apply Search.leaf .high
      simp [sides, Finset.insert_subset_iff, hx, lo (Fin.last _) rfl]
private lemma front_search {d a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (size : b < a + 2 ^ d) (path : Finset Plane) (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), b = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  induction d generalizing a b path with
  | zero =>
    have e : a = b := by rw [pow_zero] at size; omega
    subst b
    exact f.front_leaf hb path hx lo hi
  | succ d ih =>
    rcases hab.eq_or_lt with rfl | hab
    · exact f.front_leaf hb path hx lo hi
    let j : Fin (n + 1) := ⟨(a + b) / 2, by omega⟩
    rw [pow_succ] at size
    have : j.val = (a + b) / 2 := rfl
    apply Search.branch (f.normal j) (f.normal_ne_zero j)
    · refine ih (a := j.val + 1) (by omega) hb (by omega) _ (Finset.mem_insert_of_mem hx)
        ?_ (fun l h => Finset.mem_insert_of_mem (hi l h))
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..
    · refine ih (a := a) (b := j.val) (by omega) (by omega) (by omega) _
        (Finset.mem_insert_of_mem hx) (fun l h => Finset.mem_insert_of_mem (lo l h)) ?_
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..
lemma search (d : ℕ) (hd : n + 2 ≤ 2 ^ d) : f.Search ∅ (d + 1) := by
  apply Search.branch f.x f.x_ne_zero
  · refine f.front_search (Nat.zero_le (n + 1)) le_rfl (by omega) _ (by simp) ?_ ?_ <;>
      intros <;> omega
  · exact .leaf .back (by simp [sides])
lemma covering (P : Plane) : ∃ i, P ∈ f.cover i := by
  suffices ∀ path d, f.Search path d → (∀ v ∈ path, 0 ≤ ⟪v, P⟫) → ∃ i, P ∈ f.cover i by
    exact this _ _ (f.search (n + 2) (Nat.lt_two_pow_self.le)) (by simp)
  intro path d h
  induction h with
  | leaf i hi =>
    exact fun h => ⟨i, f.mem_cover_iff.mpr fun v hv => h v (hi hv)⟩
  | branch v _ _ _ plus minus =>
    intro h
    rcases le_total 0 ⟪v, P⟫ with h' | h'
    · exact plus (by simpa [h'] using h)
    · exact minus (by simpa [h'] using h)
lemma unique {P : Plane} {i j : Bin n} (hi : P ∈ f.inside i) (hj : P ∈ f.cover j) :
    i = j := by
  by_cases bi : i = .back
  · subst i
    have hz : ⟪f.x, P⟫ < 0 := hi
    cases j
    · rfl
    all_goals simp only [cover, Set.mem_ofPred_eq] at hj
    all_goals exact (not_lt_of_ge hj.1 hz).elim
  have hz : 0 < ⟪f.x, P⟫ := by
    cases i
    · exact (bi rfl).elim
    all_goals simp only [inside, Set.mem_ofPred_eq] at hi
    all_goals exact hi.1
  have bj : j ≠ .back := by
    rintro rfl
    exact not_lt_of_ge (show ⟪f.x, P⟫ ≤ 0 from hj) hz
  have m {a b : Fin (n + 1)} (h : a ≤ b) :
      f.cut a * ⟪f.x, P⟫ ≤ f.cut b * ⟪f.x, P⟫ :=
    mul_le_mul_of_nonneg_right (f.mono h) hz.le
  cases i
  · contradiction
  all_goals cases j
  all_goals try exact (bj rfl).elim
  all_goals simp only [inside, cover, Set.mem_ofPred_eq] at hi hj
  · rfl
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2.1)).elim
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2)).elim
  · exact (hi.2.1.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · rename_i i j
    rcases lt_trichotomy i j with h | h | h
    · exact (hi.2.2.not_ge ((m (a := i.succ) (b := j.castSucc) h).trans hj.2.1)).elim
    · rw [h]
    · exact (hi.2.1.not_ge (hj.2.2.trans (m (b := i.castSucc) (a := j.succ) h))).elim
  · exact (hi.2.2.not_ge ((m (Fin.le_last _)).trans hj.2)).elim
  · exact (hi.2.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · exact (hi.2.not_ge (hj.2.2.trans (m (Fin.le_last _)))).elim
  · rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Square ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor Function
variable {S T U V : State} {b c ε δ : ℝ}
theorem Hom.ext {f g : Hom S T} (h : ∀ x, f x = g x) : f = g := by
  have := funext h
  cases f; cases g; cases this; rfl
@[simp] theorem Hom.id_apply (x : S.E) : Hom.id S x = x := rfl
@[simp] theorem Hom.trans_apply (f : Hom S T) (g : Hom T U) (x : U.E) :
    f.trans g x = f (g x) := rfl
theorem Hom.rel (f : Hom S T) {s x y} (h : T.center.rel s x y) :
    S.center.rel s (f x) (f y) := f.map h
theorem Hom.price_eq (f : Hom S T) (hf : Surjective f)
    (hr : ∀ ⦃s x y⦄, S.center.rel s (f x) (f y) → T.center.rel s x y)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center S.view = p.center T.view := by
  have hi : Injective f := by
    intro x y hxy
    have : T.center.rel 0 x y := hr (by rw [hxy]; exact View.refl ..)
    exact this.2 rfl
  let e := Equiv.ofBijective f ⟨hi, hf⟩
  have h : S.center.comap e = T.center := le_antisymm f.map (fun _ _ _ hxy => hr hxy)
  symm
  unfold Price.center
  rw [p.cost_equiv e h (T := 1) (U := 1) (fun _ => rfl)]
namespace Square
variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}
theorem flip (hs : Square f g h i) : Square g f i h where
  comm x := (hs.comm x).symm
  pair y x hyx := by
    obtain ⟨z, hz, hz'⟩ := hs.pair x y hyx.symm
    exact ⟨z, hz', hz⟩
  rel := fun h₁ h₂ => hs.rel h₂ h₁
theorem inj (hs : Square f g h i) {x y} (ht : h x = h y) (hu : i x = i y) :
    x = y := by
  have := hs.rel (s := 0) (x := x) (y := y) (by rw [ht]; exact View.refl ..) (by rw [hu]; exact View.refl ..)
  exact this.2 rfl
theorem surj (hs : Square f g h i) (hf : Surjective f) : Surjective i := by
  intro y
  obtain ⟨x, hx⟩ := hf (g y)
  obtain ⟨z, -, hz⟩ := hs.pair x y hx
  exact ⟨z, hz⟩
theorem paste {f' : Hom T T'} {h' : Hom T' V'} {i' : Hom V V'}
    (hs : Square f g h i) (hs' : Square f' h h' i') :
    Square (f.trans f') g h' (i.trans i') where
  comm x := by rw [Hom.trans_apply, hs'.comm, hs.comm]; rfl
  pair x y hxy := by
    obtain ⟨z, hz, hz'⟩ := hs.pair (f' x) y hxy
    obtain ⟨w, hw, hw'⟩ := hs'.pair x z hz.symm
    exact ⟨w, hw, by rw [Hom.trans_apply, hw', hz']⟩
  rel h₁ h₂ := by
    refine hs'.rel h₁ (hs.rel ?_ h₂)
    rw [← hs'.comm, ← hs'.comm]
    exact f'.rel h₁
theorem id (f : Hom S T) : Square f (.id S) (.id T) f where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel := fun ht _ => ht
theorem price_eq (hs : Square f g h i) {h' : Hom T V'} {i' : Hom U V'}
    (hs' : Square f g h' i') {K : Type} [Field K] (p : ColdPrice K) :
    p.center V.view = p.center V'.view := by
  choose φ hφ iφ using fun x => hs.pair _ _ (hs'.comm x)
  have hr (s) (x y) :
      V.center.rel s (φ x) (φ y) ↔ V'.center.rel s x y := by
    constructor
    · intro hxy
      exact hs'.rel (by rw [← hφ, ← hφ]; exact h.rel hxy)
        (by rw [← iφ, ← iφ]; exact i.rel hxy)
    · intro hxy
      exact hs.rel (by rw [hφ, hφ]; exact h'.rel hxy)
        (by rw [iφ, iφ]; exact i'.rel hxy)
  let e : Hom V V' := ⟨φ, fun _ _ _ => (hr ..).mpr⟩
  refine e.price_eq ?_ (fun _ _ _ => (hr ..).mp) p
  intro x
  obtain ⟨y, hy, hy'⟩ := hs'.pair _ _ (hs.comm x)
  exact ⟨y, hs.inj ((hφ y).trans hy) ((iφ y).trans hy')⟩
theorem exists_of_surjective (g : Hom S U) (hf : Surjective f) :
    ∃ (V : State) (h : Hom T V) (i : Hom U V), Square f g h i := by
  let E := {xy : T.E × U.E // f xy.1 = g xy.2}
  have : Nonempty E := by
    obtain ⟨y⟩ := U.nonempty
    obtain ⟨x, hx⟩ := hf (g y)
    exact ⟨⟨(x, y), hx⟩⟩
  let V := State.mk E (T.center.comap (fun x => x.val.1) ⊔ U.center.comap (fun x => x.val.2))
  let h : Hom T V := ⟨fun x => x.val.1, fun _ _ _ hxy => hxy.1.1⟩
  let i : Hom U V := ⟨fun x => x.val.2, fun _ _ _ hxy => hxy.1.2⟩
  refine ⟨V, h, i, fun x => x.property, fun x y hxy => ⟨⟨(x, y), hxy⟩, rfl, rfl⟩, ?_⟩
  intro s x y ht hu
  refine ⟨⟨ht, hu⟩, ?_⟩
  intro hs
  exact Subtype.ext (Prod.ext (ht.2 hs) (hu.2 hs))
end Square
variable {f : Hom S T}
theorem Nominal.of_exists (h : ∀ U (g : Hom S U),
    ∃ (V : State) (j : Hom T V) (i : Hom U V),
      Square f g j i ∧ ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
        p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)) : Nominal f b ε := by
  intro U V g _ _ hs K _ p
  obtain ⟨_, _, _, hs', hp⟩ := h U g
  rw [hs.price_eq hs' p]
  exact hp p
theorem Nominal.interval (h : Nominal f b ε) {K : Type} [Field K] (p : ColdPrice K) :
    p.center T.view - p.center S.view ∈ Set.Icc b (b + ε) :=
  h (.id f) p
theorem Born.refl (S : State) : Born (.id S) 0 := by
  refine ⟨fun x => ⟨x, rfl⟩, 0, Nominal.of_exists ?_⟩
  intro U g
  exact ⟨_, _, _, (Square.id g).flip, fun _ _ _ => by simp⟩
theorem Born.mono (h : Born f ε) (hε : ε ≤ δ) : Born f δ := by
  obtain ⟨hs, b, hb⟩ := h
  refine ⟨hs, b, ?_⟩
  intro _ _ _ _ _ sq _ _ p
  exact ⟨(hb sq p).1, (hb sq p).2.trans (by gcongr)⟩
theorem Born.trans {g : Hom T U} (hf : Born f ε) (hg : Born g δ) :
    Born (f.trans g) (ε + δ) := by
  obtain ⟨hf, b, hb⟩ := hf
  obtain ⟨hg, c, hc⟩ := hg
  refine ⟨hf.comp hg, b + c, Nominal.of_exists ?_⟩
  intro S' i
  obtain ⟨T', h, _, sq⟩ := Square.exists_of_surjective i hf
  obtain ⟨U', _, _, sq'⟩ := Square.exists_of_surjective h hg
  refine ⟨_, _, _, sq.paste sq', ?_⟩
  intro K _ p
  obtain ⟨lb, ub⟩ := hb sq p
  obtain ⟨lb', ub'⟩ := hc sq' p
  exact ⟨by linarith, by linarith⟩
variable {g : Hom S U} {h : Hom T V} {i : Hom U V}
theorem Nominal.push (hb : Nominal f b ε) (sq : Square f g h i) : Nominal i b ε := by
  intro _ _ _ _ _ sq'
  exact hb (sq.flip.paste sq'.flip).flip
theorem Born.push (hb : Born f ε) (sq : Square f g h i) : Born i ε := by
  obtain ⟨hs, b, hb⟩ := hb
  exact ⟨sq.surj hs, b, hb.push sq⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
variable {S T : State} {A B : Type} {ε δ : ℝ}
variable {P : (T : State) → Hom S T → (T.E → A) → Prop}
variable {Q : (T : State) → Hom S T → (T.E → B) → Prop}
theorem Can.mono (h : Can S ε P) (hε : ε ≤ δ) : Can S δ P := by
  obtain ⟨T, f, hb, hx⟩ := h
  exact ⟨T, f, hb.mono hε, hx⟩
theorem Can.pure (x : S.E → A) (hε : 0 ≤ ε)
    (hx : ∀ T f, P T f (x ∘ f)) : Can S ε P :=
  ⟨S, .id S, (Born.refl S).mono hε, x, hx⟩
theorem Can.bind {budget : ℝ} (h : Can S ε P) (δ : ℝ) (hδ : ε + δ ≤ budget)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T δ (fun U g => Q U (f.trans g))) : Can S budget Q := by
  obtain ⟨T, f, hb, x, hx⟩ := h
  obtain ⟨U, g, hb', y, hy⟩ := k T f x hx
  exact ⟨U, f.trans g, (hb.trans hb').mono hδ, y, hy⟩
theorem Can.thenDo (h : Can S ε P)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T (δ - ε) (fun U g => Q U (f.trans g))) : Can S δ Q :=
  h.bind _ (by linarith) k
theorem Can.map (h : Can S ε P) (φ : S.E → A → B)
    (k : ∀ T f x, P T f x → Q T f (fun t => φ (f t) (x t))) :
    Can S ε Q := by
  refine h.thenDo ?_
  intro T f x hx
  exact .pure (fun t => φ (f t) (x t)) (by simp)
    fun U g => k U (f.trans g) (x ∘ g) (hx U g)
theorem Can.weaken {P' : (T : State) → Hom S T → (T.E → A) → Prop}
    (h : Can S ε P) (k : ∀ T f x, P T f x → P' T f x) :
    Can S ε P' :=
  h.map (fun _ x => x) k
theorem Can.push (h : Can S ε P) (g : Hom S T) :
    Can T ε (fun U i => P U (g.trans i)) := by
  obtain ⟨U, f, hb, x, hx⟩ := h
  obtain ⟨V, j, i, sq⟩ := Square.exists_of_surjective g hb.surj
  have comm : f.trans j = g.trans i := Hom.ext sq.comm
  refine ⟨V, i, hb.push sq, x ∘ j, ?_⟩
  intro W k
  change P W ((g.trans i).trans k) _
  rw [← comm]
  exact hx W (j.trans k)
theorem Can.prod (h : Can S ε P) (k : Can S δ Q) :
    Can S (ε + δ) fun U f (z : U.E → A × B) =>
      P U f (fun t => (z t).1) ∧ Q U f (fun t => (z t).2) := by
  refine h.bind δ le_rfl ?_
  intro T f x hx
  refine (k.push f).map (fun t y => (x t, y)) ?_
  intro U g y hy
  exact ⟨hx U g, hy⟩
theorem Can.pi {ι : Type} [Fintype ι] {A : ι → Type} {ε : ι → ℝ}
    {P : (i : ι) → (T : State) → Hom S T → (T.E → A i) → Prop}
    (h : ∀ i, Can S (ε i) (P i)) :
    Can S (∑ i, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i, P i T f (fun t => x t i) := by
  classical
  have : ∀ i, Nonempty (A i) := by
    intro i
    obtain ⟨T, _, _, x, _⟩ := h i
    exact T.nonempty.map x
  suffices h' : ∀ s : Finset ι, Can S (∑ i ∈ s, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i ∈ s, P i T f (fun t => x t i) from
    (h' Finset.univ).weaken fun _ _ _ hx i => hx i (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty => exact .pure (fun _ i => Classical.choice (this i)) (by simp) (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i).prod ih).map (fun _ z => Function.update z.2 i z.1) ?_
    rintro T f x ⟨hx, hy⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simpa using hx
    · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)] using hy j hjs
end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor
variable {S T : State} {b ε : ℝ}
def State.more (S : State) (V : View Plane S.E) : State :=
  State.mk S.E (S.view ⊔ V)
def State.add (S : State) (V : View Plane S.E) : Hom S (S.more V) :=
  ⟨id, fun _ _ _ h => ⟨h.1.1, h.2⟩⟩
def Hom.more (f : Hom S T) (V : View Plane S.E) :
    Hom (S.more V) (T.more (V.comap f)) := by
  refine ⟨f, ?_⟩
  intro s x y h
  have h' := f.rel (x := x) (y := y) (s := s) ⟨h.1.1, h.2⟩
  exact ⟨⟨h'.1, h.1.2⟩, h'.2⟩
theorem Square.more (f : Hom S T) (V : View Plane S.E) :
    Square f (S.add V) (T.add _) (f.more V) where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel h₁ h₂ := ⟨⟨h₁.1, h₂.1.2⟩, h₁.2⟩
theorem Nominal.more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E) :
    Nominal (f.more V) b ε :=
  h.push (Square.more ..)
theorem Born.more {f : Hom S T} (h : Born f ε) (V : View Plane S.E) :
    Born (f.more V) ε :=
  h.push (Square.more ..)
theorem Nominal.interval_more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center (T.view ⊔ V.comap f) - p.center (S.view ⊔ V) ∈ Set.Icc b (b + ε) :=
  (h.more V).interval p
variable {X : Type} [Finite X] [Nonempty X]
def State.fresh (S : State) (V : View Plane (S.E × X)) : State :=
  State.mk (S.E × X) (S.view.comap Prod.fst ⊔ V)
def Hom.fresh (S : State) (V : View Plane (S.E × X)) : Hom S (S.fresh V) :=
  ⟨Prod.fst, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Prod.fst (h.2 he)⟩⟩
theorem Hom.surjective_fresh (S : State) (V : View Plane (S.E × X)) :
    Function.Surjective (fresh S V) :=
  Prod.fst_surjective
theorem Nominal.fresh {V : View Plane (S.E × X)}
    (h : ∀ (T) (f : Hom S T) ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center (T.view.comap Prod.fst ⊔ V.comap (fun x => (f x.1, x.2))) -
        p.center T.view ∈ Set.Icc b (b + ε)) :
    Nominal (.fresh S V) b ε := by
  refine .of_exists ?_
  intro T f
  let r (x : T.E × X) := (f x.1, x.2)
  let W := V.comap r
  let g := Hom.fresh T W
  let j : Hom (S.fresh V) (T.fresh W) := ⟨r, by
    intro s x y hxy
    exact ⟨⟨(f.rel (g.rel hxy)).1, hxy.1.2⟩, fun he => congrArg r (hxy.2 he)⟩⟩
  refine ⟨_, j, g, ⟨fun _ => rfl, ?_, ?_⟩, h T f⟩
  · intro x y hxy
    exact ⟨(y, x.2), Prod.ext hxy.symm rfl, rfl⟩
  · intro s x y hj hg
    refine ⟨⟨hg.1, hj.1.2⟩, fun he => ?_⟩
    exact Prod.ext (hg.2 he) (congrArg (Prod.snd : S.E × X → X) (hj.2 he))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Wall ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
open Cell
private def triangle (a b : Plane) : Cell :=
  seg (a + b) ⊔ seg (a - b)
private def perp (v : Plane) : Plane :=
  !₂[v 1, -v 0]
private def axial (Q : ℝ) (v : Plane) : Plane :=
  Q ^ 210 • -NormedSpace.normalize v
private def transverse (Q : ℝ) (v : Plane) : Plane :=
  (3 * Q ^ 10) • perp (NormedSpace.normalize v)
def wall (Q : ℝ) (v : Plane) : Cell :=
  triangle (axial Q v) (transverse Q v)
private lemma perp_neg (v : Plane) : perp (-v) = -perp v := by
  ext i; fin_cases i <;> simp [perp]
private lemma perp_norm (v : Plane) : ‖perp v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_norm_sq, plane_norm_sq]
  simp [perp, add_comm]
private lemma wall_neg (Q : ℝ) (v : Plane) :
    wall Q (-v) = triangle (-axial Q v) (-transverse Q v) := by
  simp [wall, axial, transverse, perp_neg]
lemma gap_tips (Q : ℝ) :
    ∃ v : Plane, v ≠ 0 ∧
      seg !₂[3 * Q ^ 10, -(Q ^ 210)] ≤ wall Q v ∧
      seg !₂[3 * Q ^ 10,   Q ^ 210] ≤ wall Q (-v) := by
  let v : Plane := !₂[0, 1]
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, plane_norm_sq]
    simp [v]
  have hn := NormedSpace.normalize_eq_self_of_norm_eq_one hv
  refine ⟨v, norm_pos_iff.mp (hv ▸ zero_lt_one), ?_, ?_⟩
  · have : axial Q v + transverse Q v = !₂[3 * Q ^ 10, -(Q ^ 210)] := by
      rw [axial, transverse, hn]
      ext i; fin_cases i <;> simp [v, perp]
    rw [← this, wall, triangle]
    exact le_sup_left
  · have : -axial Q v - -transverse Q v = !₂[3 * Q ^ 10, Q ^ 210] := by
      rw [axial, transverse, hn]
      ext i; fin_cases i <;> simp [v, perp]
    rw [← this, wall_neg, triangle]
    exact le_sup_right
private lemma norm_le_components (P : Plane) {n : Plane} (hn : ‖n‖ = 1) :
    ‖P‖ ≤ |⟪n, P⟫| + |⟪perp n, P⟫| := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖P‖ ^ 2 = ‖n‖ ^ 2 * ‖P‖ ^ 2 := by rw [hn, one_pow, one_mul]
    _ = ⟪n, P⟫ ^ 2 + ⟪perp n, P⟫ ^ 2 := by
      rw [plane_norm_sq, plane_norm_sq, plane_inner, plane_inner]
      simp [perp]; ring
    _ ≤ _ := by
      rw [add_sq, sq_abs, sq_abs]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
private lemma triangle_support (a b P : Plane) :
    ⟪a, P⟫ + |⟪b, P⟫| ≤ (triangle a b).support P := by
  simp only [triangle, support_sup, PL.sup_apply, support_seg, inner_add_left, inner_sub_left]
  rw [abs_eq_max_neg, add_max]
  exact max_le_max (le_max_left ..) (le_max_left ..)
variable {Q : ℝ} {v : Plane}
lemma wall_support (hQ : 1 ≤ Q) (hv : v ≠ 0)
    {P : Plane} (hp : ⟪v, P⟫ ≤ 0) :
    Q * ‖P‖ ≤ (wall Q v).support P := by
  have q := zero_le_one.trans hQ
  have hn : ⟪NormedSpace.normalize v, P⟫ ≤ 0 := by
    rw [NormedSpace.normalize, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hp
  apply (mul_le_mul_of_nonneg_left
    (norm_le_components P (NormedSpace.norm_normalize hv)) q).trans
  unfold wall
  apply le_trans _ (triangle_support ..)
  rw [mul_add, axial, transverse, real_inner_smul_left, inner_neg_left,
    ← abs_of_nonpos hn, real_inner_smul_left, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 3 * Q ^ 10)]
  gcongr
  · exact le_self_pow₀ hQ (by decide)
  · exact (le_self_pow₀ (n := 10) hQ (by decide)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
private lemma overlap_bound (u x y a : ℝ) (hu : 0 ≤ u) (e : x + y = a + a) :
    let h := max u (max (max x 0) (max y 0))
    let k := max u (max (max (-x) 0) (max (-y) 0))
    h + k + (max a 0 + max a 0) ≤ u + max h k + (max x 0 + max y 0) := by
  intro h k
  have aux (x y : ℝ) :
      max u (max (max x 0) (max y 0)) ≤ u + (max x 0 + max y 0) := by
    have hx := le_max_right x 0
    have hy := le_max_right y 0
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    have : h ≤ u + (max x 0 + max y 0) := aux x y
    linarith [le_max_right h k]
  · rw [max_eq_left ha]
    have rel (z : ℝ) : max (-z) 0 = max z 0 - z := by
      rw [← max_sub_sub_right, sub_self, zero_sub, max_comm]
    have : k ≤ u + (max (-x) 0 + max (-y) 0) := aux (-x) (-y)
    rw [rel, rel] at this
    linarith [le_max_left h k]
private lemma defect_set (U : Cell) (a b : Plane) :
    let A := U ⊔ triangle a b
    let B := U ⊔ triangle (-a) (-b)
    A + B + (seg a + seg a) ≤
      U + (A ⊔ B) + (seg (a + b) + seg (a - b)) := by
  dsimp only
  rw [← support_le_support]
  intro P
  simp only [triangle, ← neg_add, ← neg_sub', support_add, support_sup,
    PL.add_apply, PL.sup_apply, support_seg, inner_neg_left]
  apply overlap_bound _ _ _ _ (U.support_nonneg_apply P)
  rw [inner_add_left, inner_sub_left]
  ring
private lemma defect_norm (a b : Plane) :
    (‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖)) * ‖a‖ ≤ ‖b‖ ^ 2 := by
  linarith [parallelogram_law_with_norm ℝ a b,
    sq_nonneg (‖a + b‖ - ‖a‖), sq_nonneg (‖a - b‖ - ‖a‖)]
private lemma axial_norm (Q : ℝ) (hv : v ≠ 0) :
    ‖axial Q v‖ = Q ^ 210 := by
  rw [axial, norm_smul, norm_neg, NormedSpace.norm_normalize hv,
    Real.norm_of_nonneg (by positivity), mul_one]
private lemma transverse_norm (Q : ℝ) (hv : v ≠ 0) :
    ‖transverse Q v‖ = 3 * Q ^ 10 := by
  rw [transverse, norm_smul, perp_norm, NormedSpace.norm_normalize hv,
    Real.norm_of_nonneg (by positivity), mul_one]
lemma wall_defect (hQ : 0 < Q) (hv : v ≠ 0) (U : Cell) :
    let A := U ⊔ wall Q v
    let B := U ⊔ wall Q (-v)
    A.width + B.width - U.width - (A ⊔ B).width ≤ 9 / Q ^ 190 := by
  let a := axial Q v
  let b := transverse Q v
  rw [wall_neg]
  have h := width_mono (defect_set U a b)
  simp only [width_add, width_seg] at h
  calc
    _ ≤ ‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖) := by
      unfold wall
      linarith only [h]
    _ ≤ ‖b‖ ^ 2 / ‖a‖ :=
      (le_div_iff₀ (by rw [show ‖a‖ = _ from axial_norm Q hv]; positivity)).mpr
        (defect_norm ..)
    _ = _ := by
      rw [transverse_norm Q hv, axial_norm Q hv]
      field_simp
      ring
lemma wall_width (hQ : 1 ≤ Q) (hv : v ≠ 0) (U : Cell) :
    (U ⊔ wall Q v).width - U.width ≤ 8 * Q ^ 210 := by
  let a := axial Q v
  let b := transverse Q v
  apply (sub_le_iff_le_add'.mpr (U.width_sup_le _)).trans
  apply ((seg (a + b)).width_sup_le (seg (a - b))).trans
  rw [width_seg, width_seg]
  have h10 : Q ^ 10 ≤ Q ^ 210 := pow_le_pow_right₀ hQ (by decide)
  linarith [norm_add_le a b, norm_sub_le a b, axial_norm Q hv, transverse_norm Q hv]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Compose ===
section
noncomputable section
open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
open Birth
private def loss (Q : ℝ) (d : ℕ) : ℝ := (2 ^ d - 1) / Q ^ 160
private def growth (Q : ℝ) (d : ℕ) : ℝ := d * (1001 * log Q)
variable {n : ℕ} {Q : ℝ}
private lemma depth (f : Fan n) (q : 10000 ≤ Q) (hn : n ≤ Q) :
    ∃ d, f.Search ∅ d ∧ loss Q d ≤ 1 / Q ∧
      growth Q d ≤ 10000 * log Q ^ 2 ∧ Q + growth Q d ≤ Q ^ 4 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ n + 2 by omega)
    (show (1 : ℕ) < 2 by decide)
  let d := k + 1 + 1
  refine ⟨d, f.search _ hi.le, ?_⟩
  have pow_bd : (2 : ℝ) ^ d ≤ Q ^ 2 := by
    have : (2 : ℝ) ^ k ≤ n + 2 := by exact_mod_cast lo
    rw [pow_succ, pow_succ]
    nlinarith
  constructor
  · unfold loss
    rw [div_le_div_iff₀ (by positivity) q0, one_mul]
    calc
      _ ≤ Q ^ 2 * Q := by gcongr; linarith
      _ = Q ^ 3 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ q1 (by decide)
  have depth_bd : d ≤ 4 * log Q := by
    have l := log_le_log (by positivity) pow_bd
    rw [log_pow, log_pow] at l
    have : (d : ℝ) * (1 - (2 : ℝ)⁻¹) ≤ _ :=
      mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num))
        (by positivity)
    push_cast at l
    linarith
  have lp := log_nonneg q1
  have growth_bd : growth Q d ≤ 10000 * log Q ^ 2 := by
    calc
      _ ≤ 4 * log Q * (1001 * log Q) := by unfold growth; gcongr
      _ ≤ _ := by nlinarith
  refine ⟨growth_bd, ?_⟩
  calc
    _ ≤ Q + 10000 * log Q ^ 2 := by gcongr
    _ ≤ Q ^ 3 + Q * Q ^ 2 := by
      have q3 : Q ≤ Q ^ 3 := le_self_pow₀ q1 (by decide)
      have := log_le_self q0.le
      gcongr
    _ = 2 * Q ^ 3 := by ring
    _ ≤ Q ^ 4 := by rw [pow_succ' Q 3]; gcongr; linarith
private def place (Q : ℝ) (U : Cell) (path : Finset Plane) : Cell :=
  U ⊔ path.sup (wall Q)
private lemma place_insert (Q : ℝ) (U : Cell) (path : Finset Plane) (v : Plane) :
    place Q U (insert v path) = place Q U path ⊔ wall Q v := by
  rw [place, place, Finset.sup_insert, sup_assoc, sup_comm (wall Q v)]
variable {K : Type} [Field K]
private lemma recursive (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v)))
    (U : Cell) (f : Fan n) {path : Finset Plane} {d : ℕ} (tree : f.Search path d)
    (S : State) (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h)
    (cap : h + growth Q d ≤ Q ^ 4)
    (wx : ∀ e, WidthLE (x e) h)
    (hx : S.center.HoldsOn (place Q U path) x) :
    Can S (loss Q d) fun T g (y : T.E → Bin n → 𝓞 K) =>
      (∀ e, ∑ i, y e i = x (g e)) ∧
      (∀ i, T.center.HoldsOn (place Q U (f.sides i)) (fun e => y e i)) ∧
      ∀ e i, WidthLE (y e i) (h + growth Q d) := by
  have q0 : 0 < Q := by linarith
  have lp : 0 ≤ log Q := log_nonneg (by linarith)
  have gp (d : ℕ) : 0 ≤ growth Q d := by unfold growth; positivity
  induction tree generalizing S h with
  | @leaf path d i hi =>
    refine Can.pure (fun e j => if j = i then x e else 0) ?_ ?_
    · unfold loss
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    intro T g
    dsimp only [Function.comp_def]
    refine ⟨by simp, ?_, ?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        simp only [↓reduceIte]
        exact (hx.pull g.map).subset
          (show place Q U (f.sides i) ≤ place Q U path from
            sup_le_sup le_rfl (Finset.sup_mono hi))
      · simp only [if_neg eq]
        exact fun _ _ => View.holds_const ..
    · intro e j
      split
      · exact (wx _).mono (le_add_of_nonneg_right (gp _))
      · exact WidthLE.zero
  | @branch path d v hv _ _ plus minus =>
    have cur : h ≤ Q ^ 4 := (le_add_of_nonneg_right (gp _)).trans cap
    refine Can.bind (split v hv S _ x h0 cur wx hx) (loss Q d + loss Q d) ?_ ?_
    · exact le_of_eq (by unfold loss; rw [pow_succ]; ring)
    intro T a y hy
    have next0 : 0 ≤ h + 1000 * log Q := by positivity
    have step : h + 1000 * log Q + growth Q d + log 2 ≤ h + growth Q (d + 1) := by
      unfold growth
      push_cast
      linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ Q by linarith)]
    have nextcap : h + 1000 * log Q + growth Q d ≤ Q ^ 4 :=
      (le_add_of_nonneg_right (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans (step.trans cap)
    obtain ⟨-, hh, hh', hw, hw'⟩ := hy T (.id T)
    have pair := (plus T (fun e => (y e).1) next0 nextcap hw (by
      rw [place_insert]; exact hh)).prod
      (minus T (fun e => (y e).2) next0 nextcap hw' (by
        rw [place_insert]; exact hh'))
    refine pair.map (fun _ z i => z.1 i + z.2 i) ?_
    rintro N g z ⟨⟨sp, hp, wp⟩, ⟨sm, hm, wm⟩⟩
    refine ⟨?_, fun i => (hp i).map₂ (hm i) (· + ·), ?_⟩
    · intro e
      rw [Finset.sum_add_distrib, sp e, sm e]
      exact (hy N g).1 e
    · exact fun e i => ((wp e i).add_same (wm e i)).mono step
theorem splitting_of_binary [NumberField K] (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v))) :
    Splitting K Q where
  split f hn := by
    refine ⟨fun i => (f.sides i).sup (wall Q), ?_, ?_⟩
    · intro i P h
      rw [mem_inside_iff] at h
      push Not at h
      obtain ⟨v, hv, hp⟩ := h
      exact (wall_support (by linarith : 1 ≤ Q) (f.side_ne_zero hv) hp).trans
        (Cell.support_mono (Finset.le_sup (f := wall Q) hv) P)
    · intro S U x h h0 hn' wx hx
      obtain ⟨d, tree, loss_bd, growth_bd, cap⟩ := depth f q hn
      refine ((recursive q split U f tree S x h0 (by linarith) wx (by
          simpa only [place, Finset.sup_empty, sup_bot_eq] using hx)).mono loss_bd).weaken ?_
      rintro T a y ⟨s, h, w⟩
      exact ⟨s, h, fun e i => (w e i).mono (by linarith)⟩
  gap := by
    intro S U x h h0 hn wx hx
    obtain ⟨v, hv, lo, hi⟩ := gap_tips Q
    refine (split v hv S U x h0 hn wx hx).weaken ?_
    rintro T g y ⟨s, ha, hb, w⟩
    exact ⟨s, ha.subset (sup_le_sup le_rfl lo), hb.subset (sup_le_sup le_rfl hi), w⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Binary ===
section
noncomputable section
open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
open Birth
variable {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h)
variable {E : Type} (x : E → 𝓞 K) (A B : Cell)
private def gadget : View Plane (E × P.G) :=
  View.copies A.vertices Prod.snd ⊔
    View.copies B.vertices (fun z => P.tag (x z.1 - P.rep z.2))
private lemma gadget_has (wx : ∀ e, WidthLE (x e) h)
    {b : Plane} (hb : b ∈ B.vertices) :
    (gadget P x A B).Has b (fun z => x z.1 - P.rep z.2) :=
  fun _ _ he => P.tag_inj (wx _) (wx _) (he.2 hb)
private lemma read_le_gadget (V : View Plane E) (wx : ∀ e, WidthLE (x e) h) :
    V.read (fun e => P.red (x e)) ![A.vertices, B.vertices] ≤
      ((V.comap Prod.fst ⊔ gadget P x A B).comap (fun z => (z.base, z.part 0))).center := by
  have second (z : Shares (Fin 2) (fun e => P.red (x e))) :
      z.part 1 = P.red (x z.base - P.rep (z.part 0)) := by
    rw [map_sub, P.red_rep, eq_sub_iff_add_eq, add_comm]
    simpa only [finsum_eq_sum_of_fintype, Fin.sum_univ_two] using z.sum_part
  intro a z z' he
  refine ⟨he.1.1, fun h => congrArg Shares.part (he.2 h), ?_⟩
  intro i ha
  fin_cases i
  · exact he.1.2.1 ha
  · change z.part 1 = z'.part 1
    rw [second, second]
    exact congrArg P.red (gadget_has P x A B wx ha he.1.2)
private def zeroShares {G : Type} [AddCommGroup G] (g : G) :
    Shares (Fin 2) (fun _ : Unit => (0 : G)) where
  base := ()
  part := ![g, -g]
  sum_part := by simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
private lemma diagonal_le_read (G : Type) [AddCommGroup G] :
    View.copies (A ⊔ B).vertices (id : G → G) ≤
      ((⊥ : View Plane Unit).read (fun _ => (0 : G))
        ![A.vertices, B.vertices]).comap zeroShares := by
  classical
  intro a g g' he ha
  rcases Finset.mem_union.mp (A.vertices_sup_subset B ha) with h | h
  · exact he.2.2 0 h
  · exact neg_injective (show -g = -g' from he.2.2 1 h)
private lemma combine (q : 10000 ≤ Q)
    (u a b j : ℝ) (hub : u ≤ b)
    (cost : b - u ≤ 8 * Q ^ 210)
    (defect : a + b - u - j ≤ 9 / Q ^ 190) :
    a * log (Nat.card P.G) + (b - u) * log (Nat.card P.H) ≤
      j * log (Nat.card P.G) + 1 / Q ^ 160 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := by linarith
  let g := log (Nat.card P.G)
  have g0 : 0 ≤ g := log_nonneg (by exact_mod_cast (Nat.card_pos (α := P.G)))
  rw [← sub_le_iff_le_add']
  calc
    _ = (a + b - u - j) * g + (b - u) * (log (Nat.card P.H) - g) := by dsimp [g]; ring
    _ ≤ (9 / Q ^ 190) * Q ^ 6 + (8 * Q ^ 210) * (1 / Q ^ 496) := by
      apply add_le_add (mul_le_mul defect P.log_G g0 (by positivity))
      exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr P.log_H)
        (sub_nonneg.mpr hub)).trans
          (mul_le_mul_of_nonneg_right cost (by positivity))
    _ = 9 / Q ^ 184 + 8 / Q ^ 286 := by field_simp
    _ ≤ 9 / Q ^ 161 + 8 / Q ^ 161 := by gcongr <;> decide
    _ ≤ 1 / Q ^ 160 := by
      rw [← add_div]
      field_simp
      linarith
section Price
variable {F : Type} [Field F] [Finite E] [Nonempty E]
  (p : ColdPrice F) (V : View Plane E)
private lemma lower (wx : ∀ e, WidthLE (x e) h) :
    (A ⊔ B).width * log (Nat.card P.G) ≤
      p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V := by
  let s := ![A.vertices, B.vertices]
  let r (e : E) := P.red (x e)
  calc
    _ = p.center (View.copies (A ⊔ B).vertices (id : P.G → P.G)) := by
      rw [p.center_copies_width, Cell.hull_vertices]
    _ ≤ p.baseline P.G s :=
      (p.center_mono (diagonal_le_read A B P.G)).trans (p.center_comap_le ..)
    _ ≤ p.center (V.read r s) - p.center V :=
      sub_nonneg.mp (p.maskCost_nonneg V r s)
    _ ≤ _ := by
      gcongr
      refine (p.center_mono (read_le_gadget P x A B V wx)).trans ?_
      rw [p.center_center]
      exact p.center_comap_le ..
private lemma upper (U : Cell) (ha : U ≤ A) (hb : U ≤ B)
    (hx : V.center.HoldsOn U x) :
    p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V ≤
      A.width * log (Nat.card P.G) + (B.width - U.width) * log (Nat.card P.H) := by
  let W := V.prod (View.copies A.vertices (id : P.G → P.G))
  have hw : p.center W = p.center V + A.width * log (Nat.card P.G) := by
    rw [p.center_prod, p.center_copies_width, Cell.hull_vertices]
  have hg : W.center.HoldsOn A Prod.snd :=
    View.holdsOn_vertices_iff.mp (fun a ha =>
      View.Holds.actual fun _ _ hz => hz.1.2 ha)
  have hx' : W.center.HoldsOn U (fun z => x z.1) :=
    hx.pull_center (le_sup_left.trans W.le_center)
  let y (z : E × P.G) := P.tag (x z.1 - P.rep z.2)
  have hy : W.center.HoldsOn U y :=
    hx'.map₂ (hg.subset ha) (fun a g => P.tag (a - P.rep g))
  have reveal := p.center_reveal_width W y U B.vertices hy
  rw [Cell.hull_vertices, sup_eq_right.mpr hb, hw] at reveal
  rw [gadget, ← sup_assoc, sub_le_iff_le_add', ← add_assoc]
  exact reveal
end Price
theorem binary (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ v : Plane, v ≠ 0 →
      Binary K Q (wall Q v) (wall Q (-v)) := by
  obtain ⟨C, pads⟩ := pads_exist K
  refine ⟨max 10000 C, ?_⟩
  intro Q hQ v hv S U x h h0 h4 wx hx
  obtain ⟨q, hc⟩ := max_le_iff.mp hQ
  obtain ⟨P⟩ := pads Q hc h0 h4
  let A := U ⊔ wall Q v
  let B := U ⊔ wall Q (-v)
  let G := gadget P x A B
  have nominal : Nominal (.fresh S G) ((A ⊔ B).width * log (Nat.card P.G))
      (1 / Q ^ 160) := by
    apply Nominal.fresh
    intro T f F _ p
    constructor
    · exact lower P (x ∘ f) A B p T.view (fun _ => wx _)
    · apply (upper P (x ∘ f) A B p T.view U le_sup_left le_sup_left
        (hx.pull f.map)).trans
      have q1 : 1 ≤ Q := by linarith
      exact combine P q _ _ _ _ (Cell.width_mono le_sup_left)
        (wall_width q1 (neg_ne_zero.mpr hv) U)
        (wall_defect (zero_lt_one.trans_le q1) hv U)
  let a (z : S.E × P.G) := P.rep z.2
  let b (z : S.E × P.G) := x z.1 - P.rep z.2
  have ha : (S.fresh G).center.HoldsOn A a :=
    View.holdsOn_vertices_iff.mp fun _ ha =>
      View.Holds.actual fun _ _ hz => congrArg P.rep (hz.1.2.1 ha)
  have hb : (S.fresh G).center.HoldsOn B b :=
    View.holdsOn_vertices_iff.mp fun _ hb =>
      View.Holds.actual fun _ _ hz => gadget_has P x A B wx hb hz.1.2
  refine ⟨S.fresh G, .fresh S G, ⟨Hom.surjective_fresh S G, _, nominal⟩,
    (fun z => (a z, b z)), ?_⟩
  intro T f
  exact ⟨fun _ => add_sub_cancel _ _, ha.pull f.map, hb.pull f.map,
    fun _ => P.rep_width _, fun _ => P.sub_width (wx _) _⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
theorem splitting : SplittingThm := by
  intro K _ _
  obtain ⟨C, h⟩ := binary K
  exact ⟨max 10000 C, fun Q hQ =>
    splitting_of_binary (max_le_iff.mp hQ).1 (h Q (max_le_iff.mp hQ).2)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end


theorem OMA.solution : OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H1_R1.H2 :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.splitting
