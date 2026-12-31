import OMAStatements.S_mo_145963
import Mathlib

-- Source: Joseph O'Rourke's Q1 Addendum, https://mathoverflow.net/questions/145963
-- Source: Abhinav Kumar on exterior lattice gaps, https://mathoverflow.net/a/146425
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc7aa0533b1e9349cd7b43dab72d6ac7872f9999/proofs/mo-145963.lean

open Filter
open OMA.S_mo_145963

namespace OMA.P_mo_145963

/-- The squared norm of a lattice point is the integer `a ^ 2 + b ^ 2`. -/
lemma norm_sq_latticePt (q : ℤ × ℤ) : ‖latticePt q‖ ^ 2 = ((q.1 ^ 2 + q.2 ^ 2 : ℤ) : ℝ) := by
  unfold latticePt
  rw [Complex.sq_norm]
  have h := Complex.normSq_add_mul_I (q.1 : ℝ) (q.2 : ℝ)
  push_cast at h ⊢
  rw [h]

/-- For large radius there is a lattice point in the open annulus of width `ε` just outside the circle. -/
lemma exists_lattice (ε : ℝ) (hε : 0 < ε) (r : ℝ) (h1 : 1 ≤ r) (h2 : 5 / ε ^ 2 ≤ r) :
    ∃ q : ℤ × ℤ, r < ‖latticePt q‖ ∧ ‖latticePt q‖ < r + ε := by
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hre : 5 ≤ r * ε ^ 2 := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp h2
  set a : ℕ := ⌊r⌋₊ with ha
  have ha1 : (a : ℝ) ≤ r := Nat.floor_le hr0
  have ha2 : r < (a : ℝ) + 1 := Nat.lt_floor_add_one r
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  set s : ℝ := r ^ 2 - (a : ℝ) ^ 2 with hs
  have hs0 : 0 ≤ s := by rw [hs]; nlinarith
  have hs2 : s < 2 * r := by rw [hs]; nlinarith
  set t : ℝ := Real.sqrt s with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg s
  have htt : t ^ 2 = s := Real.sq_sqrt hs0
  set b : ℕ := ⌊t⌋₊ + 1 with hb
  have hb1 : t < (b : ℝ) := by
    rw [hb]; push_cast; exact Nat.lt_floor_add_one t
  have hb2 : (b : ℝ) ≤ t + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le ht0]
  have key : 2 * t + 1 < 2 * r * ε := by
    have hpos : 0 ≤ 2 * r * ε := by positivity
    have hsq : (2 * t + 1) ^ 2 < (2 * r * ε) ^ 2 := by
      have e1 : (2 * r * ε) ^ 2 = 4 * r * (r * ε ^ 2) := by ring
      have e2 : 20 * r ≤ 4 * r * (r * ε ^ 2) := by nlinarith
      nlinarith [sq_nonneg (t - 1)]
    exact lt_of_pow_lt_pow_left₀ 2 hpos hsq
  have hn : ‖latticePt ((a : ℤ), (b : ℤ))‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [norm_sq_latticePt]; push_cast; ring
  refine ⟨((a : ℤ), (b : ℤ)), lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_⟩
  · rw [hn]; nlinarith
  · rw [hn]
    have hbb : (b : ℝ) ^ 2 ≤ (t + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ε]

/-- The set of jump targets from a given point is finite. -/
lemma finite_canJump (ε : ℝ) (p : ℂ) : {q : ℤ × ℤ | CanJump ε p q}.Finite := by
  set N : ℤ := ⌈‖p‖ + ε⌉ with hN
  apply Set.Finite.subset ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N))
  rintro ⟨x, y⟩ ⟨_, hq⟩
  have hb : ‖latticePt (x, y)‖ ≤ (N : ℝ) := by
    have := Int.le_ceil (‖p‖ + ε)
    rw [hN]; linarith
  have bound (z : ℤ) (hz : |(z : ℝ)| ≤ ‖latticePt (x, y)‖) : z ∈ Set.Icc (-N) N := by
    rw [Set.mem_Icc, ← abs_le, ← Int.cast_le (R := ℝ), Int.cast_abs]
    exact hz.trans hb
  exact ⟨bound x (by simpa [latticePt] using Complex.abs_re_le_norm (latticePt (x, y))),
    bound y (by simpa [latticePt] using Complex.abs_im_le_norm (latticePt (x, y)))⟩

/-- If some jump target exists then a next jump target exists. -/
lemma exists_next (ε : ℝ) (p : ℂ) (h : ∃ q, CanJump ε p q) : ∃ q, IsNextJump ε p q := by
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image {q : ℤ × ℤ | CanJump ε p q}
    (fun q => toLex (ccwAngle p (latticePt q), ‖latticePt q‖)) (finite_canJump ε p) h
  refine ⟨q, hq, fun q' hq' => ?_⟩
  have := hmin q' hq'
  rw [Prod.Lex.toLex_le_toLex] at this
  exact this

/-- Main construction. -/
lemma spiral (ε : ℝ) (hε : 0 < ε) (r0 : ℝ) (h1 : 1 ≤ r0) (h2 : 5 / ε ^ 2 ≤ r0) :
    SpiralsToInfinity r0 ε := by
  have step' : ∀ x : {p : ℂ // r0 ≤ ‖p‖}, ∃ y : {p : ℂ // r0 ≤ ‖p‖},
      ∃ q : ℤ × ℤ, IsNextJump ε x.1 q ∧ y.1 = latticePt q := by
    intro x
    obtain ⟨a, ha, hb⟩ := exists_lattice ε hε ‖x.1‖ (h1.trans x.2) (h2.trans x.2)
    obtain ⟨q, hq⟩ := exists_next ε x.1 ⟨a, ha, by linarith⟩
    exact ⟨⟨latticePt q, x.2.trans hq.1.1.le⟩, q, hq, rfl⟩
  choose f hf using step'
  have hr0 : r0 ≤ ‖(r0 : ℂ)‖ := by
    rw [Complex.norm_real]; exact le_abs_self r0
  let P : ℕ → {p : ℂ // r0 ≤ ‖p‖} := fun n => Nat.rec ⟨(r0 : ℂ), hr0⟩ (fun _ x => f x) n
  have hstep : ∀ i : ℕ, ∃ q : ℤ × ℤ, IsNextJump ε (P i).1 q ∧ (P (i + 1)).1 = latticePt q :=
    fun i => hf (P i)
  refine ⟨fun i => (P i).1, rfl, hstep, ?_⟩
  -- After the initial jump the squared radii form a strictly increasing sequence in ℕ.
  have discrete : ∀ i : ℕ, ∃ k : ℕ, ‖(P (i + 1)).1‖ ^ 2 = (k : ℝ) := by
    intro i
    obtain ⟨q, _, hq⟩ := hstep i
    refine ⟨(q.1 ^ 2 + q.2 ^ 2).natAbs, ?_⟩
    rw [hq, norm_sq_latticePt, Nat.cast_natAbs, abs_of_nonneg (by positivity)]
  choose k hk using discrete
  have increasing : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro i
    obtain ⟨q, hq, he⟩ := hstep (i + 1)
    rw [← Nat.cast_lt (α := ℝ), ← hk i, ← hk (i + 1), he]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hq.1.1
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [increasing.tendsto_atTop.eventually (eventually_ge_atTop ⌈b ^ 2⌉₊)] with i hi
  exact le_of_sq_le_sq ((Nat.le_ceil _).trans ((Nat.cast_le.mpr hi).trans (hk i).ge)) (norm_nonneg _)

end OMA.P_mo_145963

theorem OMA.solution : type_of% @OMA.S_mo_145963.main := by
  intro ε hε
  refine ⟨max 1 (5 / ε ^ 2), fun r0 hR _ => ?_⟩
  exact OMA.P_mo_145963.spiral ε hε r0 ((le_max_left _ _).trans hR) ((le_max_right _ _).trans hR)
