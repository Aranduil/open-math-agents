import OMAStatements.S_mo_313322_c2
import Mathlib

/-!
Model: `S` is the part of the cylinder `[0,1] × (closed unit disc)` where `x = 0` or `|w| = 1`.
A function on the cylinder which is continuous and holomorphic in `w`, and has no zero on `S`, has
no zero at all (move `x` from `0` to `1` with the minimum modulus principle). The algebra `A`
consists of the bounded continuous functions on `ℕ × S` whose `n`-th slices approach such
functions. It is closed under inverses, so the points of `ℕ × S` determine all spectra. The value
at the hidden point `(1, 0)` along a branch of the binary tree gives a character, and these
characters lie in uncountably many disjoint open sets.
-/

namespace OMA.P_mo_313322_c2

open OMA.S_mo_313322_c2 WeakDual Metric Set Filter Topology BoundedContinuousFunction

/-! ### The cylinder -/

/-- The cylinder. -/
def Z : Set (ℝ × ℂ) := Icc 0 1 ×ˢ closedBall 0 1

/-- Its visible part. -/
def S : Set (ℝ × ℂ) := {p | p ∈ Z ∧ (p.1 = 0 ∨ ‖p.2‖ = 1)}

lemma Z_compact : IsCompact Z := isCompact_Icc.prod (isCompact_closedBall _ _)

/-- Continuous on the cylinder and holomorphic in the disc variable. -/
def Hol (g : ℝ × ℂ → ℂ) : Prop :=
  ContinuousOn g Z ∧ ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun w => g (x, w)) (ball 0 1)

lemma mem_Z {x : ℝ} {w : ℂ} : (x, w) ∈ Z ↔ x ∈ Icc (0 : ℝ) 1 ∧ ‖w‖ ≤ 1 := by
  simp [Z]

lemma Hol.slice {g : ℝ × ℂ → ℂ} (hg : Hol g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    DiffContOnCl ℂ (fun w => g (x, w)) (ball 0 1) := by
  refine ⟨hg.2 x hx, ?_⟩
  rw [closure_ball _ one_ne_zero]
  refine hg.1.comp (by fun_prop) fun w hw => mem_Z.2 ⟨hx, by simpa using hw⟩

lemma Hol.const (c : ℂ) : Hol fun _ => c :=
  ⟨continuousOn_const, fun _ _ => differentiableOn_const _⟩

lemma Hol.add {g h : ℝ × ℂ → ℂ} (hg : Hol g) (hh : Hol h) : Hol fun p => g p + h p :=
  ⟨hg.1.add hh.1, fun x hx => (hg.2 x hx).add (hh.2 x hx)⟩

lemma Hol.mul {g h : ℝ × ℂ → ℂ} (hg : Hol g) (hh : Hol h) : Hol fun p => g p * h p :=
  ⟨hg.1.mul hh.1, fun x hx => (hg.2 x hx).mul (hh.2 x hx)⟩

lemma slice_min {g : ℝ × ℂ → ℂ} (hg : Hol g) {δ : ℝ} (hδ : 0 < δ) (hS : ∀ p ∈ S, δ ≤ ‖g p‖)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h0 : ∀ w : ℂ, ‖w‖ ≤ 1 → g (x, w) ≠ 0) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → δ ≤ ‖g (x, w)‖ := by
  intro w hw
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hd : DiffContOnCl ℂ (fun w => (g (x, w))⁻¹) (ball 0 1) :=
    (hg.slice hx).inv fun z hz => h0 z (by rw [hcl] at hz; simpa using hz)
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le (C := δ⁻¹) isBounded_ball hd (z := w)
    (fun z hz => by
      rw [frontier_ball _ one_ne_zero] at hz
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have := hS (x, z) ⟨mem_Z.2 ⟨hx, hz1.le⟩, Or.inr hz1⟩
      rw [norm_inv]
      exact inv_anti₀ hδ this)
    (by rw [hcl]; simpa using hw)
  rw [norm_inv] at hb
  exact (inv_le_inv₀ (norm_pos_iff.2 (h0 w hw)) hδ).1 hb

/-- No zero on the visible part, no zero at all. -/
lemma lower {g : ℝ × ℂ → ℂ} (hg : Hol g) {δ : ℝ} (hδ : 0 < δ) (hS : ∀ p ∈ S, δ ≤ ‖g p‖) :
    ∀ p ∈ Z, δ ≤ ‖g p‖ := by
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    (Z_compact.uniformContinuousOn_of_continuous hg.1) (δ / 2) (by positivity)
  have step : ∀ x ∈ Icc (0 : ℝ) 1, (∀ w : ℂ, ‖w‖ ≤ 1 → δ ≤ ‖g (x, w)‖) →
      ∀ y ∈ Icc (0 : ℝ) 1, dist x y < η → ∀ w : ℂ, ‖w‖ ≤ 1 → δ ≤ ‖g (y, w)‖ := by
    intro x hx h y hy hxy
    refine slice_min hg hδ hS hy fun w hw h0 => ?_
    have h1 := hu (x, w) (mem_Z.2 ⟨hx, hw⟩) (y, w) (mem_Z.2 ⟨hy, hw⟩) (by
      rw [Prod.dist_eq, dist_self]; exact max_lt hxy hη)
    have h2 := h w hw
    rw [h0, dist_zero_right] at h1
    linarith
  have key : ∀ k : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, x ≤ k * (η / 2) →
      ∀ w : ℂ, ‖w‖ ≤ 1 → δ ≤ ‖g (x, w)‖ := by
    intro k
    induction k with
    | zero =>
      intro x hx hk w hw
      have : x = 0 := le_antisymm (by simpa using hk) hx.1
      exact hS (x, w) ⟨mem_Z.2 ⟨hx, hw⟩, Or.inl this⟩
    | succ k ih =>
      intro x hx hk
      have hm : max 0 (x - η / 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [hx.2])⟩
      refine step _ hm (ih _ hm (max_le (by positivity) ?_)) x hx ?_
      · push_cast at hk; linarith
      · rw [Real.dist_eq, abs_lt]
        constructor
        · linarith [le_max_right 0 (x - η / 2)]
        · have : max 0 (x - η / 2) ≤ x := max_le hx.1 (by linarith)
          linarith
  rintro ⟨x, w⟩ hp
  obtain ⟨hx, hw⟩ := mem_Z.1 hp
  obtain ⟨k, hk⟩ := exists_nat_ge (x / (η / 2))
  exact key k x hx ((div_le_iff₀ (by positivity)).1 hk) w hw

lemma Hol.inv {g : ℝ × ℂ → ℂ} (hg : Hol g) (h0 : ∀ p ∈ Z, g p ≠ 0) : Hol fun p => (g p)⁻¹ :=
  ⟨hg.1.inv₀ h0, fun x hx => (hg.2 x hx).inv fun w hw =>
    h0 _ (mem_Z.2 ⟨hx, by simpa using (mem_ball.1 hw).le⟩)⟩

/-! ### The algebra -/

abbrev X : Type := ℕ × S

/-- The `n`-th slices of `f` approach functions which are holomorphic on the cylinder. -/
def InA (f : X →ᵇ ℂ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ g, Hol g ∧ ∀ s : S, ‖f (n, s) - g s‖ ≤ ε

lemma InA.const (c : ℂ) : InA (BoundedContinuousFunction.const X c) := fun ε hε =>
  ⟨0, fun n _ => ⟨fun _ => c, Hol.const c, fun s => by simpa using hε.le⟩⟩

lemma InA.add {f h : X →ᵇ ℂ} (hf : InA f) (hh : InA h) : InA (f + h) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := hh (ε / 2) (by positivity)
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨g, hg, h1⟩ := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨g', hg', h2⟩ := hM n (le_trans (le_max_right _ _) hn)
  refine ⟨_, hg.add hg', fun s => ?_⟩
  have e : (f + h) (n, s) - (g s + g' s) = (f (n, s) - g s) + (h (n, s) - g' s) := by
    rw [BoundedContinuousFunction.add_apply]; ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [h1 s, h2 s])

lemma prod_est {a b a' b' : ℂ} {K L ε : ℝ} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ L) (h1 : ‖a - a'‖ ≤ ε)
    (h2 : ‖b - b'‖ ≤ ε) (hε : 0 ≤ ε) : ‖a * b - a' * b'‖ ≤ ε * (K + L + ε) := by
  have e : a * b - a' * b' = (a - a') * b + a * (b - b') - (a - a') * (b - b') := by ring
  rw [e]
  have n1 : ‖(a - a') * b‖ ≤ ε * L := by
    rw [norm_mul]; exact mul_le_mul h1 hb (norm_nonneg _) hε
  have n2 : ‖a * (b - b')‖ ≤ K * ε := by
    rw [norm_mul]; exact mul_le_mul ha h2 (norm_nonneg _) ((norm_nonneg _).trans ha)
  have n3 : ‖(a - a') * (b - b')‖ ≤ ε * ε := by
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) hε
  calc _ ≤ ‖(a - a') * b + a * (b - b')‖ + ‖(a - a') * (b - b')‖ := norm_sub_le _ _
    _ ≤ ‖(a - a') * b‖ + ‖a * (b - b')‖ + ‖(a - a') * (b - b')‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ε * (K + L + ε) := by linarith

lemma small (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e * (C + e) ≤ ε := by
  refine ⟨min 1 (ε / (C + 1)), by positivity, min_le_left _ _, ?_⟩
  have h1 := min_le_left 1 (ε / (C + 1))
  have h2 := min_le_right 1 (ε / (C + 1))
  calc _ ≤ ε / (C + 1) * (C + 1) := by gcongr
    _ = ε := by field_simp

lemma InA.mul {f h : X →ᵇ ℂ} (hf : InA f) (hh : InA h) : InA (f * h) := by
  intro ε hε
  obtain ⟨e, he, -, hs⟩ := small (‖f‖ + ‖h‖) (by positivity) ε hε
  obtain ⟨N, hN⟩ := hf e he
  obtain ⟨M, hM⟩ := hh e he
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨g, hg, h1⟩ := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨g', hg', h2⟩ := hM n (le_trans (le_max_right _ _) hn)
  refine ⟨_, hg.mul hg', fun s => ?_⟩
  rw [BoundedContinuousFunction.mul_apply]
  exact (prod_est (f.norm_coe_le_norm _) (h.norm_coe_le_norm _) (h1 s) (h2 s) he.le).trans hs

/-- The algebra of the counterexample. -/
noncomputable def A : Subalgebra ℂ (X →ᵇ ℂ) where
  carrier := {f | InA f}
  mul_mem' := InA.mul
  add_mem' := InA.add
  algebraMap_mem' := InA.const

lemma mem_A {f : X →ᵇ ℂ} : f ∈ A ↔ InA f := Iff.rfl

lemma A_closed : IsClosed (A : Set (X →ᵇ ℂ)) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf ε hε
  obtain ⟨h, hh, hd⟩ := Metric.mem_closure_iff.1 hf (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := (show InA h from hh) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨g, hg, h1⟩ := hN n hn
  refine ⟨g, hg, fun s => ?_⟩
  have h2 : ‖f (n, s) - h (n, s)‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]; exact (dist_coe_le_dist _).trans hd.le
  have e : f (n, s) - g s = (f (n, s) - h (n, s)) + (h (n, s) - g s) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [h1 s])

instance : CompleteSpace A := A_closed.completeSpace_coe

/-- Elements bounded away from zero are invertible in `A`. -/
lemma A_inv {f : X →ᵇ ℂ} (hf : InA f) {δ : ℝ} (hδ : 0 < δ) (h : ∀ p, δ ≤ ‖f p‖) :
    ∃ k, InA k ∧ f * k = 1 := by
  have h0 : ∀ p, f p ≠ 0 := fun p => norm_pos_iff.1 (hδ.trans_le (h p))
  have hkb : ∀ p, ‖(f p)⁻¹‖ ≤ δ⁻¹ := fun p => by rw [norm_inv]; exact inv_anti₀ hδ (h p)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun p => (f p)⁻¹)
    (f.continuous.inv₀ h0) δ⁻¹ hkb, ?_, ?_⟩
  · intro ε hε
    set e := min (δ / 2) (ε * (δ * (δ / 2))) with he
    have hepos : 0 < e := by positivity
    obtain ⟨N, hN⟩ := hf e hepos
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨g, hg, h1⟩ := hN n hn
    have hgS : ∀ p ∈ S, δ / 2 ≤ ‖g p‖ := fun p hp => by
      have a1 := h1 ⟨p, hp⟩
      have a2 := h (n, ⟨p, hp⟩)
      have a3 := norm_sub_norm_le (f (n, ⟨p, hp⟩)) (g p)
      have a4 := min_le_left (δ / 2) (ε * (δ * (δ / 2)))
      simp only at a1
      linarith
    have hgZ := lower hg (by positivity) hgS
    have hg0 : ∀ p ∈ Z, g p ≠ 0 := fun p hp =>
      norm_pos_iff.1 ((by positivity : (0 : ℝ) < δ / 2).trans_le (hgZ p hp))
    refine ⟨_, hg.inv hg0, fun s => ?_⟩
    have g0 : g s ≠ 0 := hg0 _ s.2.1
    have e1 : (f (n, s))⁻¹ - (g s)⁻¹ = -(f (n, s) - g s) * ((f (n, s))⁻¹ * (g s)⁻¹) := by
      field_simp [h0 (n, s)]; ring
    show ‖(f (n, s))⁻¹ - (g s)⁻¹‖ ≤ ε
    rw [e1, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv]
    have b1 : ‖f (n, s)‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (h _)
    have b2 : ‖g s‖⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (by positivity) (hgS _ s.2)
    calc _ ≤ (ε * (δ * (δ / 2))) * (δ⁻¹ * (δ / 2)⁻¹) := by
          gcongr
          exact (h1 s).trans (min_le_right _ _)
      _ = ε := by field_simp
  · ext p
    exact mul_inv_cancel₀ (h0 p)

/-! ### Point evaluations determine the spectra -/

noncomputable def ev (p : X) : characterSpace ℂ A :=
  WeakDual.CharacterSpace.equivAlgHom.symm
    { toFun := fun f => (f : X →ᵇ ℂ) p
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

lemma ev_apply (p : X) (f : A) : ev p f = (f : X →ᵇ ℂ) p := rfl

lemma origin_mem : ((0 : ℝ), (0 : ℂ)) ∈ S := ⟨mem_Z.2 (by simp), Or.inl rfl⟩

instance : Nonempty X := ⟨(0, ⟨_, origin_mem⟩)⟩

lemma A_spectrum (f : A) :
    spectrum ℂ f = closure (range fun n => ev (TopologicalSpace.denseSeq X n) f) := by
  have hd : closure (range fun n => ev (TopologicalSpace.denseSeq X n) f) =
      closure (range (f : X →ᵇ ℂ)) := by
    have e : (range fun n => ev (TopologicalSpace.denseSeq X n) f) =
        (f : X →ᵇ ℂ) '' range (TopologicalSpace.denseSeq X) := by
      rw [← range_comp]; rfl
    rw [e]
    refine Subset.antisymm (closure_mono (image_subset_range _ _)) ?_
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, rfl⟩
    exact image_closure_subset_closure_image (f : X →ᵇ ℂ).continuous
      ⟨x, TopologicalSpace.denseRange_denseSeq X x, rfl⟩
  rw [hd]
  refine Subset.antisymm ?_ ?_
  · intro z hz
    by_contra hn
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl z hn
    have hlow : ∀ p, δ ≤ ‖((algebraMap ℂ A z - f : A) : X →ᵇ ℂ) p‖ := by
      intro p
      by_contra hlt
      refine hb (a := (f : X →ᵇ ℂ) p) ?_ (subset_closure ⟨p, rfl⟩)
      rw [mem_ball, dist_comm, dist_eq_norm]
      exact not_le.1 hlt
    obtain ⟨k, hk, hk1⟩ := A_inv (algebraMap ℂ A z - f : A).2 hδ hlow
    refine hz ?_
    exact IsUnit.of_mul_eq_one (⟨k, hk⟩ : A) (Subtype.ext hk1)
  · refine closure_minimal ?_ (spectrum.isClosed f)
    rintro _ ⟨p, rfl⟩
    exact WeakDual.CharacterSpace.apply_mem_spectrum (ev p) f

lemma A_semisimple : Ring.jacobson A = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hf
  rw [Ideal.mem_bot]
  refine Subtype.ext (BoundedContinuousFunction.ext fun p => ?_)
  exact hf (I := RingHom.ker (ev p)) (RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap ℂ A c, AlgHomClass.commutes _ c⟩)

/-! ### The hidden characters -/

lemma circle_mem (θ : ℝ) : ((1 : ℝ), circleMap 0 1 θ) ∈ S :=
  ⟨mem_Z.2 (by simp), Or.inr (by simp)⟩

noncomputable def cpt (θ : ℝ) : S := ⟨_, circle_mem θ⟩

lemma cpt_cont : Continuous cpt :=
  Continuous.subtype_mk (continuous_const.prodMk (continuous_circleMap 0 1)) _

/-- The mean of the `n`-th slice over the circle above `x = 1`. -/
noncomputable def mean (n : ℕ) (f : X →ᵇ ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, f (n, cpt θ)

lemma slice_cont (n : ℕ) (f : X →ᵇ ℂ) : Continuous fun θ => f (n, cpt θ) :=
  f.continuous.comp (continuous_const.prodMk cpt_cont)

lemma mean_near {n : ℕ} {f : X →ᵇ ℂ} {g : ℝ × ℂ → ℂ} (hg : Hol g) {ε : ℝ}
    (h : ∀ s : S, ‖f (n, s) - g s‖ ≤ ε) : ‖mean n f - g (1, 0)‖ ≤ ε := by
  have hpi := Real.pi_pos
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hm : Real.circleAverage (fun w => g (1, w)) 0 1 = g (1, 0) := by
    refine DiffContOnCl.circleAverage ?_
    rw [abs_one]; exact hg.slice h1
  have hgc : Continuous fun θ => g (cpt θ) :=
    hg.1.comp_continuous (continuous_subtype_val.comp cpt_cont) fun θ => (cpt θ).2.1
  rw [← hm, Real.circleAverage, mean, ← smul_sub]
  have e : (∫ θ in (0 : ℝ)..2 * Real.pi, f (n, cpt θ)) -
      (∫ θ in (0 : ℝ)..2 * Real.pi, g (1, circleMap 0 1 θ)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, (f (n, cpt θ) - g (cpt θ)) :=
    (intervalIntegral.integral_sub ((slice_cont n f).intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)).symm
  rw [e, norm_smul]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun θ => f (n, cpt θ) - g (cpt θ)) (C := ε) fun θ _ => h (cpt θ)
  rw [sub_zero, abs_of_pos (by positivity)] at b
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (2 * Real.pi)⁻¹ * (ε * (2 * Real.pi)) := by gcongr
    _ = ε := by field_simp

lemma mean_add (n : ℕ) (f h : X →ᵇ ℂ) : mean n (f + h) = mean n f + mean n h := by
  unfold mean
  rw [← smul_add, ← intervalIntegral.integral_add ((slice_cont n f).intervalIntegrable _ _)
    ((slice_cont n h).intervalIntegrable _ _)]
  rfl

lemma mean_const (n : ℕ) (c : ℂ) : mean n (BoundedContinuousFunction.const X c) = c := by
  have h := mean_near (n := n) (f := BoundedContinuousFunction.const X c) (Hol.const c) (ε := 0)
    (fun s => by simp)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

lemma mean_bound (n : ℕ) (f : X →ᵇ ℂ) : ‖mean n f‖ ≤ ‖f‖ := by
  have h := mean_near (n := n) (f := f) (Hol.const 0) (ε := ‖f‖)
    (fun s => by simpa using f.norm_coe_le_norm _)
  simpa using h

lemma mean_mul {f h : X →ᵇ ℂ} (hf : InA f) (hh : InA h) :
    Tendsto (fun n => mean n (f * h) - mean n f * mean n h) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨e, he, -, hs⟩ := small (‖f‖ + ‖h‖) (by positivity) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := hf e he
  obtain ⟨M, hM⟩ := hh e he
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨g, hg, h1⟩ := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨g', hg', h2⟩ := hM n (le_trans (le_max_right _ _) hn)
  have a1 := mean_near (f := f * h) (hg.mul hg') (ε := ε / 3) (fun s => by
    rw [BoundedContinuousFunction.mul_apply]
    exact (prod_est (f.norm_coe_le_norm _) (h.norm_coe_le_norm _) (h1 s) (h2 s) he.le).trans hs)
  have a2 := (prod_est (mean_bound n f) (mean_bound n h) (mean_near hg h1) (mean_near hg' h2)
    he.le).trans hs
  rw [dist_zero_right]
  have e1 : mean n (f * h) - mean n f * mean n h =
      (mean n (f * h) - g (1, 0) * g' (1, 0)) - (mean n f * mean n h - g (1, 0) * g' (1, 0)) := by
    ring
  rw [e1]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- The `n`-th vertex on the branch `α` of the binary tree. -/
def br (α : ℕ → Bool) (n : ℕ) : ℕ := Encodable.encode ((List.range n).map α)

lemma br_inj {α β : ℕ → Bool} {n m : ℕ} (h : br α n = br β m) :
    n = m ∧ ∀ k < n, α k = β k := by
  have h1 := Encodable.encode_injective h
  have h2 : n = m := by simpa using congrArg List.length h1
  subst h2
  refine ⟨rfl, fun k hk => ?_⟩
  exact List.map_inj_left.1 h1 k (List.mem_range.2 hk)

lemma br_tendsto (α : ℕ → Bool) : Tendsto (br α) atTop atTop :=
  Function.Injective.nat_tendsto_atTop fun _ _ h => (br_inj h).1

noncomputable def U (α : ℕ → Bool) : Ultrafilter ℕ := (hyperfilter ℕ).map (br α)

lemma U_le (α : ℕ → Bool) : (U α : Filter ℕ) ≤ atTop :=
  (Filter.map_mono Nat.hyperfilter_le_atTop).trans (br_tendsto α)

lemma mean_lim (α : ℕ → Bool) (f : X →ᵇ ℂ) : ∃ L, Tendsto (fun n => mean n f) (U α) (𝓝 L) := by
  obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) ‖f‖).ultrafilter_le_nhds
    ((U α).map fun n => mean n f) (by
      rw [le_principal_iff]
      exact Filter.Eventually.of_forall (f := (U α : Filter ℕ)) fun n => by
        simpa using mean_bound n f)
  exact ⟨L, hL⟩

noncomputable def lim (α : ℕ → Bool) (f : X →ᵇ ℂ) : ℂ := (mean_lim α f).choose

lemma lim_spec (α : ℕ → Bool) (f : X →ᵇ ℂ) :
    Tendsto (fun n => mean n f) (U α) (𝓝 (lim α f)) := (mean_lim α f).choose_spec

lemma lim_eq {α : ℕ → Bool} {f : X →ᵇ ℂ} {L : ℂ}
    (h : Tendsto (fun n => mean n f) (U α) (𝓝 L)) : lim α f = L :=
  tendsto_nhds_unique (lim_spec α f) h

lemma lim_const (α : ℕ → Bool) (c : ℂ) : lim α (BoundedContinuousFunction.const X c) = c :=
  lim_eq (by simp only [mean_const]; exact tendsto_const_nhds)

lemma lim_add (α : ℕ → Bool) (f h : X →ᵇ ℂ) : lim α (f + h) = lim α f + lim α h :=
  lim_eq (by simp only [mean_add]; exact (lim_spec α f).add (lim_spec α h))

lemma lim_mul (α : ℕ → Bool) {f h : X →ᵇ ℂ} (hf : InA f) (hh : InA h) :
    lim α (f * h) = lim α f * lim α h := by
  refine lim_eq ?_
  have := ((mean_mul hf hh).mono_left (U_le α)).add ((lim_spec α f).mul (lim_spec α h))
  simpa using this

noncomputable def hid (α : ℕ → Bool) : characterSpace ℂ A :=
  WeakDual.CharacterSpace.equivAlgHom.symm
    { toFun := fun f => lim α (f : X →ᵇ ℂ)
      map_one' := lim_const α 1
      map_mul' := fun f _ => lim_mul α f.2 (Subtype.property _)
      map_zero' := lim_const α 0
      map_add' := fun _ _ => lim_add α _ _
      commutes' := fun c => lim_const α c }

lemma hid_apply (α : ℕ → Bool) (f : A) : hid α f = lim α (f : X →ᵇ ℂ) := rfl

/-! ### Separating elements -/

lemma S_bounds (s : S) : 0 ≤ (s : ℝ × ℂ).1 ∧ (s : ℝ × ℂ).1 ≤ 1 ∧ ‖(s : ℝ × ℂ).2‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := mem_Z.1 (show ((s : ℝ × ℂ).1, (s : ℝ × ℂ).2) ∈ Z from s.2.1)
  exact ⟨h1.1, h1.2, h2⟩

noncomputable def z1 : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => ((1 - (p.2 : ℝ × ℂ).1 : ℝ) : ℂ)) (by fun_prop) 1 fun p => by
      obtain ⟨h1, h2, -⟩ := S_bounds p.2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith

noncomputable def z2 : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => (p.2 : ℝ × ℂ).2) (by fun_prop) 1 fun p => (S_bounds p.2).2.2

lemma hol1 : Hol fun p => ((1 - p.1 : ℝ) : ℂ) :=
  ⟨by fun_prop, fun x _ => differentiableOn_const (c := ((1 - x : ℝ) : ℂ))⟩

lemma hol2 : Hol fun p => p.2 := ⟨by fun_prop, fun x _ => differentiableOn_id⟩

lemma z1_mem : InA z1 := fun ε hε => ⟨0, fun n _ => ⟨_, hol1, fun s => by
  show ‖((1 - (s : ℝ × ℂ).1 : ℝ) : ℂ) - ((1 - (s : ℝ × ℂ).1 : ℝ) : ℂ)‖ ≤ ε
  rw [sub_self, norm_zero]; exact hε.le⟩⟩

lemma z2_mem : InA z2 := fun ε hε => ⟨0, fun n _ => ⟨_, hol2, fun s => by
  show ‖(s : ℝ × ℂ).2 - (s : ℝ × ℂ).2‖ ≤ ε
  rw [sub_self, norm_zero]; exact hε.le⟩⟩

open Classical in
/-- The indicator function of a set of slices. -/
noncomputable def ind (T : Set ℕ) : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => if p.1 ∈ T then 1 else 0)
    ((continuous_of_discreteTopology (f := fun n : ℕ => if n ∈ T then (1 : ℂ) else 0)).comp
      continuous_fst) 1 fun p => by split_ifs <;> simp

open Classical in
lemma ind_apply (T : Set ℕ) (p : X) : ind T p = if p.1 ∈ T then 1 else 0 := rfl

open Classical in
lemma ind_near (T : Set ℕ) (n : ℕ) (s : S) :
    ‖ind T (n, s) - (if n ∈ T then 1 else 0 : ℂ)‖ ≤ 0 := by
  rw [ind_apply]; simp

lemma ind_mem (T : Set ℕ) : InA (ind T) := fun ε hε => ⟨0, fun n _ =>
  ⟨_, Hol.const _, fun s => (ind_near T n s).trans hε.le⟩⟩

lemma ind_mul (T T' : Set ℕ) : ind T * ind T' = ind (T ∩ T') := by
  ext p
  rw [BoundedContinuousFunction.mul_apply, ind_apply, ind_apply, ind_apply]
  by_cases h1 : p.1 ∈ T <;> by_cases h2 : p.1 ∈ T' <;> simp [h1, h2]

/-- An element supported on finitely many slices belongs to `A`. -/
lemma fin_mem {f : X →ᵇ ℂ} {N : ℕ} (h : ∀ n ≥ N, ∀ s, f (n, s) = 0) : InA f := fun _ hε =>
  ⟨N, fun n hn => ⟨_, Hol.const 0, fun s => by rw [h n hn s]; simpa using hε.le⟩⟩

lemma den_ge (s : S) : 1 ≤ (1 - (s : ℝ × ℂ).1) ^ 2 + ‖(s : ℝ × ℂ).2‖ ^ 2 := by
  rcases s.2.2 with h | h
  · rw [h]; nlinarith [norm_nonneg (s : ℝ × ℂ).2]
  · rw [h]; nlinarith [sq_nonneg (1 - (s : ℝ × ℂ).1)]

/-- The common denominator. -/
noncomputable def den (s : S) : ℝ := (1 - (s : ℝ × ℂ).1) ^ 2 + ‖(s : ℝ × ℂ).2‖ ^ 2

lemma den_cont : Continuous den := by unfold den; fun_prop

noncomputable def v1 : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => (((1 - (p.2 : ℝ × ℂ).1) / den p.2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (den_cont.comp continuous_snd)
      fun p => (zero_lt_one.trans_le (den_ge p.2)).ne')) 1 fun p => by
      obtain ⟨h1, h2, -⟩ := S_bounds p.2
      have hd : 1 ≤ den p.2 := den_ge p.2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by apply div_nonneg <;> linarith),
        div_le_one (by linarith)]
      linarith

noncomputable def v2 : X →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => (starRingEnd ℂ) (p.2 : ℝ × ℂ).2 / (den p.2 : ℂ))
    (Continuous.div (Complex.continuous_conj.comp (by fun_prop))
      (Complex.continuous_ofReal.comp (den_cont.comp continuous_snd))
      fun p => by
        have := (zero_lt_one.trans_le (den_ge p.2)).ne'
        exact_mod_cast this) 1 fun p => by
      have h3 := (S_bounds p.2).2.2
      have hd : 1 ≤ den p.2 := den_ge p.2
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), div_le_one (by linarith)]
      linarith

lemma v_sum (T : Set ℕ) : z1 * (ind T * v1) + z2 * (ind T * v2) = ind T := by
  ext p
  have hd : (den p.2 : ℂ) ≠ 0 := by
    have := (zero_lt_one.trans_le (den_ge p.2)).ne'
    exact_mod_cast this
  have e : ((1 - (p.2 : ℝ × ℂ).1 : ℝ) : ℂ) * (((1 - (p.2 : ℝ × ℂ).1) / den p.2 : ℝ) : ℂ) +
      (p.2 : ℝ × ℂ).2 * ((starRingEnd ℂ) (p.2 : ℝ × ℂ).2 / (den p.2 : ℂ)) = 1 := by
    rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [mul_div_assoc', ← add_div, div_eq_one_iff_eq hd]
    unfold den; push_cast; ring
  show ((1 - (p.2 : ℝ × ℂ).1 : ℝ) : ℂ) *
      (ind T p * (((1 - (p.2 : ℝ × ℂ).1) / den p.2 : ℝ) : ℂ)) +
      (p.2 : ℝ × ℂ).2 * (ind T p * ((starRingEnd ℂ) (p.2 : ℝ × ℂ).2 / (den p.2 : ℂ))) = ind T p
  linear_combination (ind T p) * e

lemma norm_one_of {f : X →ᵇ ℂ} (h : ∀ p, ‖f p‖ ≤ 1) : ‖f‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 h

lemma ind_le (T : Set ℕ) (p : X) : ‖ind T p‖ ≤ 1 := by
  rw [ind_apply]; split_ifs <;> simp

lemma v1_le (p : X) : ‖v1 p‖ ≤ 1 :=
  (v1.norm_coe_le_norm p).trans (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    zero_le_one _)

lemma v2_le (p : X) : ‖v2 p‖ ≤ 1 :=
  (v2.norm_coe_le_norm p).trans (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    zero_le_one _)

instance : NormOneClass A := ⟨by
  show ‖(1 : X →ᵇ ℂ)‖ = 1
  exact norm_one⟩

lemma char_le (ψ : characterSpace ℂ A) (a : A) : ‖ψ a‖ ≤ ‖(a : X →ᵇ ℂ)‖ :=
  AlgHom.norm_apply_le_self ψ a

/-- A character that is small on `z1` and `z2` vanishes on finitely supported indicators. -/
lemma char_fin (ψ : characterSpace ℂ A) (h1 : ‖ψ ⟨z1, z1_mem⟩‖ < 1 / 4)
    (h2 : ‖ψ ⟨z2, z2_mem⟩‖ < 1 / 4) {T : Set ℕ} {N : ℕ} (hT : ∀ n ≥ N, n ∉ T) :
    ‖ψ ⟨ind T, ind_mem T⟩‖ < 1 / 2 := by
  have m : ∀ v : X →ᵇ ℂ, InA (ind T * v) := fun v => fin_mem (N := N) fun n hn s => by
    rw [BoundedContinuousFunction.mul_apply, ind_apply, if_neg (hT n hn), zero_mul]
  have e : (⟨ind T, ind_mem T⟩ : A) =
      ⟨z1, z1_mem⟩ * ⟨ind T * v1, m v1⟩ + ⟨z2, z2_mem⟩ * ⟨ind T * v2, m v2⟩ :=
    Subtype.ext (v_sum T).symm
  have b : ∀ v : X →ᵇ ℂ, (∀ p, ‖v p‖ ≤ 1) → ‖ψ ⟨ind T * v, m v⟩‖ ≤ 1 := fun v hv => by
    refine (char_le ψ _).trans (norm_one_of fun p => ?_)
    rw [BoundedContinuousFunction.mul_apply, norm_mul]
    exact mul_le_one₀ (ind_le T p) (norm_nonneg _) (hv p)
  rw [e, map_add, map_mul, map_mul]
  have c1 := b v1 v1_le
  have c2 := b v2 v2_le
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul]
  have := norm_nonneg (ψ ⟨z1, z1_mem⟩)
  have := norm_nonneg (ψ ⟨z2, z2_mem⟩)
  nlinarith

/-! ### Uncountably many disjoint open sets -/

/-- The open set belonging to the branch `α`. -/
def W (α : ℕ → Bool) : Set (characterSpace ℂ A) :=
  {ψ | ‖ψ ⟨z1, z1_mem⟩‖ < 1 / 4 ∧ ‖ψ ⟨z2, z2_mem⟩‖ < 1 / 4 ∧
    1 / 2 < ‖ψ ⟨ind (range (br α)), ind_mem _⟩‖}

lemma W_open (α : ℕ → Bool) : IsOpen (W α) := by
  have c : ∀ a : A, Continuous fun ψ : characterSpace ℂ A => ‖ψ a‖ := fun a =>
    ((WeakDual.eval_continuous a).comp continuous_subtype_val).norm
  exact (isOpen_lt (c _) continuous_const).inter
    ((isOpen_lt (c _) continuous_const).inter (isOpen_lt continuous_const (c _)))

lemma hid_mem (α : ℕ → Bool) : hid α ∈ W α := by
  have e1 : hid α ⟨z1, z1_mem⟩ = 0 := by
    refine lim_eq ?_
    have : ∀ n, mean n z1 = 0 := fun n => by
      have := mean_near (n := n) (f := z1) hol1 (ε := 0) (fun s => by
        show ‖((1 - (s : ℝ × ℂ).1 : ℝ) : ℂ) - ((1 - (s : ℝ × ℂ).1 : ℝ) : ℂ)‖ ≤ 0
        rw [sub_self, norm_zero])
      simpa using this
    simp only [this]; exact tendsto_const_nhds
  have e2 : hid α ⟨z2, z2_mem⟩ = 0 := by
    refine lim_eq ?_
    have : ∀ n, mean n z2 = 0 := fun n => by
      have := mean_near (n := n) (f := z2) hol2 (ε := 0) (fun s => by
        show ‖(s : ℝ × ℂ).2 - (s : ℝ × ℂ).2‖ ≤ 0
        rw [sub_self, norm_zero])
      simpa using this
    simp only [this]; exact tendsto_const_nhds
  have e3 : hid α ⟨ind (range (br α)), ind_mem _⟩ = 1 := by
    refine lim_eq ?_
    refine Tendsto.congr' (f₁ := fun _ => 1) ?_ tendsto_const_nhds
    have : ∀ᶠ n in (U α : Filter ℕ), n ∈ range (br α) := by
      show range (br α) ∈ Filter.map (br α) (hyperfilter ℕ : Filter ℕ)
      exact Filter.mem_map.2 (Filter.Eventually.of_forall fun n => mem_range_self n)
    filter_upwards [this] with n hn
    have := mean_near (n := n) (Hol.const _) (ind_near (range (br α)) n)
    rw [if_pos hn] at this
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; norm_num
  · rw [e2]; norm_num
  · rw [e3]; norm_num

lemma idem (ψ : characterSpace ℂ A) (T : Set ℕ) (h : 1 / 2 < ‖ψ ⟨ind T, ind_mem T⟩‖) :
    ψ ⟨ind T, ind_mem T⟩ = 1 := by
  have e : ψ ⟨ind T, ind_mem T⟩ * ψ ⟨ind T, ind_mem T⟩ = ψ ⟨ind T, ind_mem T⟩ := by
    rw [← map_mul]
    exact congrArg ψ (Subtype.ext (by rw [Subalgebra.coe_mul]; simpa using ind_mul T T))
  have h0 : ψ ⟨ind T, ind_mem T⟩ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
  exact mul_right_cancel₀ h0 (by rw [e, one_mul])

lemma W_disj {α β : ℕ → Bool} {ψ : characterSpace ℂ A} (h1 : ψ ∈ W α) (h2 : ψ ∈ W β) :
    α = β := by
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hfin : (range (br α) ∩ range (br β)).Finite := by
    refine ((finite_Iic k).image (br α)).subset ?_
    rintro _ ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
    refine ⟨n, ?_, rfl⟩
    obtain ⟨-, h⟩ := br_inj hm.symm
    by_contra hn
    exact hk (h k (not_le.1 hn))
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hT : ∀ n ≥ N + 1, n ∉ range (br α) ∩ range (br β) := fun n hn h => by
    have := hN h; omega
  have h3 := char_fin ψ h1.1 h1.2.1 hT
  have e : ψ ⟨ind (range (br α) ∩ range (br β)), ind_mem _⟩ = 1 := by
    have : (⟨ind (range (br α) ∩ range (br β)), ind_mem _⟩ : A) =
        ⟨ind (range (br α)), ind_mem _⟩ * ⟨ind (range (br β)), ind_mem _⟩ :=
      Subtype.ext (ind_mul _ _).symm
    rw [this, map_mul, idem ψ _ h1.2.2, idem ψ _ h2.2.2, one_mul]
  rw [e] at h3
  norm_num at h3

open Classical in
lemma not_separable : ¬ TopologicalSpace.SeparableSpace (characterSpace ℂ A) := by
  intro hsep
  have hne : Nonempty (characterSpace ℂ A) := ⟨hid fun _ => true⟩
  have hd := TopologicalSpace.denseRange_denseSeq (characterSpace ℂ A)
  have h : ∀ α : ℕ → Bool, ∃ n, TopologicalSpace.denseSeq (characterSpace ℂ A) n ∈ W α :=
    fun α => hd.exists_mem_open (W_open α) ⟨_, hid_mem α⟩
  choose k hk using h
  have hinj : Function.Injective k := fun α β e => W_disj (hk α) (by rw [e]; exact hk β)
  exact Function.cantor_injective (fun s : Set ℕ => k fun n => decide (n ∈ s)) fun s t e => by
    have := hinj e
    ext n
    simpa using congrFun this n

end OMA.P_mo_313322_c2

open OMA.P_mo_313322_c2 OMA.S_mo_313322_c2 WeakDual in
theorem OMA.solution : type_of% @OMA.S_mo_313322_c2.main := by
  refine ⟨fun B _ _ _ _ hsep => ?_, A, inferInstance, inferInstance, inferInstance, A_semisimple,
    ⟨fun n => ev (TopologicalSpace.denseSeq X n), A_spectrum⟩, not_separable⟩
  refine ⟨TopologicalSpace.denseSeq (characterSpace ℂ B), fun a => ?_⟩
  have hc : Continuous fun ψ : characterSpace ℂ B => ψ a :=
    (WeakDual.eval_continuous a).comp continuous_subtype_val
  have hr : spectrum ℂ a = Set.range fun ψ : characterSpace ℂ B => ψ a := by
    ext z; exact WeakDual.CharacterSpace.mem_spectrum_iff_exists
  rw [hr]
  refine Set.Subset.antisymm ?_ (closure_minimal ?_ (isCompact_range hc).isClosed)
  · rintro _ ⟨ψ, rfl⟩
    have := image_closure_subset_closure_image hc
      ⟨ψ, TopologicalSpace.denseRange_denseSeq (characterSpace ℂ B) ψ, rfl⟩
    rwa [← Set.range_comp] at this
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, rfl⟩
