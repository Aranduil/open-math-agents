import OMAReductions.R_mo_249258_R2_H1_R1

-- Reduction mo-249258.R2.H1.R1.H1.R1 of step mo-249258.R2.H1.R1.H1
-- Credit: @Jinxboy

/-!
# Radial projection and escape of displacement

H1 concerns compact maps, with no isometry or group condition. A possible
route is the compact-map fixed point theorem for equiconnected spaces in
Cauty, arXiv:1010.2401, Theorem 12 (singleton values), together with continuous geodesic interpolation.

H2 is a boundary estimate for a single periodic isometry. It suffices that
displacement attain its minimum, but properness alone does not give this
for a general continuous displacement function on an unbounded space.

The proof below derives continuity of the radial cutoff by a closed graph
argument. Equality in its displacement bound would put an entire periodic
orbit in distance order on a single segment. This is impossible unless
the center is fixed. Thus, conditional on H1, any fixed-point-free periodic isometry
has strictly smaller displacement somewhere on *every* sufficiently large
sphere about *each* center.
-/

namespace OMA.R_mo_249258_R2_H1_R1_H1_R1

open OMA.S_mo_249258

/-- Compact-map fixed point principle for this class of spaces. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X], UniquelyGeodesic X →
    ∀ F : X → X, Continuous F → (∃ K : Set X, IsCompact K ∧ Set.range F ⊆ K) →
      ∃ x, F x = x

/-- One sphere on which displacement does not fall below its central value. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X], UniquelyGeodesic X →
    ∀ p : ℕ, p ≤ 100 → p.Prime → ∀ f : X → X, Isometry f → f^[p] = id →
      ∃ o : X, ∃ R : ℝ, (p : ℝ) * dist o (f o) ≤ R ∧
        ∀ x : X, dist o x = R → dist o (f o) ≤ dist x (f x)

lemma interval_dist {r : ℝ} (s t : Set.Icc (0 : ℝ) r) (h : s.val ≤ t.val) :
    dist s t = t.val - s.val := by
  change dist s.val t.val = _
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]

lemma geodesic_hits {X : Type} [MetricSpace X] (hU : UniquelyGeodesic X)
    (a b d : X) (hb : dist a d = dist a b + dist b d)
    (g : Set.Icc (0 : ℝ) (dist a d) → X)
    (hu : ∀ f : Set.Icc (0 : ℝ) (dist a d) → X, Isometry f ∧ f ⟨0, le_rfl, dist_nonneg⟩ = a ∧
      f ⟨dist a d, dist_nonneg, le_rfl⟩ = d → f = g)
    (hle : dist a b ≤ dist a d) : g ⟨dist a b, dist_nonneg, hle⟩ = b := by
  obtain ⟨p, ⟨hp, hp₀, hp₁⟩, _⟩ := hU a b
  obtain ⟨q, ⟨hq, hq₀, hq₁⟩, _⟩ := hU b d
  let I := Set.Icc (0 : ℝ) (dist a d)
  let f : I → X := fun t =>
    if h : t.val ≤ dist a b then p ⟨t.val, t.property.1, h⟩
    else q ⟨t.val - dist a b, sub_nonneg.mpr (le_of_not_ge h),
      by linarith only [hb, t.property.2]⟩
  have left (t : I) (ht : t.val ≤ dist a b) :
      f t = p ⟨t.val, t.property.1, ht⟩ := by
    dsimp only [f]
    rw [dif_pos ht]
  have right (t : I) (ht : dist a b ≤ t.val) :
      f t = q ⟨t.val - dist a b, sub_nonneg.mpr ht,
        by linarith only [hb, t.property.2]⟩ := by
    rcases lt_or_eq_of_le ht with h | h
    · dsimp only [f]
      rw [dif_neg (not_le.mpr h)]
    · rw [left t h.ge]
      exact (congrArg p (Subtype.ext h.symm)).trans
        (hp₁.trans (hq₀.symm.trans (congrArg q (Subtype.ext (by dsimp; linarith only [h])))))
  let u : I := ⟨0, le_rfl, dist_nonneg⟩
  let v : I := ⟨dist a b, dist_nonneg, hle⟩
  let w : I := ⟨dist a d, dist_nonneg, le_rfl⟩
  have fu : f u = a := (left u dist_nonneg).trans hp₀
  have fw : f w = d := (right w hle).trans
    ((congrArg q (Subtype.ext (by dsimp [w]; linarith only [hb]))).trans hq₁)
  have lp (s t : I) (hst : s.val ≤ t.val) (ht : t.val ≤ dist a b) :
      dist (f s) (f t) = t.val - s.val := by
    rw [left s (hst.trans ht), left t ht, hp.dist_eq]
    exact interval_dist _ _ hst
  have rq (s t : I) (hs : dist a b ≤ s.val) (hst : s.val ≤ t.val) :
      dist (f s) (f t) = t.val - s.val := by
    rw [right s hs, right t (hs.trans hst), hq.dist_eq,
      interval_dist _ _ (sub_le_sub hst (le_refl (dist a b)))]
    dsimp
    ring
  have ord (s t : I) (hst : s.val ≤ t.val) : dist (f s) (f t) = dist s t := by
    rw [interval_dist s t hst]
    rcases le_total t.val (dist a b) with ht | ht
    · exact lp s t hst ht
    rcases le_total (dist a b) s.val with hs | hs
    · exact rq s t hs hst
    have hw : dist (f u) (f w) = dist a d := by rw [fu, fw]
    have e₁ := lp u s s.property.1 hs
    have e₂ := lp s v hs le_rfl
    have e₃ := rq v t le_rfl ht
    have e₄ := rq t w ht t.property.2
    change dist (f u) (f s) = s.val - 0 at e₁
    change dist (f t) (f w) = dist a d - t.val at e₄
    linarith only [hw, e₁, e₂, e₃, e₄, dist_triangle (f s) (f v) (f t),
      dist_triangle (f u) (f s) (f w), dist_triangle (f s) (f t) (f w)]
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro s t
    rcases le_total s.val t.val with h | h
    · exact ord s t h
    · rw [dist_comm, ord t s h, dist_comm]
  have eq : f = g := hu f ⟨hf, fu, fw⟩
  exact (congrFun eq v).symm.trans ((left v le_rfl).trans hp₁)

lemma segment_order {X : Type} [MetricSpace X] (hU : UniquelyGeodesic X)
    (a b c d : X) (hb : dist a d = dist a b + dist b d)
    (hc : dist a d = dist a c + dist c d) (h : dist a b ≤ dist a c) :
    dist b c = dist a c - dist a b := by
  obtain ⟨g, hg, hu⟩ := hU a d
  have eb := geodesic_hits hU a b d hb g hu (by linarith [dist_nonneg (x := b) (y := d)])
  have ec := geodesic_hits hU a c d hc g hu (by linarith [dist_nonneg (x := c) (y := d)])
  exact (congrArg₂ dist eb ec).symm.trans ((hg.1.dist_eq _ _).trans (interval_dist _ _ h))

/-- Project along the unique geodesic to the closed ball. Compactness of
the codomain makes the distance equations a closed-graph continuity test. -/
lemma radial_cutoff {X : Type} [MetricSpace X] [ProperSpace X]
    (hU : UniquelyGeodesic X) (o : X) (R : ℝ) (hR : 0 ≤ R) :
    ∃ P : X → X, Continuous P ∧ (∀ y, dist o (P y) = min R (dist o y)) ∧
      ∀ y, dist o y = dist o (P y) + dist (P y) y := by
  have ex (y : X) : ∃ z : Metric.closedBall o R,
      dist o (z : X) = min R (dist o y) ∧ dist o y = dist o (z : X) + dist (z : X) y := by
    obtain ⟨γ, ⟨hγ, h₀, h₁⟩, -⟩ := hU o y
    let t : Set.Icc (0 : ℝ) (dist o y) :=
      ⟨min R (dist o y), le_min hR dist_nonneg, min_le_right _ _⟩
    have ha : dist o (γ t) = min R (dist o y) := by
      calc
        _ = dist (γ ⟨0, le_rfl, dist_nonneg⟩) (γ t) := by rw [h₀]
        _ = _ := by
          rw [hγ.dist_eq, Subtype.dist_eq, dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
    have hb : dist (γ t) y = dist o y - min R (dist o y) := by
      calc
        _ = dist (γ t) (γ ⟨dist o y, dist_nonneg, le_rfl⟩) := by rw [h₁]
        _ = _ := by
          rw [hγ.dist_eq, Subtype.dist_eq, dist_comm, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    refine ⟨⟨γ t, Metric.mem_closedBall.mpr (by rw [dist_comm, ha]; exact min_le_left _ _)⟩, ha, ?_⟩
    change dist o y = dist o (γ t) + dist (γ t) y
    rw [ha, hb]
    ring
  choose P ha hb using ex
  suffices hh : Continuous P from ⟨fun y => (P y : X), continuous_subtype_val.comp hh, ha, hb⟩
  rw [continuous_iff_isClosed]
  intro C hC
  let S := {q : X × Metric.closedBall o R |
    dist o (q.2 : X) = min R (dist o q.1) ∧ dist o q.1 = dist o (q.2 : X) + dist (q.2 : X) q.1}
  have hS : IsClosed S :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have he : P ⁻¹' C = Prod.fst '' (S ∩ Prod.snd ⁻¹' C) := by
    ext y
    constructor
    · intro h
      exact ⟨(y, P y), ⟨⟨ha y, hb y⟩, h⟩, rfl⟩
    · rintro ⟨⟨w, z⟩, ⟨⟨hz, h'⟩, h⟩, rfl⟩
      have heq : dist o (P w : X) = dist o (z : X) := (ha w).trans hz.symm
      have hz' : P w = z :=
        Subtype.ext (dist_eq_zero.mp ((segment_order hU o (P w) z w (hb w) h' heq.le).trans
          (sub_eq_zero.mpr heq.symm)))
      exact (show P w ∈ C by rw [hz']; exact h)
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hS.inter (hC.preimage continuous_snd))

/-- A periodic orbit cannot advance without backtracking along one segment. -/
lemma radial_rigidity {X : Type} [MetricSpace X] (hU : UniquelyGeodesic X)
    {p : ℕ} (hp : 0 < p) {f : X → X} (hf : Isometry f) (hper : f^[p] = id)
    (o x : X) (hR : (p : ℝ) * dist o (f o) ≤ dist o x)
    (hout : dist o (f x) = dist o x + dist x (f x))
    (hmin : dist o (f o) ≤ dist x (f x)) : f o = o := by
  have hD : dist o (f x) = dist o x + dist o (f o) := by
    linarith [dist_triangle o (f o) (f x), hf.dist_eq o x]
  have step (k : ℕ) (hk : k ≤ p) :
      dist o (f^[k] o) = k * dist o (f o) ∧
      dist (f^[k] o) x = dist o x - k * dist o (f o) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ha, hb⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      have hc := hf.dist_eq (f^[k] o) x
      have hw := hf.dist_eq o (f^[k] o)
      have he : dist o (f (f^[k] o)) = (↑(k+1 : ℕ) : ℝ) * dist o (f o) := by
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith [dist_triangle o (f o) (f (f^[k] o)), dist_triangle o (f (f^[k] o)) (f x)]
      refine ⟨he, ?_⟩
      have hle : dist o (f (f^[k] o)) ≤ dist o x :=
        he.le.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) dist_nonneg).trans hR)
      have ht : dist o (f x) = dist o (f (f^[k] o)) + dist (f (f^[k] o)) (f x) := by
        rw [he, Nat.cast_succ, add_mul, one_mul]
        linarith
      rw [segment_order hU o (f (f^[k] o)) x (f x) ht hout hle, he]
  have h := (step p le_rfl).1
  rw [hper, id_eq, dist_self] at h
  exact (dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
    (ne_of_gt (Nat.cast_pos.mpr hp)))).symm

/-- A single comparison sphere suffices for an isometry of any positive
period. No primality or upper bound on the period is needed here. -/
lemma fixed_of_sphere (h₁ : H1) {X : Type} [MetricSpace X] [ProperSpace X]
    [Nonempty X] (hU : UniquelyGeodesic X) {p : ℕ} (hp : 0 < p)
    {f : X → X} (hi : Isometry f) (hper : f^[p] = id) (o : X) (R : ℝ)
    (hR : (p : ℝ) * dist o (f o) ≤ R)
    (hs : ∀ x : X, dist o x = R → dist o (f o) ≤ dist x (f x)) :
    ∃ y, f y = y := by
  obtain ⟨P, hP, ha, hb⟩ := radial_cutoff hU o R (le_trans (by positivity) hR)
  obtain ⟨x, hx⟩ := h₁ X hU (P ∘ f) (hP.comp hi.continuous)
    ⟨Metric.closedBall o R, isCompact_closedBall _ _, by
      rintro _ ⟨z, rfl⟩
      rw [Metric.mem_closedBall, dist_comm, Function.comp_apply, ha]
      exact min_le_left _ _⟩
  change P (f x) = x at hx
  have he := ha (f x)
  have ht := hb (f x)
  rw [hx] at he ht
  by_cases h : R ≤ dist o (f x)
  · rw [min_eq_left h] at he
    rw [← he] at hR
    exact ⟨o, radial_rigidity hU hp (f := f) hi hper o x hR ht (hs x he)⟩
  · rw [min_eq_right (le_of_not_ge h)] at he
    exact ⟨x, (dist_eq_zero.mp (show dist x (f x) = 0 by linarith)).symm⟩

theorem main : H1 → H2 → OMA.R_mo_249258_R2_H1_R1.H1 := by
  intro h₁ h₂ G _ _ X _ _ _ _ hbound hp hU hiso
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let f : X → X := fun x => g • x
  have hit (n : ℕ) (x : X) : f^[n] x = g ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
  have hper : f^[Nat.card G] = id := by
    funext x
    rw [hit, pow_card_eq_one', one_smul, id_eq]
  obtain ⟨o, R, hR, hs⟩ := h₂ X hU (Nat.card G) hbound hp f (hiso g) hper
  obtain ⟨x, hx⟩ := fixed_of_sphere h₁ hU hp.pos (f := f) (hiso g) hper o R hR hs
  refine ⟨x, fun a => ?_⟩
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff a g).mp
    (mem_powers_of_prime_card (p := Nat.card G) rfl hg (g' := a))
  rw [← hn, ← hit]
  exact Function.iterate_fixed hx n

end OMA.R_mo_249258_R2_H1_R1_H1_R1
