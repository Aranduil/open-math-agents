import OMAStatements.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves

-- Reduction lang-conjecture-uniform-bound-integral-points-elliptic-curves.R1 of Lang's conjecture: uniform bound on integral points on elliptic curves in terms of rank
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R1

open NumberField IsDedekindDomain WeierstrassCurve.Affine Height
open OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves
open scoped BigOperators

-- Weak Mordell-Weil for doubling. No uniform bound on the index is required.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (A B : K),
    disc A B ≠ 0 → ∃ S : Finset (curve A B).Point, ∀ p : (curve A B).Point,
      ∃ r ∈ S, ∃ q : (curve A B).Point, p = r + (2:ℕ) • q

-- Uniform boundedness of rational torsion, stated as an embedding into a finite set.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K], ∃ T : ℕ,
    ∀ A B : K, disc A B ≠ 0 →
      Nonempty (Submodule.torsion ℤ (curve A B).Point ↪ Fin T)

-- A height lower bound for a single multiple in balanced coordinates.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : ℝ), 0 < D →
    ∃ n : ℕ, 0 < n ∧ ∀ A B : K, IsIntegral ℤ A → IsIntegral ℤ B →
    disc A B ≠ 0 → QuasiMinimal A B →
    ∃ u : 𝓞 K, (u : K) ≠ 0 ∧
      ∀ R : (curve A B).Point, R ∉ Submodule.torsion ℤ (curve A B).Point →
        ∀ (x y : K) (h : (curve A B).Nonsingular x y), n • R = Point.some x y h →
          D * (1 + logHeight₁ ((u : K)^4*A) + logHeight₁ ((u : K)^6*B)) <
            logHeight₁ ((u : K)^2*x)

-- Simultaneous approximation to infinity in one fixed coset with prescribed local weights.
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    ∃ (m L : ℕ) (D : ℝ), 0 < m ∧ 0 < L ∧ 0 < D ∧
    ∀ A B u : K, disc A B ≠ 0 → u ≠ 0 →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
    let I := InfinitePlace K ⊕ ↥S
    let s := Fintype.card I
    ∀ a : I → Fin (2*s+1), s ≤ ∑ i, (a i).val →
    ∀ (P : Finset (K × K)) (hp : ∀ p ∈ P, (curve A B).Nonsingular p.1 p.2),
    (∀ p (h : p ∈ P) q (k : q ∈ P), ∃ R : (curve A B).Point,
      Point.some p.1 p.2 (hp p h) - Point.some q.1 q.2 (hp q k) = m • R) →
    (∀ p ∈ P, D * (1 + logHeight₁ (u^4*A) + logHeight₁ (u^6*B)) < logHeight₁ (u^2*p.1)) →
    (∀ p ∈ P, ∀ i : I,
      ((a i).val : ℝ) * logHeight₁ (u^2*p.1) ≤ 2 * (s : ℝ) *
        Sum.elim (fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v (u^2*p.1)))
          (fun v : ↥S => Real.posLog (FinitePlace.mk v.val (u^2*p.1))) i) →
    P.card ≤ L ^ (1+s)

lemma ht_div {K : Type} [Field K] [NumberField K] (x y : K) :
    logHeight₁ (x/y) ≤ logHeight₁ x + logHeight₁ y := by
  rw [div_eq_mul_inv]
  simpa only [logHeight₁_inv] using logHeight₁_mul_le x y⁻¹

lemma ht_y {K : Type} [Field K] [NumberField K] {X Y a b : K}
    (he : Y ^ 2 = X ^ 3 + a * X + b) {M : ℝ}
    (hc : (totalWeight K : ℝ) * Real.log 2 ≤ M)
    (ha : logHeight₁ a ≤ M) (hb : logHeight₁ b ≤ M) (hx : logHeight₁ X ≤ M) :
    logHeight₁ Y ≤ 4*M := by
  have h := logHeight₁_add_le (X^3 + a*X) b
  have h' := logHeight₁_add_le (X^3) (a*X)
  rw [← he, logHeight₁_pow] at h
  rw [logHeight₁_pow] at h'
  norm_num at h h'
  linarith [logHeight₁_mul_le a X]

lemma ht_addX {K : Type} [Field K] [NumberField K] {X Y Z W a b l : K}
    (h1 : Y ^ 2 = X ^ 3 + a * X + b)
    (h2 : W ^ 2 = Z ^ 3 + a * Z + b)
    (hl : l = (Y + W)/(X-Z) ∨ l = (3*X^2 + a)/(Y+Y))
    {M : ℝ} (hc : (totalWeight K : ℝ) * Real.log 2 ≤ M)
    (h3 : logHeight₁ (3:K) ≤ M)
    (ha : logHeight₁ a ≤ M) (hb : logHeight₁ b ≤ M)
    (hx : logHeight₁ X ≤ M) (hz : logHeight₁ Z ≤ M) :
    logHeight₁ (l^2 - X - Z) ≤ 32*M := by
  have hy := ht_y h1 hc ha hb hx
  have hw := ht_y h2 hc ha hb hz
  have hh : logHeight₁ l ≤ 14*M := by
    rcases hl with rfl | rfl
    · linarith [ht_div (Y+W) (X-Z), logHeight₁_add_le Y W, logHeight₁_sub_le X Z,
        zero_le_logHeight₁ X]
    · have hu := logHeight₁_mul_le 3 (X^2)
      rw [logHeight₁_pow] at hu
      norm_num at hu
      linarith [ht_div (3*X^2 + a) (Y+Y), logHeight₁_add_le (3*X^2) a,
        logHeight₁_add_le Y Y]
  have ht := logHeight₁_sub_le (l^2) X
  rw [logHeight₁_pow] at ht
  norm_num at ht
  linarith [logHeight₁_sub_le (l^2-X) Z]

lemma nonsing {K : Type} [Field K] [NumberField K] {A B x y : K}
    (hd : disc A B ≠ 0) (he : y^2 = x^3 + A*x + B) :
    (curve A B).Nonsingular x y := by
  have hh : (curve A B).Δ = -16 * disc A B := by
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, disc]
    ring
  apply (equation_iff_nonsingular_of_Δ_ne_zero (W := curve A B)
    (hh ▸ mul_ne_zero (by norm_num) hd)).mp
  simpa [equation_iff, curve] using he

lemma scaledEq {K : Type} [Field K] {A B x y : K}
    (he : y^2 = x^3 + A*x + B) (u : K) :
    (u^3*y)^2 = (u^2*x)^3 + u^4*A*(u^2*x) + u^6*B := by
  rw [mul_pow, he]
  ring

lemma scaledSlope {K : Type} [Field K] [DecidableEq K] (A B x y z w u : K)
    (hu : u ≠ 0) (hne : ¬(x = z ∧ y = w)) :
    u * ((curve A B).slope x z y ((curve A B).negY z w)) =
        (u^3*y + u^3*w)/(u^2*x-u^2*z) ∨
    u * ((curve A B).slope x z y ((curve A B).negY z w)) =
        (3*(u^2*x)^2 + u^4*A)/(u^3*y+u^3*y) := by
  simp only [WeierstrassCurve.Affine.slope, negY, curve, mul_zero, zero_mul, sub_zero, neg_neg, add_zero, sub_neg_eq_add]
  by_cases hx : x = z
  · right
    have hy : y ≠ w := fun h => hne ⟨hx,h⟩
    simp only [hx, if_true, if_neg hy]
    rw [← mul_add, show 3 * (u^2*z)^2 + u^4*A = u^3 * (u*(3*z^2 + A)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 3 hu), mul_div_assoc]
  · left
    simp only [if_neg hx]
    rw [← mul_sub, show u^3*y + u^3*w = u^2 * (u*(y+w)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hu), mul_div_assoc]

lemma smallDiff {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {A B x y z w u : K} (hu : u ≠ 0)
    (hp : (curve A B).Nonsingular x y) (hq : (curve A B).Nonsingular z w)
    (he : y^2 = x^3 + A*x + B) (hf : w^2 = z^3 + A*z + B)
    (hne : ¬(x = z ∧ y = w)) {M : ℝ} (hc : (totalWeight K : ℝ)*Real.log 2 ≤ M)
    (h3 : logHeight₁ (3:K) ≤ M) (ha : logHeight₁ (u^4*A) ≤ M)
    (hb : logHeight₁ (u^6*B) ≤ M)
    (hx : logHeight₁ (u^2*x) ≤ M) (hz : logHeight₁ (u^2*z) ≤ M) :
    ∃ X Y : K, ∃ h : (curve A B).Nonsingular X Y,
      Point.some x y hp - Point.some z w hq = Point.some X Y h ∧
        logHeight₁ (u^2*X) ≤ 32*M := by
  have h' : ¬(x = z ∧ y = (curve A B).negY z ((curve A B).negY z w)) := by
    simpa [negY, curve] using hne
  rw [sub_eq_add_neg, Point.neg_some, Point.add_some h']
  refine ⟨_, _, _, rfl, ?_⟩
  have ha' (l : K) : u^2 * ((curve A B).addX x z l) = (u*l)^2 - u^2*x - u^2*z := by
    simp [addX, curve]
    ring
  rw [ha']
  exact ht_addX (scaledEq he u) (scaledEq hf u) (scaledSlope A B x y z w u hu hne)
    hc h3 ha hb hx hz

-- Three descents replace the multiplier two by eight. The height grows by
-- a factor 64, which dominates the loss of 32 in the subtraction estimate.
lemma eightRepresentatives {G : Type} [AddCommGroup G] (S : Finset G)
    (hs : ∀ p : G, ∃ r ∈ S, ∃ q : G, p = r + (2:ℕ) • q) :
    ∃ T : Set G, T.Finite ∧ ∀ p : G, ∃ r ∈ T, ∃ q : G, p = r + (8:ℕ) • q := by
  let f := fun v : G × G × G => v.1 + (2:ℕ) • v.2.1 + (4:ℕ) • v.2.2
  refine ⟨_, (S.finite_toSet.prod (S.finite_toSet.prod S.finite_toSet)).image f, ?_⟩
  intro p
  obtain ⟨a,ha,u,hu⟩ := hs p
  obtain ⟨b,hb,v,hv⟩ := hs u
  obtain ⟨c,hc,q,hq⟩ := hs v
  refine ⟨f (a,b,c), ⟨(a,b,c), ⟨ha,hb,hc⟩, rfl⟩, q, ?_⟩
  rw [hu,hv,hq]
  dsimp [f]
  abel

lemma descent {G : Type} [AddCommGroup G] (h : G → ℝ)
    (hfin : ∀ C, {p : G | h p ≤ C}.Finite)
    (A B : ℝ) (hd : ∀ p : G, 4*h p ≤ h ((2:ℕ) • p) + A)
    (hs : ∀ p q : G, h (p-q) ≤ 32*(h p + h q + B))
    (weak : ∃ S : Finset G, ∀ p : G, ∃ r ∈ S, ∃ q : G, p = r + (2:ℕ) • q) :
    Module.Finite ℤ G := by
  classical
  obtain ⟨S,hS⟩ := weak
  obtain ⟨T,hT,hT'⟩ := eightRepresentatives S hS
  obtain ⟨C,hC⟩ := (hT.image h).bddAbove
  let R := (32*(C+B) + 21*A)/32
  let F := T ∪ {p : G | h p ≤ R}
  let U := Submodule.span ℤ F
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨F, hT.union (hfin R), Submodule.eq_top_iff'.mpr ?_⟩
  intro z
  change z ∈ U
  by_contra hz
  let bad := {p : G | p ∉ U ∧ h p ≤ h z}
  have hf : bad.Finite := (hfin (h z)).subset (fun _ hp => hp.2)
  obtain ⟨p,⟨hp,hpz⟩,hmin⟩ := Set.exists_min_image bad h hf ⟨z,hz,le_rfl⟩
  have hbig : R < h p := lt_of_not_ge (fun hle => hp (Submodule.subset_span (.inr hle)))
  obtain ⟨r,hr,q,hq⟩ := hT' p
  have hrC : h r ≤ C := hC (Set.mem_image_of_mem h hr)
  have heq : p-r = (2:ℕ) • ((2:ℕ) • ((2:ℕ) • q)) := by rw [hq]; abel
  have ht := hs p r
  rw [heq] at ht
  have hlt : h q < h p := by
    unfold R at hbig
    linarith [hd q, hd ((2:ℕ) • q), hd ((2:ℕ) • ((2:ℕ) • q))]
  have hmem : q ∈ U := by
    by_contra h
    exact hlt.not_ge (hmin q ⟨h, hlt.le.trans hpz⟩)
  apply hp
  rw [hq]
  exact U.add_mem (Submodule.subset_span (.inl hr)) (U.toAddSubgroup.nsmul_mem hmem _)

lemma pointEq {K : Type} [Field K] {A B x y : K}
    (hp : (curve A B).Nonsingular x y) : y^2 = x^3 + A*x + B := by
  simpa [equation_iff, curve] using ((nonsingular_iff ..).mp hp).1

lemma mulTwoX {K : Type} [Field K] [NumberField K] [DecidableEq K] {A B : K}
    (χ : (curve A B).Point → K) (hz : χ 0 = 0)
    (hc : ∀ x y (hp : (curve A B).Nonsingular x y), χ (Point.some x y hp) = x)
    {x y : K} (hp : (curve A B).Nonsingular x y) :
    χ ((2:ℕ) • Point.some x y hp) =
      (x^4 - 2*A*x^2 - 8*B*x + A^2) / (4*y^2) := by
  have he := pointEq hp
  rw [two_nsmul]
  by_cases hy : y = 0
  · rw [Point.add_of_Y_eq rfl (by simp [negY, curve, hy]), hz]
    simp [hy]
  have hn : y ≠ (curve A B).negY x y := by
    simp only [negY, curve, zero_mul, sub_zero]
    intro e
    apply hy
    linear_combination e / 2
  rw [Point.add_of_Y_ne hn, hc]
  simp only [WeierstrassCurve.Affine.slope, if_true, if_neg hn]
  simp only [addX, negY, curve,
    mul_zero, zero_mul, sub_zero, add_zero, sub_neg_eq_add]
  rw [← two_mul y]
  field_simp
  linear_combination -32*x*he

-- On the diagonal the projective addition map takes (x²,2x,1) to
-- (x⁴-2Ax²-8Bx+A²,4y²,0). Its height is that of the doubled point,
-- also for y = 0 with the convention that infinity has height zero.
lemma dupHeight {K : Type} [Field K] [NumberField K] [DecidableEq K] {A B : K}
    (hd : disc A B ≠ 0) (χ : (curve A B).Point → K) (hz : χ 0 = 0)
    (hc : ∀ x y (hp : (curve A B).Nonsingular x y), χ (Point.some x y hp) = x) :
    ∃ C : ℝ, ∀ p, 4*logHeight₁ (χ p) ≤ logHeight₁ (χ ((2:ℕ) • p)) + C := by
  have hh : (curve A B).Δ = -16 * disc A B := by
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, disc]
    ring
  have hi : WeierstrassCurve.IsElliptic (curve A B) :=
    (WeierstrassCurve.isElliptic_iff _).mpr
      (isUnit_iff_ne_zero.mpr (hh ▸ mul_ne_zero (by norm_num) hd))
  obtain ⟨C,hC⟩ := WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
    (curve A B)
  refine ⟨max 0 C, ?_⟩
  intro p
  cases p with
  | zero =>
    change 4 * logHeight₁ (χ 0) ≤ logHeight₁ (χ ((2:ℕ) • 0)) + _
    simp [hz]
  | some x y hp =>
    let v : Fin 3 → K := ![x^2, 2*x, 1]
    have hv : 2 * logHeight₁ x ≤ logHeight v := by
      have hh' := logHeight_comp_le ![(0:Fin 3), 2] v
      have hx : v ∘ ![(0:Fin 3), 2] = ![x^2,1] := by
        funext i; fin_cases i <;> rfl
      rw [hx, ← logHeight₁_eq_logHeight, logHeight₁_pow] at hh'
      norm_num at hh'
      exact hh'
    have he := pointEq hp
    have hv' : (fun i => MvPolynomial.eval v ((curve A B).addSubMap i)) =
        ![x^4 - 2*A*x^2 - 8*B*x + A^2, 4*y^2, 0] := by
      funext i
      fin_cases i <;> simp [WeierstrassCurve.addSubMap, curve, v, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, he] <;> ring
    have ht := (abs_le.mp (hC v)).1
    rw [hv', logHeight_cons_cons_cons_zero, ← logHeight₁_div_eq_logHeight] at ht
    rw [hc, mulTwoX χ hz hc hp]
    linarith [le_max_right (0:ℝ) C]

lemma finiteLow {K : Type} [Field K] [NumberField K] [DecidableEq K] {A B : K}
    (χ : (curve A B).Point → K)
    (hc : ∀ x y (hp : (curve A B).Nonsingular x y), χ (Point.some x y hp) = x)
    (C : ℝ) : {p | logHeight₁ (χ p) ≤ C}.Finite := by
  refine Set.Finite.of_finite_fibers χ ?_ ?_
  · apply (NumberField.finite_setOfPred_logHeight₁_le K C).subset
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  intro x _
  by_cases he : ∃ y, (curve A B).Nonsingular x y
  · obtain ⟨y,hy⟩ := he
    let P := Point.some x y hy
    apply (show ({0,P,-P} : Set (curve A B).Point).Finite by simp).subset
    intro p hp
    replace hp := hp.2
    cases p
    · exact .inl rfl
    rename_i u v h
    change χ (Point.some u v h) = x at hp
    rw [hc] at hp
    subst u
    have eq := (pointEq h).trans (pointEq hy).symm
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with he|he
    · subst v
      exact .inr (.inl rfl)
    · right; right
      change Point.some x v h = -Point.some x y hy
      rw [Point.neg_some, Point.some.injEq]
      exact ⟨rfl, by simpa [curve, negY] using he⟩
  · apply (Set.finite_singleton (0 : (curve A B).Point)).subset
    intro p hp
    replace hp := hp.2
    cases p
    · exact rfl
    rename_i u v h
    change χ (Point.some u v h) = x at hp
    rw [hc] at hp
    subst u
    exact (he ⟨v,h⟩).elim

lemma finiteGeneration {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {A B : K} (hd : disc A B ≠ 0)
    (weak : ∃ S : Finset (curve A B).Point, ∀ p : (curve A B).Point,
      ∃ r ∈ S, ∃ q : (curve A B).Point, p = r + (2:ℕ) • q) :
    Module.Finite ℤ (curve A B).Point := by
  let χ : (curve A B).Point → K := fun p => match p with
    | .zero => 0
    | .some x _ _ => x
  have hz : χ 0 = 0 := rfl
  have hc (x y) (hp : (curve A B).Nonsingular x y) : χ (Point.some x y hp) = x := rfl
  obtain ⟨C,hC⟩ := dupHeight hd χ hz hc
  let t := (totalWeight K : ℝ)*Real.log 2
  let B₀ := t + logHeight₁ (3:K) + logHeight₁ A + logHeight₁ B
  refine descent (fun p => logHeight₁ (χ p)) (finiteLow χ hc) C B₀ hC ?_ weak
  intro p q
  let M := logHeight₁ (χ p) + logHeight₁ (χ q) + B₀
  have hp := zero_le_logHeight₁ (χ p)
  have hq := zero_le_logHeight₁ (χ q)
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have ha := zero_le_logHeight₁ A
  have hb := zero_le_logHeight₁ B
  have h3 := zero_le_logHeight₁ (3:K)
  have hm : 0 ≤ M := by unfold M B₀; linarith
  have hm₁ : t ≤ M := by unfold M B₀; linarith
  have hm₂ : logHeight₁ (3:K) ≤ M := by unfold M B₀; linarith
  have hm₃ : logHeight₁ A ≤ M := by unfold M B₀; linarith
  have hm₄ : logHeight₁ B ≤ M := by unfold M B₀; linarith
  have hm₅ : logHeight₁ (χ p) ≤ M := by unfold M B₀; linarith
  have hm₆ : logHeight₁ (χ q) ≤ M := by unfold M B₀; linarith
  change logHeight₁ (χ (p-q)) ≤ 32*M
  generalize M = N at hm hm₁ hm₂ hm₃ hm₄ hm₅ hm₆ ⊢
  cases p with
  | zero =>
    have hx (Q : (curve A B).Point) : χ (-Q) = χ Q := by
      cases Q with
      | zero => change χ (-(0 : (curve A B).Point)) = _; rw [neg_zero]
      | some x y h => rw [Point.neg_some]
    change logHeight₁ (χ (0-q)) ≤ _
    rw [zero_sub, hx]
    linarith
  | some x y hx =>
    cases q with
    | zero =>
      change logHeight₁ (χ (Point.some x y hx - 0)) ≤ _
      rw [sub_zero]
      linarith
    | some z w hz' =>
      by_cases he : x = z ∧ y = w
      · have heq : Point.some x y hx = Point.some z w hz' := by rw [Point.some.injEq]; exact he
        rw [heq, sub_self, hz, logHeight₁_zero]
        positivity
      change logHeight₁ x ≤ N at hm₅
      change logHeight₁ z ≤ N at hm₆
      obtain ⟨X,Y,hXY,hsub,hle⟩ := smallDiff (u := (1:K)) one_ne_zero hx hz'
        (pointEq hx) (pointEq hz') he hm₁ hm₂ (by simpa using hm₃) (by simpa using hm₄)
        (by simpa using hm₅) (by simpa using hm₆)
      rw [hsub]
      change logHeight₁ X ≤ 32*N
      simpa using hle

-- Split off torsion, then reduce each free coordinate modulo n.
-- Distinct points of one color differ by n times a nontorsion point.
lemma classColors (G : Type) [AddCommGroup G] [Module.Finite ℤ G]
    (T : ℕ) (e : Submodule.torsion ℤ G ↪ Fin T)
    (n : ℕ) (hn : 0 < n) :
    ∃ f : G → Fin (T * n ^ Module.finrank ℤ G),
    ∀ p q, f p = f q → p ≠ q →
      ∃ r : G, r ∉ Submodule.torsion ℤ G ∧ p - q = n • r := by
  classical
  let U := Submodule.torsion ℤ G
  let M := G ⧸ U
  let π := U.mkQ
  have hf : Module.finrank ℤ M = Module.finrank ℤ G := by
    rw [← finrank_quotient_torsion_eq (M := G), ← Submodule.torsion_int,
      Submodule.toAddSubgroup_toIntSubmodule]
  let b := (Module.finBasis ℤ M).equivFun
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective π
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  have hs (z : M) : π (σ z) = z := LinearMap.congr_fun hσ z
  have hk (z : G) : π z = 0 ↔ z ∈ U := Submodule.Quotient.mk_eq_zero U
  let t : G → U := fun p => ⟨p - σ (π p), (hk _).mp (by rw [map_sub, hs, sub_self])⟩
  let : NeZero n := ⟨hn.ne'⟩
  let C := Fin T × (Fin (Module.finrank ℤ M) → ZMod n)
  have hc : Fintype.card C = T * n ^ Module.finrank ℤ G := by
    simp [C, ZMod.card, hf]
  let j := Fintype.equivFinOfCardEq hc
  refine ⟨fun p => j (e (t p), fun i => (b (π p) i : ZMod n)), ?_⟩
  intro p q hpq hne
  have he := j.injective hpq
  have ht : p - σ (π p) = q - σ (π q) :=
    congrArg Subtype.val (e.injective (congrArg Prod.fst he))
  have hd : ∀ i, (n : ℤ) ∣ b (π p) i - b (π q) i := fun i =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      (congrFun (congrArg Prod.snd he) i).symm
  choose u hu using hd
  let z := b.symm u
  have hz : π p - π q = n • z := by
    apply b.injective
    rw [map_sub, map_nsmul, LinearEquiv.apply_symm_apply]
    ext i
    simpa only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] using hu i
  have hp : p - q = n • σ z := by
    rw [← map_nsmul, ← hz, map_sub]
    calc
      _ = p - σ (π p) - q + σ (π p) := by abel
      _ = _ := by rw [ht]; abel
  refine ⟨σ z, ?_, hp⟩
  intro h
  have h0 := (hk _).mpr h
  rw [hs] at h0
  rw [h0, map_zero, smul_zero] at hp
  exact hne (sub_eq_zero.mp hp)

lemma notTorsion {G : Type} [AddCommGroup G] {r : G} (hr : r ∉ Submodule.torsion ℤ G)
    {m : ℕ} (hm : 0 < m) : m • r ∉ Submodule.torsion ℤ G := by
  intro h
  apply hr
  change m • r ∈ (Submodule.torsion ℤ G).toAddSubgroup at h
  change r ∈ (Submodule.torsion ℤ G).toAddSubgroup
  rw [Submodule.torsion_int, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at h ⊢
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k*m, Nat.mul_pos hk hm, by rw [mul_smul, he]⟩

lemma localSum {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {x : K}
    (hx : x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    (∑ i : InfinitePlace K ⊕ ↥S, Sum.elim
        (fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
        (fun v : ↥S => Real.posLog (FinitePlace.mk v.val x)) i) =
    logHeight₁ x := by
  classical
  rw [NumberField.logHeight₁_eq, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  have ho : Function.support (fun v : HeightOneSpectrum (𝓞 K) =>
      Real.posLog (FinitePlace.mk v x)) ⊆ (S : Set _) := by
    intro v hv
    by_contra h
    apply hv
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _),
      FinitePlace.mk_apply, FinitePlace.norm_embedding']
    exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr (hx v h)
  change (∑ i : ↥S, Real.posLog (FinitePlace.mk i.val x)) =
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v x)
  rw [finsum_eq_sum_of_support_subset _ ho]
  exact Finset.sum_finset_coe (fun v => Real.posLog (FinitePlace.mk v x)) S

-- Round the shares down in units of 1/(2s). At least half the mass remains.
lemma weightGrid {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ℝ) (hh : 0 < h) (he : ∑ i, f i = h) :
    ∃ a : ι → Fin (2 * Fintype.card ι + 1),
    Fintype.card ι ≤ ∑ i, (a i).val ∧ (∑ i, (a i).val) ≤ 2 * Fintype.card ι ∧
      ∀ i, ((a i).val : ℝ) * h ≤ 2 * (Fintype.card ι : ℝ) * f i := by
  classical
  let n := Fintype.card ι
  let g := fun i => 2 * (n : ℝ) * f i / h
  have hg : ∑ i, g i = 2 * (n : ℝ) := by
    dsimp [g]
    rw [← Finset.sum_div, ← Finset.mul_sum, he, mul_div_cancel_right₀ _ hh.ne']
  have hl (i : ι) : (⌊g i⌋₊ : ℝ) ≤ g i := Nat.floor_le (by
    unfold g
    have := hf i
    positivity)
  have hu : (∑ i, ⌊g i⌋₊) ≤ 2 * n := by
    have hu' := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)).trans_eq hg
    exact_mod_cast hu'
  have hd : n ≤ ∑ i, ⌊g i⌋₊ := by
    have hw := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (Nat.lt_floor_add_one (g i)).le)
    rw [hg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hw
    have : (n : ℝ) ≤ ∑ i, (⌊g i⌋₊ : ℝ) := by unfold n at *; linarith
    exact_mod_cast this
  have hk (i : ι) : ⌊g i⌋₊ < 2 * n + 1 :=
    Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun j => ⌊g j⌋₊)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hu)
  exact ⟨fun i => ⟨_, hk i⟩, hd, hu, fun i => (le_div_iff₀ hh).mp (hl i)⟩

-- Assign each vector weight 2 to the power minus its digit sum.
-- The total is at most 2^s, and each admissible vector weighs at least 4^(-s).
lemma countGrid {ι : Type} [Fintype ι]
    (s : Finset (ι → Fin (2 * Fintype.card ι + 1)))
    (hs : ∀ a ∈ s, (∑ i, (a i).val) ≤ 2 * Fintype.card ι) :
    s.card ≤ 8 ^ Fintype.card ι := by
  classical
  let n := Fintype.card ι
  let F := Fin (2 * n + 1)
  let w := fun (i : F) => (1/2 : ℝ) ^ i.val
  have hw : ∑ i : F, w i ≤ 2 := by
    unfold w F
    rw [Fin.sum_univ_eq_sum_range (fun i => (1/2 : ℝ) ^ i), Finset.range_eq_Ico]
    exact (geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).trans (by norm_num)
  have hc : (s.card : ℝ) * (1/2 : ℝ) ^ (2*n) ≤ 2 ^ n := by
    calc
      _ = ∑ _a ∈ s, (1/2 : ℝ) ^ (2*n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ s, ∏ i, w (a i) := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        unfold w
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hs a ha)
      _ ≤ ∑ a : ι → F, ∏ i, w (a i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Finset.prod_nonneg fun _ _ => by unfold w; positivity)
      _ = ∏ _i : ι, ∑ j : F, w j := (Fintype.prod_sum (fun (_i : ι) (j : F) => w j)).symm
      _ ≤ ∏ _i : ι, (2 : ℝ) := Finset.prod_le_prod
        (fun _ _ => Finset.sum_nonneg fun _ _ => by unfold w; positivity) (fun _ _ => hw)
      _ = _ := by simp [n]
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_mul,
    ← mul_pow] at hc
  norm_num at hc
  exact_mod_cast hc

lemma byProfile {α ι : Type} [Fintype ι] (P : Finset α) (f : α → ι → ℝ)
    (h : α → ℝ) (hf : ∀ p ∈ P, ∀ i, 0 ≤ f p i) (hh : ∀ p ∈ P, 0 < h p)
    (he : ∀ p ∈ P, ∑ i, f p i = h p) (B : ℕ)
    (hs : ∀ a : ι → Fin (2 * Fintype.card ι + 1), Fintype.card ι ≤ ∑ i, (a i).val →
      ∀ U : Finset α, U ⊆ P →
        (∀ p ∈ U, ∀ i, ((a i).val : ℝ) * h p ≤ 2 * (Fintype.card ι : ℝ) * f p i) →
        U.card ≤ B) :
    P.card ≤ B * 8 ^ Fintype.card ι := by
  classical
  have hgrid (p : α) (hp : p ∈ P) := weightGrid (f p) (hf p hp) (h p) (hh p hp) (he p hp)
  choose! c hc using hgrid
  have hk : (P.image c).card ≤ 8 ^ Fintype.card ι := by
    apply countGrid
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact (hc p hp).2.1
  refine (Finset.card_le_mul_card_image (f := c) P B ?_).trans (Nat.mul_le_mul_left _ hk)
  intro a ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  refine hs _ (hc p hp).1 _ (Finset.filter_subset ..) ?_
  intro q hq
  obtain ⟨hq, eq⟩ := Finset.mem_filter.mp hq
  rw [← eq]
  exact (hc q hq).2.2

lemma splitCount {α : Type} (F : Finset α) {c : ℕ} (f : α → Fin c)
    (small : α → Prop) (B : ℕ)
    (hl : ∀ p ∈ F, ∀ q ∈ F, f p = f q → small p → small q → p = q)
    (hu : ∀ P : Finset α, P ⊆ F → (∀ p ∈ P, ¬ small p) →
        (∀ p ∈ P, ∀ q ∈ P, f p = f q) → P.card ≤ B) :
    F.card ≤ (1+B)*c := by
  classical
  have h := Finset.card_le_mul_card_image_of_maps_to (s := F)
    (t := Finset.univ) (f := f) (fun p _ => Finset.mem_univ _) (1+B)
  rw [Finset.card_univ, Fintype.card_fin] at h
  apply h
  intro i _
  let U := F.filter (fun p => f p = i)
  have ht : U ⊆ F := Finset.filter_subset ..
  have hc (p) (hp : p ∈ U) (q) (hq : q ∈ U) : f p = f q :=
    (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  change U.card ≤ 1+B
  rw [← Finset.card_filter_add_card_filter_not (s := U) small]
  apply Nat.add_le_add
  · rw [Finset.card_le_one]
    intro p hp q hq
    obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hs'⟩ := Finset.mem_filter.mp hq
    exact hl p (ht hp) q (ht hq) (hc p hp q hq) hs hs'
  · exact hu _ (Finset.Subset.trans (Finset.filter_subset ..) ht)
      (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun p hp q hq => hc p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)

lemma absorb (L T m n s r : ℕ) (hL : 0 < L) :
    (1 + L ^ (1+s) * 8 ^ s) * (T * (m*n)^r) ≤
      (2 * (T+1) * (8*L + m*n + 1)) ^ (1+s+r) := by
  let b := 8*L + m*n + 1
  have hb : 0 < b := by unfold b; omega
  have h : L ^ (1+s) * 8 ^ s ≤ b ^ (1+s) := by
    calc
      _ ≤ L ^ (1+s) * 8 ^ (1+s) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (L*8) ^ (1+s) := (mul_pow ..).symm
      _ ≤ _ := Nat.pow_le_pow_left (by unfold b; omega) _
  have hs : 1 + L ^ (1+s) * 8 ^ s ≤ 2 * b ^ (1+s) := by
    have := Nat.one_le_pow (1+s) b hb
    omega
  have hr : (m*n)^r ≤ b^r := Nat.pow_le_pow_left (by unfold b; omega) _
  calc
    _ ≤ (2 * b ^ (1+s)) * ((T+1) * b^r) :=
      Nat.mul_le_mul hs (Nat.mul_le_mul (by omega) hr)
    _ = (2 * (T+1)) * b ^ (1+s+r) := by rw [pow_add]; ring
    _ ≤ (2 * (T+1)) ^ (1+s+r) * b ^ (1+s+r) := by
      apply Nat.mul_le_mul_right
      simpa using (Nat.pow_le_pow_right (by omega : 0 < 2*(T+1)) (show 1 ≤ 1+s+r by omega))
    _ = _ := (mul_pow ..).symm

lemma boundAll {α : Type} (s : Set α) (B : ℕ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → t.card ≤ B) :
    (s.encard : ENNReal) ≤ ENNReal.ofReal (B : ℝ) := by
  have hf : s.Finite := by
    by_contra hi
    obtain ⟨t, ht, he⟩ := Set.Infinite.exists_subset_card_eq hi (B+1)
    have := h t ht
    omega
  rw [hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
  exact_mod_cast h hf.toFinset (by rw [hf.coe_toFinset])

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_lang_conjecture_uniform_bound_integral_points_elliptic_curves.main := by
  classical
  intro fg tors gap approx K _ _ _
  obtain ⟨T, hT⟩ := tors K
  obtain ⟨m, L, D, hm, hL, hD, ha⟩ := approx K
  let c := (totalWeight K : ℝ) * Real.log 2
  let J := D + c + logHeight₁ (3:K) + 1
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hg := zero_le_logHeight₁ (3:K)
  have hj : 0 < J := by unfold J; linarith
  obtain ⟨n, hn, hn'⟩ := gap K (32*J) (by positivity)
  let C := 2 * (T+1) * (8*L + m*n + 1)
  have hC : 1 < C := by unfold C; nlinarith [Nat.zero_le (8*L+m*n)]
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  intro A B hA hB hd hq S
  have hgen := finiteGeneration hd (fg K A B hd)
  obtain ⟨e⟩ := hT A B hd
  obtain ⟨u, hu, hgap⟩ := hn' A B hA hB hd hq
  obtain ⟨f, hf⟩ := classColors (curve A B).Point T e (m*n) (Nat.mul_pos hm hn)
  let I := InfinitePlace K ⊕ ↥S
  let s := Fintype.card I
  let r := Module.finrank ℤ (curve A B).Point
  have hs : 1 + S.card + Fintype.card (InfinitePlace K) + r = 1+s+r := by
    simp [s, I, Fintype.card_sum, add_assoc, add_comm]
  let a := (u:K)^4*A
  let b := (u:K)^6*B
  let H := 1 + logHeight₁ a + logHeight₁ b
  let M := J * H
  have hH : 1 ≤ H := by unfold H; linarith [zero_le_logHeight₁ a, zero_le_logHeight₁ b]
  have hmj : J ≤ M := le_mul_of_one_le_right hj.le hH
  have hmh : H ≤ M := le_mul_of_one_le_left (by linarith) (by unfold J; linarith)
  have hmc : c ≤ M := by unfold J at hmj; linarith
  have hm3 : logHeight₁ (3:K) ≤ M := by unfold J at hmj; linarith
  have hma : logHeight₁ a ≤ M := by unfold H at hmh; linarith [zero_le_logHeight₁ b]
  have hmb : logHeight₁ b ≤ M := by unfold H at hmh; linarith [zero_le_logHeight₁ a]
  have hmd : D*H ≤ M := mul_le_mul_of_nonneg_right (by unfold J; linarith) (by linarith)
  let x := fun p : K × K => (u:K)^2*p.1
  let h := fun p => logHeight₁ (x p)
  let w := fun p : K × K => Sum.elim
    (fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v (x p)))
    (fun v : ↥S => Real.posLog (FinitePlace.mk v.val (x p)))
  change _ ≤ ENNReal.ofReal ((C:ℝ) ^ (1 + S.card + Fintype.card (InfinitePlace K) + r))
  rw [hs, ← Nat.cast_pow]
  apply boundAll
  intro F hF
  have eq (p : K × K) (hp : p ∈ F) : p.2^2 = p.1^3 + A*p.1 + B := (hF hp).1
  have ns (p : K × K) (hp : p ∈ F) := nonsing hd (eq p hp)
  let col := fun p : K × K => if hp : p ∈ F then f (Point.some p.1 p.2 (ns p hp)) else f 0
  have lift (p) (hp : p ∈ F) (q) (hq : q ∈ F) (he : col p = col q) (hne : p ≠ q) :
      ∃ R : (curve A B).Point, R ∉ Submodule.torsion ℤ (curve A B).Point ∧
        Point.some p.1 p.2 (ns p hp) - Point.some q.1 q.2 (ns q hq) = (m*n) • R := by
    apply hf
    · simpa only [col, dif_pos hp, dif_pos hq] using he
    · intro ht
      exact hne (Prod.ext (Point.some.inj ht).1 (Point.some.inj ht).2)
  refine (splitCount F col (fun p => h p ≤ M) (L ^ (1+s) * 8 ^ s) ?_ ?_).trans
    (absorb L T m n s r hL)
  · intro p hp q hq he hx hz
    by_contra hne
    obtain ⟨R,hr,hr'⟩ := lift p hp q hq he hne
    obtain ⟨X,Y,hxy,hsub,hsmall⟩ := smallDiff hu (ns p hp) (ns q hq) (eq p hp) (eq q hq)
      (fun heq => hne (Prod.ext heq.1 heq.2)) hmc hm3 hma hmb hx hz
    rw [Nat.mul_comm m n, mul_smul] at hr'
    have high := hgap (m • R) (notTorsion hr hm) X Y hxy (hr'.symm.trans hsub)
    rw [mul_assoc] at high
    exact (not_lt_of_ge hsmall) high
  · intro P hp hlarge hcol
    have huge (p) (hh : p ∈ P) : M < h p := lt_of_not_ge (hlarge p hh)
    refine byProfile P w h ?_ (fun p hpp => lt_trans (lt_of_lt_of_le hj hmj) (huge p hpp))
      ?_ (L ^ (1+s)) ?_
    · intro p _ i
      cases i with
      | inl v => exact mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      | inr v => exact Real.posLog_nonneg
    · intro p hpp
      apply localSum S (x := x p)
      let O := (S : Set (HeightOneSpectrum (𝓞 K))).integer K
      have hmU : (u:K) ∈ O := O.algebraMap_mem u
      exact O.mul_mem (O.pow_mem hmU 2) (hF (hp hpp)).2.1
    · intro t ht U hU hw
      refine ha A B (u:K) hd hu S t ht U (fun p hu' => ns p (hp (hU hu'))) ?_
        (fun p hh => lt_of_le_of_lt hmd (huge p (hU hh))) hw
      intro p hpp q hqq
      by_cases hnq : p = q
      · subst q
        exact ⟨0, by simp⟩
      obtain ⟨R,_,hr⟩ := lift p (hp (hU hpp)) q (hp (hU hqq))
        (hcol p (hU hpp) q (hU hqq)) hnq
      rw [mul_smul] at hr
      exact ⟨n • R, hr⟩

end OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R1
