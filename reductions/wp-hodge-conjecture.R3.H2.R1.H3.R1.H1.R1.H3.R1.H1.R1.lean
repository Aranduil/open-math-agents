import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R1.H1
-- Credit: @William7743

/-!
# Finite point sets for individual cochain tests

Conditional reduction of the first hypothesis of #402145 by @William7743,
following #399891, the statement by @Hennyrick and the reductions by
@zxcipo753 and @Falcury. We reuse the projector, evaluation and chain
functoriality lemmas of Route04.Cap in the imported ancestor.

H1 is the open geometric input. Fix one tuple of rational cocycles
on a neighborhood dual to the prescribed chains. At every resolution
some member should detect a cycle near a finite cloud of points in X.
The cycle may leave X. The homogeneous evaluation ranks of the cloud
above a threshold must be small compared with the full system in k+2
variables. That threshold may depend on the individual tuple and on
the requested factor. No projections, common carriers, or homology
relations occur in this test.

For motivation, a nonzero rational combination carried by an algebraic
set of dimension at most k would suffice. A dual tuple detects its
representative. Sample an arbitrarily fine finite net there. The Hilbert
function is O(b^k) and the comparison dimension grows as b^(k+1).
This motivation does not prove H1 or its independence from Hodge.

H2 asks for an ambient extension of a neighborhood retraction, uniformly
continuous on a possibly smaller open neighborhood. H3 asks for finite
rational coordinates reading all closed cochains on cycles. Compact
neighborhood retract theory and finite Betti numbers motivate these
two separate topological inputs.

For each threshold take the spans of all retracted finite coordinates.
Minimize dimension as resolution shrinks, then maximize the minimum as
the degree threshold grows. These are finite dimensional arguments over
the rationals. The resulting threshold works for all tuples. At each
resolution, thin to at most N generators, where N is the model dimension.
If all rational vectors could be interpolated off their common carrier,
pull back interpolators of the standard basis. H1 gives a nonzero value
inside the very span annihilated by these interpolators.

Each homogeneous family pulled back by a projection restricts to a
product of small evaluation spaces. Its columns are dependent there.
Compact separation on unit lifts transfers exact vanishing to all
nearby projected points, even when phases vary. We get every index
in the finite list, so the density constant can be one.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators Topology
open MvPolynomial (eval IsHomogeneous)

open Route04.Cap (same_line eval_smul cont_proj push_inside project_boundary project_cycle stays_fixed)

namespace DualCloud

/-- In a finite-dimensional quotient, a single threshold works at every
resolution. The witness sets need not be closed or have compatible elements. -/
lemma stabilize {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (W : ℕ → ℝ → Set E)
    (h : ∀ {b c : ℕ} {r t : ℝ}, b ≤ c → r ≤ t → W b r ⊆ W c t) :
    ∃ B, ∀ δ, 0 < δ → ∀ C, ∃ ρ, 0 < ρ ∧ W C ρ ⊆ span ℚ (W B δ) := by
  let D := fun b t => span ℚ (W b t)
  have mono : ∀ {b c : ℕ} {r t : ℝ}, b ≤ c → r ≤ t → D b r ≤ D c t :=
    fun h₁ h₂ => span_mono (h h₁ h₂)
  have hm (b : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ t, 0 < t → D b r ≤ D b t := by
    let P := fun n : ℕ => ∃ t : ℝ, 0 < t ∧ finrank ℚ (D b t) = n
    have ex : ∃ n, P n := ⟨_, 1, zero_lt_one, rfl⟩
    obtain ⟨r, hr, e⟩ := Nat.find_spec ex
    refine ⟨r, hr, fun t ht => ?_⟩
    have hle : D b (min r t) ≤ D b r := mono le_rfl (min_le_left _ _)
    have e' : D b (min r t) = D b r :=
      Submodule.eq_of_le_of_finrank_le hle (e.le.trans
        (Nat.find_min' ex ⟨_, lt_min hr ht, rfl⟩))
    exact e' ▸ mono (b := b) (c := b) (r := min r t) le_rfl (min_le_right _ _)
  choose r hr hmin using hm
  have hup {b c : ℕ} (bc : b ≤ c) : D b (r b) ≤ D c (r c) :=
    (hmin b (r c) (hr c)).trans (mono bc le_rfl)
  let d := fun b => finrank ℚ (D b (r b))
  let N := finrank ℚ E
  have dn (b : ℕ) : d b ≤ N := Submodule.finrank_le _
  have ex : ∃ n, ∃ b, N - d b = n := ⟨_, 0, rfl⟩
  obtain ⟨B, hb⟩ := Nat.find_spec ex
  refine ⟨B, fun δ hδ C => ⟨r C, hr C, ?_⟩⟩
  have le : D C (r C) ≤ D B (r B) := by
    rcases le_total C B with hCB | hBC
    · exact hup hCB
    · have hge : N - d B ≤ N - d C := hb.le.trans (Nat.find_min' ex ⟨C,rfl⟩)
      have hcd : d C ≤ d B := by have := dn C; omega
      exact (Submodule.eq_of_le_of_finrank_le (hup hBC) hcd).ge
  exact fun x hx => hmin B δ hδ (le (subset_span hx))

lemma thinning {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (W : Set E) : ∃ S : Set E, S ⊆ W ∧ span ℚ S = span ℚ W ∧
       ∃ _ : Fintype S, Fintype.card S ≤ finrank ℚ E := by
  obtain ⟨S,hS,hs,hli⟩ := exists_linearIndependent ℚ W
  haveI : Finite S := hli.finite
  letI := Fintype.ofFinite S
  exact ⟨S,hS,hs,inferInstance,hli.fintype_card_le_finrank⟩

/-- A complete linear system in the projection variables. Evaluation away
from the origin detects every nontrivial linear combination. -/
lemma test_family (k b : ℕ) (hb : 0 < b) :
    ∃ (m : ℕ) (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ),
      finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (k+2)) ℂ b) = m+1 ∧
      (∀ i, (P i).IsHomogeneous b) ∧
      (∀ v : Fin (m+1) → ℂ, ‖v‖ = 1 → ∃ u, u ≠ 0 ∧ ∑ i, v i * eval u (P i) ≠ 0) := by
  let H := MvPolynomial.homogeneousSubmodule (Fin (k+2)) ℂ b
  haveI : Module.Finite ℂ H := Module.Finite.iff_fg.mpr
    (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  let a : H := ⟨MvPolynomial.X 0 ^ b,MvPolynomial.isHomogeneous_X_pow _ _⟩
  have ha : a ≠ 0 := by
    intro e
    have he := congrArg (fun p : H => eval (fun _ => (1:ℂ)) p.val) e
    simp [a] at he
  haveI : Nontrivial H := ⟨a, 0, ha⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℂ) (M := H)).ne'
  let P := (Module.finBasis ℂ H).reindex (finCongr hm)
  refine ⟨m,fun i => (P i).val,hm,fun i => (P i).property,fun v hv => ?_⟩
  by_contra! hn
  let q : H := ∑ i, v i • P i
  have z : q.val = 0 := by
    apply MvPolynomial.IsHomogeneous.eq_zero_of_forall_eval_eq_zero
      (show q.val.IsHomogeneous b from q.property)
    intro u
    by_cases hu : u = 0
    · have e := eval_smul (show q.val.IsHomogeneous b from q.property) 0 u
      simpa [hu,zero_pow hb.ne'] using e
    · simpa only [q,Submodule.coe_sum,Submodule.coe_smul_of_tower,
        MvPolynomial.smul_eq_C_mul,map_sum,map_mul,MvPolynomial.eval_C] using (hn u hu)
  have eq : q = 0 := Subtype.ext z
  have ez : v = 0 := funext ((Fintype.linearIndependent_iff.mp P.linearIndependent) v eq)
  simp [ez] at hv

lemma sub_eval {k n b : ℕ} {p : MvPolynomial (Fin (k+2)) ℂ} (hp : p.IsHomogeneous b)
    (L : Fin (k+2) → Fin (n+1) → ℕ) :
    ∃ q : MvPolynomial (Fin (n+1)) ℂ, q.IsHomogeneous b ∧
       ∀ z : Fin (n+1) → ℂ, eval z q = eval (fun h => ∑ l, (L h l : ℂ) * z l) p := by
  let A : Fin (k+2) → MvPolynomial (Fin (n+1)) ℂ :=
    fun h => ∑ l, MvPolynomial.C (L h l : ℂ) * MvPolynomial.X l
  have hA : ∀ h, (A h).IsHomogeneous 1 :=
    fun h => IsHomogeneous.sum _ _ _ (fun l _ => MvPolynomial.isHomogeneous_C_mul_X _ _)
  refine ⟨MvPolynomial.aeval A p,by simpa using hp.aeval A hA,fun z => ?_⟩
  have comp : (eval z).comp (algebraMap ℂ (MvPolynomial (Fin (n+1)) ℂ)) = RingHom.id ℂ := by
    apply RingHom.ext
    intro c
    exact MvPolynomial.eval_C c
  rw [MvPolynomial.aeval_def,MvPolynomial.eval_eval₂,comp,MvPolynomial.eval₂_id]
  congr 2
  funext h
  simp [A]

/-- Subadditivity, including the empty family. -/
lemma many_small {ι : Type} [Fintype ι] {N m : ℕ} (f : ι → ℕ)
    (hc : Fintype.card ι ≤ N) (hf : ∀ i, N * f i < m+1) :
    (∑ i, f i) < m+1 := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    have pos := Fintype.card_pos_iff.mpr h
    have hsum : N * ∑ i, f i < N * (m+1) := by
      rw [Finset.mul_sum]
      refine lt_of_lt_of_le
        (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (show ∀ i ∈ Finset.univ, N * f i < (fun _ : ι => m+1) i from fun i _ => hf i)) ?_
      simpa using Nat.mul_le_mul_right (m+1) hc
    exact lt_of_mul_lt_mul_left hsum (Nat.zero_le _)

/-- Restrict the entire family to every selected finite cloud simultaneously.
No general-position assumption on the rows or on the projection is used. -/
lemma det_vanish {n k b m N : ℕ} {ι : Type} [Fintype ι]
    (hc : Fintype.card ι ≤ N) (Z : ι → Finset (Fin (n+1) → ℂ))
    (hZ : ∀ i, N * finrank ℂ (span ℂ {v : ↥(Z i) → ℂ |
         ∃ p : MvPolynomial (Fin (n+1)) ℂ, p.IsHomogeneous b ∧ ∀ z, eval z.val p = v z}) < m+1)
    {P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ} (hP : ∀ j, (P j).IsHomogeneous b)
    (L : Fin (k+2) → Fin (n+1) → ℕ) (w : Fin (m+1) → Fin (n+1) → ℂ)
    (hw : ∀ i, ∃ a, w i ∈ Z a) :
    (Matrix.of (fun i j => eval (fun h => ∑ l, (L h l : ℂ) * w i l) (P j))).det = 0 := by
  let H := fun i : ι => span ℂ {v : ↥(Z i) → ℂ |
    ∃ p : MvPolynomial (Fin (n+1)) ℂ, p.IsHomogeneous b ∧ ∀ z, eval z.val p = v z}
  have hs : finrank ℂ (∀ i, ↥(H i)) < m+1 := by
    rw [Module.finrank_pi_fintype]
    exact many_small _ hc hZ
  choose q hq eq using fun j => sub_eval (hP j) L
  let v : Fin (m+1) → ∀ i, ↥(H i) := fun j i =>
    ⟨fun z => eval z.val (q j), subset_span ⟨q j, hq j, fun _ => rfl⟩⟩
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hv
  have li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro c he
    apply hv c
    funext i
    obtain ⟨a, ha⟩ := hw i
    let e : ↥(H a) → ℂ := fun y => y.val ⟨w i,ha⟩
    have e0 := congrArg e (congrFun he a)
    simp only [e, v, Finset.sum_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Pi.smul_apply, Pi.zero_apply, Submodule.coe_zero, eq] at e0
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      Matrix.transpose_apply, Matrix.of_apply] using e0
  exact hs.not_ge (by simpa only [Fintype.card_fin] using li.fintype_card_le_finrank)

/-- Projectors distinguish the zero and nonzero strata of a homogeneous
determinant even though they forget the phase of each lift. -/
lemma phase {n k b m : ℕ} {P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ}
    (hP : ∀ i, (P i).IsHomogeneous b) (L : Fin (k+2) → Fin (n+1) → ℕ)
    {z w : Fin (m+1) → Fin (n+1) → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (he : ∀ i, projPt (z i) = projPt (w i))
    (h0 : (Matrix.of (fun i j => eval (fun h => ∑ l, (L h l : ℂ) * w i l) (P j))).det = 0) :
    (Matrix.of (fun i j => eval (fun h => ∑ l, (L h l : ℂ) * z i l) (P j))).det = 0 := by
  have rep (i) := (same_line
    (show z i ≠ 0 from fun h => by simpa [h] using hz i)
    (show w i ≠ 0 from fun h => by simpa [h] using hw i)) (he i)
  choose a _ha ha using rep
  let A := Matrix.of (fun i j => eval (fun h => ∑ l, (L h l : ℂ) * w i l) (P j))
  have row (i : Fin (m+1)) :
      (fun h => ∑ l, (L h l : ℂ) * z i l) =
      a i • (fun h => ∑ l, (L h l : ℂ) * w i l) := by
    funext h
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by rw [ha i l]; ring)
  have e : Matrix.of (fun i j => eval (fun h => ∑ l, (L h l : ℂ) * z i l) (P j)) =
      Matrix.of (fun i j => (a i ^ b) * A i j) := by
    ext i j
    simp only [Matrix.of_apply,row,eval_smul (hP j),A]
  rw [e, Matrix.det_mul_column (fun i => a i ^ b) A, show A.det = 0 from h0,mul_zero]

lemma gap {E : Type} [MetricSpace E] {D F : Set E}
    (d : IsCompact D) (f : IsCompact F) (separate : ∀ x ∈ D, x ∉ F) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ D, ∀ y ∈ F, r ≤ dist x y := by
  by_cases h : (D ×ˢ F).Nonempty
  · obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hmin⟩ := (d.prod f).exists_isMinOn h continuous_dist.continuousOn
    have ne : x ≠ y := fun hxy => separate x hx (hxy.symm ▸ hy)
    exact ⟨dist x y,dist_pos.mpr ne,fun a ha b hb => hmin (show (a,b) ∈ D ×ˢ F from ⟨ha,hb⟩)⟩
  exact ⟨1,zero_lt_one,fun x hx y hy => (h ⟨(x,y),hx,hy⟩).elim⟩

lemma stability {n k b m : ℕ} {P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ}
    (hP : ∀ i, (P i).IsHomogeneous b) (L : Fin (k+2) → Fin (n+1) → ℕ)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ z w : Fin (m+1) → Fin (n+1) → ℂ,
    (∀ i, ‖z i‖ = 1) → (∀ i, ‖w i‖ = 1) →
    (∀ i, dist (projPt (z i)) (projPt (w i)) < r) →
    (Matrix.of (fun i j => eval (fun h => ∑ l, (L h l : ℂ) * w i l) (P j))).det = 0 →
    ‖(Matrix.of (fun i j => eval (fun h => ∑ l, (L h l : ℂ) * z i l) (P j))).det‖ ≤ ε := by
  let E := Fin (m+1) → Fin (n+1) → ℂ
  let K : Set E := {z | ∀ i, ‖z i‖ = 1}
  let D : E → ℂ := fun z =>
    (Matrix.of (fun i j => eval (fun h => ∑ l, (L h l : ℂ) * z i l) (P j))).det
  let F : E → Fin (m+1) → HSpace n := fun z i => projPt (z i)
  have ck : IsCompact K := by
    simpa only [K,Metric.mem_sphere,dist_zero_right] using
      (isCompact_pi_infinite (ι := Fin (m+1)) (X := fun _ => Fin (n+1) → ℂ)
        (s := fun _ => Metric.sphere 0 1) (fun _ => isCompact_sphere _ _))
  have cd : Continuous D := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    apply (MvPolynomial.continuous_eval (P j)).comp
    exact continuous_pi (fun h => continuous_finsetSum _ (fun l _ =>
      continuous_const.mul ((continuous_apply l).comp (continuous_apply i))))
  have cf : ContinuousOn F K := by
    rw [continuousOn_pi]
    intro i z hz
    have nz : z i ≠ 0 := fun he => by simpa [he] using hz i
    exact (cont_proj nz).comp_continuousWithinAt (f := fun u : E => u i)
      (continuous_apply i).continuousWithinAt
  have bad : IsCompact (F '' (K ∩ {z | ε ≤ ‖D z‖})) :=
    (ck.inter_right (isClosed_le continuous_const cd.norm)).image_of_continuousOn
      (cf.mono inter_subset_left)
  have good : IsCompact (F '' (K ∩ {w | D w = 0})) :=
    (ck.inter_right (isClosed_eq cd continuous_const)).image_of_continuousOn
      (cf.mono inter_subset_left)
  have disj : ∀ x ∈ F '' (K ∩ {z | ε ≤ ‖D z‖}), x ∉ F '' (K ∩ {w | D w = 0}) := by
    rintro _ ⟨z,⟨hz,he⟩,rfl⟩ ⟨w,⟨hw,h0⟩,e⟩
    have zero : D z = 0 := phase hP L hz hw (congrFun e.symm) h0
    change ε ≤ ‖D z‖ at he
    rw [zero,norm_zero] at he
    exact positive.not_ge he
  obtain ⟨r,hr,limit⟩ := gap bad good disj
  refine ⟨r,hr,fun z w hz hw hclose hzero => ?_⟩
  by_contra! hbig
  exact (dist_pi_lt_iff hr |>.mpr hclose).not_ge
    (limit (F z) ⟨z,⟨hz,hbig.le⟩,rfl⟩ (F w) ⟨w,⟨hw,hzero⟩,rfl⟩)

end DualCloud

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
open DualCloud

def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let V := HSpace n
  let W := Submodule.span ℚ {c : Chain (2*k) V |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
    ⨅ ω : {ω // OffDiagonalTest X d k ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
  ∀ c : Fin (d+1) → Chain (2*k) V, (∀ i, c i ∈ W) →
  ∀ O : Set V, IsOpen O → X ⊆ O →
  ∀ F : Fin (d+1) → Dual ℚ (Chain (2*k) V),
    (∀ i b, ChainIn O b → F i (boundary (2*k) b) = 0) →
    (∀ i j, F i (c j) = if i = j then 1 else 0) →
  ∀ M : ℕ, ∃ B : ℕ, ∀ δ : ℝ, 0 < δ →
  ∃ Z : Finset (Fin (n+1) → ℂ),
    (∀ z ∈ Z, ‖z‖=1 ∧ projPt z ∈ X) ∧
    (∀ b ≥ B, M * finrank ℂ (span ℂ {v : ↥Z → ℂ | ∃ p : MvPolynomial (Fin (n+1)) ℂ,
       p.IsHomogeneous b ∧ ∀ z, MvPolynomial.eval z.val p = v z}) <
      finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (k+2)) ℂ b)) ∧
    ∃ a : Chain (2*k) V, IsCycle a ∧
      ChainIn {x ∈ O | ∃ z∈Z, dist x (projPt z) < δ} a ∧ ∃ i, F i a ≠ 0

def H2 : Prop :=
  ∀ n d X, SmoothProj n d X →
  let V := HSpace n
  ∃ (O : Set V) (R : C(V,V)), IsOpen O ∧ X ⊆ O ∧ MapsTo R O X ∧
    EqOn R id X ∧ UniformContinuousOn R O

def H3 : Prop :=
  ∀ n d X, SmoothProj n d X →
  let V := HSpace n
  ∀ j : ℕ, ∃ (N : ℕ) (p : Chain j V →ₗ[ℚ] (Fin N → ℚ)),
    ∀ f : Dual ℚ (Chain j V), (∀ b, ChainIn X b → f (boundary j b) = 0) →
    ∃ v : Dual ℚ (Fin N → ℚ), ∀ a, ChainIn X a → IsCycle a → f a = v (p a)

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 2000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro detect retract finite n d X hX k hk V W c hc
  obtain ⟨O,R,op,inc,hR,fixR,uc⟩ := retract n d X hX
  obtain ⟨N,p,hp⟩ := finite n d X hX (2*k)
  let E := Fin N → ℚ
  let r := fun j => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j V => R.comp s)
  have fixed (i) : r (2*k) (c i) = c i := by
    have sub : span ℚ {a : Chain (2*k) V |
        ChainIn X a ∧ IsSmoothChain a ∧ IsCycle a} ≤
        LinearMap.ker (r (2*k) - LinearMap.id) := by
      apply span_le.mpr
      intro a ha
      rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
      apply stays_fixed
      intro s hs
      exact ContinuousMap.ext (fun y => fixR (ha.1 s hs y))
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (sub (hc i).1))
  let size := fun (Z : Finset (Fin (n+1) → ℂ)) (b : ℕ) =>
    finrank ℂ (span ℂ {v : ↥Z → ℂ | ∃ q : MvPolynomial (Fin (n+1)) ℂ,
      q.IsHomogeneous b ∧ ∀ z, eval z.val q = v z})
  let dim := fun b => finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (k+2)) ℂ b)
  let tube := fun (Z : Finset (Fin (n+1) → ℂ)) (δ : ℝ) =>
    {x ∈ O | ∃ z ∈ Z, dist x (projPt z) < δ}
  let A := fun (B : ℕ) (δ : ℝ) => {y : E |
    ∃ (Z : Finset (Fin (n+1) → ℂ)) (a : Chain (2*k) V),
      (∀ z ∈ Z, ‖z‖ = 1 ∧ projPt z ∈ X) ∧
      (∀ b ≥ B, N * size Z b < dim b) ∧
      IsCycle a ∧ ChainIn (tube Z δ) a ∧ p (r (2*k) a) = y}
  have mono : ∀ {b b' : ℕ} {δ δ' : ℝ}, b ≤ b' → δ ≤ δ' → A b δ ⊆ A b' δ' := by
    rintro b b' δ δ' hb hδ _ ⟨Z,a,zs,lo,cy,inner,rfl⟩
    refine ⟨Z,a,zs,fun t ht => lo t (hb.trans ht),cy,?_,rfl⟩
    intro s hs t
    obtain ⟨h,z,hz,hz'⟩ := inner s hs t
    exact ⟨h,z,hz,hz'.trans_le hδ⟩
  obtain ⟨B,bound⟩ := stabilize A mono
  obtain ⟨m,P,hm,hP,linear⟩ := test_family k (B+1) (Nat.succ_pos _)
  refine ⟨1,B+1,m,P,zero_lt_one,hP,linear,?_⟩
  intro T hT L ε hε
  choose ρ pos est using fun s => stability hP (L s) hε
  obtain ⟨s₀,_,hmin⟩ := Finset.exists_min_image Finset.univ ρ
    ⟨⟨0,hT⟩,Finset.mem_univ _⟩
  obtain ⟨δ,hδ,control⟩ := Metric.uniformContinuousOn_iff.mp uc _ (pos s₀)
  obtain ⟨S,sub,se,basis,card⟩ := thinning (A B δ)
  have lim : Fintype.card S ≤ N := by simpa only [E,finrank_pi,Fintype.card_fin] using card
  choose Z a unit rank cyc ins value using fun i : S => sub i.property
  let U := {x ∈ X | ∃ i : S, ∃ z ∈ Z i, dist x (projPt z) < ρ s₀}
  have hit (i : S) : ChainIn U (r (2*k) (a i)) := by
    refine push_inside R (U := tube (Z i) δ) ?_ (ins i)
    rintro x ⟨hx,z,hz,near⟩
    have member := (unit i z hz).2
    refine ⟨hR hx,i,z,hz,?_⟩
    have q := control x hx (projPt z) (inc member) near
    rwa [show R (projPt z) = projPt z from fixR member] at q
  refine ⟨U,fun x h => h.1,Finset.univ,by simp,?_,?_⟩
  · by_contra! fail
    choose f closed vanish interpolate using fun i : Fin (d+1) =>
      fail (fun j => if i = j then 1 else 0)
    choose v read using fun i => hp (f i) (closed i)
    have kill (i : Fin (d+1)) : span ℚ (A B δ) ≤ LinearMap.ker (v i) := by
      rw [← se]
      apply span_le.mpr
      intro y hy
      let u : S := ⟨y,hy⟩
      apply LinearMap.mem_ker.mpr
      have inX : ChainIn X (r (2*k) (a u)) := fun s hs t => (hit u s hs t).1
      have cycle := project_cycle R (cyc u)
      change v i u.val = 0
      rw [← value u, ← read i _ inX cycle]
      exact vanish i _ (hit u) cycle
    let F := fun i => (f i).comp (r (2*k))
    have cl (i b) (inside : ChainIn O b) : F i (boundary (2*k) b) = 0 := by
      have pushed := push_inside R hR inside
      have eq : boundary (2*k) (r (2*k+1) b) = r (2*k) (boundary (2*k) b) :=
        project_boundary _ R b
      unfold F
      rw [LinearMap.comp_apply,← eq]
      exact closed i _ pushed
    have dual (i j) : F i (c j) = if i = j then 1 else 0 := by
      unfold F
      rw [LinearMap.comp_apply,fixed]
      exact interpolate i j
    obtain ⟨C,detected⟩ := detect n d X hX k hk c hc O op inc F cl dual N
    obtain ⟨t,ht,into⟩ := bound δ hδ C
    obtain ⟨D,units,low,x,zx,supp,i,nz⟩ := detected t ht
    have hx : ChainIn X (r (2*k) x) :=
      push_inside R hR (fun s hs t => (supp s hs t).1)
    have mem : p (r (2*k) x) ∈ A C t := ⟨D,x,units,low,zx,supp,rfl⟩
    exact nz ((read i _ hx (project_cycle R zx)).trans (LinearMap.mem_ker.mp (kill i (into mem))))
  · intro s _ z hz
    choose idx w hw near using fun i => (hz i).2.2
    have small (i : S) : N * size (Z i) (B+1) < m+1 :=
      (rank i _ (Nat.le_succ B)).trans_eq hm
    have dep := det_vanish lim Z small hP (L s) w (fun i => ⟨idx i,hw i⟩)
    exact est s z w (fun i => (hz i).1) (fun i => (unit _ _ (hw i)).1)
      (fun i => (near i).trans_le (hmin s (Finset.mem_univ _))) dep

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
end
